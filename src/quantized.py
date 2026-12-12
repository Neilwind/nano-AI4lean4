"""Read and write the local gzip container for row-wise symmetric int8 weights."""

from __future__ import annotations

from collections import OrderedDict
from collections.abc import Mapping
import gzip
from io import BytesIO
import json
import math
import struct


_PREFIX = struct.Struct("<8sI")
_MAGIC = b"NANOI8\x01\x00"
_MAX_BYTES = 16 * 1024 * 1024


def _layout(labels):
    if not 1 <= len(labels) <= 256 or len(set(labels)) != len(labels):
        raise ValueError("Invalid policy labels")
    return struct.Struct(f"<f{len(labels)}b")


def encode(model: dict) -> bytes:
    """Pack a policy without changing the source dictionary or rounding its metadata."""
    weights = model["weights"]
    fmt = _layout(model["labels"])
    header = json.dumps(
        {**model, "weights": list(weights)}, ensure_ascii=False, allow_nan=False, separators=(",", ":")
    ).encode()
    if _PREFIX.size + len(header) + fmt.size * len(weights) > _MAX_BYTES:
        raise ValueError("Policy too large")
    out = BytesIO()
    with gzip.GzipFile(fileobj=out, mode="wb", compresslevel=9, mtime=0) as f:
        f.write(_PREFIX.pack(_MAGIC, len(header)))
        f.write(header)
        for name, row in weights.items():
            if len(row) != len(model["labels"]) or not all(math.isfinite(x) for x in row):
                raise ValueError(f"Invalid weights for {name}")
            scale = max(map(abs, row)) / 127.0
            ints = [max(-127, min(127, round(x / scale))) if scale else 0 for x in row]
            f.write(fmt.pack(scale, *ints))
    return out.getvalue()


class _Rows(Mapping):
    """Compact array with an optional, instance-local hot row cache."""

    __slots__ = ("_fmt", "_offsets", "_data", "_limit", "_hot")

    def __init__(self, labels, names, data, limit):
        self._fmt = _layout(labels)
        if len(names) * self._fmt.size != len(data):
            raise ValueError("Invalid int8 payload length")
        self._offsets = {name: i * self._fmt.size for i, name in enumerate(names)}
        if len(self._offsets) != len(names):
            raise ValueError("Duplicate feature names")
        self._data = data
        self._limit = limit
        self._hot = OrderedDict()

    def __len__(self):
        return len(self._offsets)

    def __iter__(self):
        return iter(self._offsets)

    def __getitem__(self, key):
        if self._limit:
            cached = self._hot.get(key)
            if cached is not None:
                self._hot.move_to_end(key)
                return cached
        scale, *values = self._fmt.unpack_from(self._data, self._offsets[key])
        if not math.isfinite(scale) or scale < 0 or -128 in values:
            raise ValueError("Invalid int8 row")
        row = [v * scale for v in values]
        if not self._limit:
            return row
        if len(self._hot) >= self._limit:
            self._hot.popitem(last=False)
        result = tuple(row)
        self._hot[key] = result
        return result


def load_packed(path, *, cache_rows=0) -> dict:
    """Decode metadata and library, leaving the read-only weights mapping packed."""
    if not isinstance(cache_rows, int) or cache_rows < 0:
        raise ValueError("cache_rows must be a nonnegative integer")
    with gzip.open(path, "rb") as f:
        prefix = f.read(_PREFIX.size)
        if len(prefix) != _PREFIX.size:
            raise ValueError("Truncated int8 policy")
        magic, size = _PREFIX.unpack(prefix)
        if magic != _MAGIC or size > _MAX_BYTES - _PREFIX.size:
            raise ValueError("Unknown int8 policy format")
        # Read only the expected length. Asking gzip.read for the entire safety
        # limit at once would allocate a large transient decompression buffer.
        model = json.loads(f.read(size))
        n = _layout(model["labels"]).size * len(model["weights"])
        if _PREFIX.size + size + n > _MAX_BYTES:
            raise ValueError("Policy too large")
        data = f.read(n)
        if f.read(1):
            raise ValueError("Unexpected trailing payload")
    model["weights"] = _Rows(model["labels"], model["weights"], data, cache_rows)
    return model


def load(path) -> dict:
    """Return the same dict/list schema as json.loads on the original policy."""
    model = load_packed(path)
    model["weights"] = dict(model["weights"])
    return model
