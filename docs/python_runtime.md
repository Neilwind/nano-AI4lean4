# Windows 便携版的 Python 运行时

拿到已经打包的程序后，完整解压，再使用压缩包根目录里的启动入口。目录可整体移动。无需给 Windows 配置 Python、Tk 或 PATH。

## 来源与完整性

- 采用 [Astral python-build-standalone 的 20261211 发布版](https://github.com/astral-sh/python-build-standalone/releases/tag/20261211)，Windows x64，CPython 3.12.16，Tcl 8.6.15，Tk 8.6。
- [发行归档](https://github.com/astral-sh/python-build-standalone/releases/download/20261211/cpython-3.12.16%2B20261211-x86_64-pc-windows-msvc-install_only_stripped.tar.gz)大小为 22,405,108 字节，已按 [SHA256SUMS](https://github.com/astral-sh/python-build-standalone/releases/download/20261211/SHA256SUMS) 校验。固定的 SHA-256 为 `7e10570ab4d0c7b21560f86ddf8b2214f4192a9ec4428c57b8250adab68755cd`。
- 保留发行归档中的 `runtime/python/LICENSE.txt` 和 `runtime/python/tcl/tk8.6/license.terms`。运行时还包括随包提供的 Visual C++ 运行库。
- 项目从归档中按需提取控制台及窗口解释器、Tcl/Tk、标准库源文件和用到的扩展。未保留 pip、ensurepip、虚拟环境、用户安装包、Socket 和 SSL 扩展。此运行时只用于离线证明应用。重新打包、训练和运行开发测试使用完整的开发版 Python。

## 维护者重建

在完整源码目录内用 Windows x64 的开发版 Python 3.12 执行。原始发行归档缓存于项目内的 `.tmp/pyportable/`。只有显式指定 `--download` 且缓存缺失时才发起一次公开文件下载。摘要不匹配时停止，不会解压未知文件。

```powershell
python -B scripts/portable_python.py --download
python -B scripts/portable_python.py --check
```

已有缓存时，执行 `python -B scripts/portable_python.py` 可离线重建。脚本在写入后再次检查目录内容，发现非预期文件时会停止，避免将个人文件打入分发包。

## 目录布局与诊断

保持 `gui.py`、`nano.py`、`src/`、`models/` 和 `runtime/` 在同一目录下。解释器的 `python312._pth` 相对其 DLL 固定加载 `DLLs`、`Lib` 和上两级的应用目录。它隔离了用户环境及系统 Python 包。启动命令显式指定 `-B -X utf8`，以避免写入字节码并确保按 UTF-8 读写。

构建脚本的自检在系统 PATH 只剩 Windows System32、没有 PYTHONHOME 和 PYTHONPATH、工作目录设为 `.tmp/pyportable/`运行。自检会导入图形与命令行模块，初始化 Tcl 解释器并验证其本地库路径，还会实际加载模型并生成一次策略排名。该步骤不弹窗，Lean 的端到端证明检查由应用层负责。
