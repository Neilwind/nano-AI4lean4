# nano-AI4lean4

在 CPU 上为 **Lean 4 代数和数论命题**生成证明。轻量模型为候选策略排序，Lean 内核核验最终证明。运行时无需联网或 GPU。

## Windows 快速开始

1. 从本仓库的 **Releases** 下载一个便携包。一般选 **Full**，只做整数、自然数和同余题可选 **Std**。
2. 全部解压到可写目录，保留 `app` 文件夹，双击 `NanoLean.exe`。无需安装 Python 或 Lean。
3. 按 **Ctrl+Enter** 试跑预填例题。看到「Lean 核验通过」后，点击「复制源码」。

也可以粘贴自己的 Lean 4 命题，例如

```lean
theorem add_bound (a b : Nat) (h : a ≤ b) : a + 3 ≤ b + 3
```

首次加载时可以提前提交。默认每题 2 秒，超时计为失败。实数题请用含 Mathlib 子集的 Full 版，可将时限调到 4 秒。当前仅接受 Lean 声明，暂不支持中文题面。未找到证明不代表命题为假。

## 从源码运行

准备 Python 3.12 和 Lean 4.36.0，在项目根目录运行

```sh
python -B nano.py build
python -B nano.py prove --warm --file examples/mod.txt
```

命令行连续输入多题可用 `python -B nano.py shell`。实数和素数题请先[准备 Mathlib](vendor/mathlib/README.md)。

[部署与自检](docs/deploy.md) · [命令行和示例](docs/usage.md) · [训练数据](docs/training.md) · [评测结果](reports/v5/README.md)
