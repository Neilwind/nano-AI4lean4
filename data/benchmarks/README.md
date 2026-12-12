# miniF2F 的 Lean 4 评测数据

这里保存了 [miniF2F 的 Lean 4 移植版](https://github.com/yangky11/miniF2F-lean4/tree/5746b7d6c47855ce1294bed87329618ff7f1bc31) 及适合本地 CPU 评测的一个子集。原始基准见 Zheng、Han 和 Polu 的 [MiniF2F 论文](https://arxiv.org/abs/2109.00110)（ICLR 2022）。移植版维护者提示仓库更新不定期。以下计数仅对应本地快照。

| 文件 | 题数 | 依赖 | 用途 |
| --- | ---: | --- | --- |
| `portable_valid.jsonl` | 34 | Std | 调整策略排序、候选数量、时间预算 |
| `portable_test.jsonl` | 42 | Std | 固定参数后测试 |
| `minif2f_valid.jsonl` | 244 | Mathlib | 完整验证分区 |
| `minif2f_test.jsonl` | 244 | Mathlib | 完整测试分区 |

四个文件共有 **488 个不同的题目 ID**。Std 子集与完整分区重叠。需要单独报告各自的成绩，避免重复计数。为防止泄漏，建议将测试分区排除在策略调整和检索样例构造之外。公开模型可能在预训练中接触过这些题目。评测时应明确模型、Lean 版本、总尝试预算和单题时限，超时、无证明、核验失败的题目都计入分母。

## 数据格式与选择

每行是一个 UTF-8 JSON 对象。`id` 为上游定理名，`statement` 为从 `theorem` 开始的声明，`imports` 和 `opens` 分别列出依赖模块和要打开的命名空间，`split` 沿用上游分区，`source` 指向压缩包根目录下的相对路径。完整分区保留原始声明的换行和符号。转换脚本剥离上游的占位证明和无限心跳配置，所有 JSONL 只含题目。

Std 子集从 MathD 里的自然数、整数代数与数论题中按题号选取，题号列表固定在 [转换脚本](../../scripts/prepare_minif2f.py) 的 `PORTABLE` 常量里。选择时未使用证明器的通过结果。保留定理名、假设、结论、数值和计算类型，仅将 `ℕ`、`ℤ` 分别写成 `Nat`、`Int`，把模块换成 `Std` 并移除多余的 `open`。测试集中有 17 题没有变量绑定，25 题带有变量或函数参数，含整除、模运算、非线性关系、最大公约数等。测试结果只代表这 42 题，不能外推到包含实数、复数、不等式等题型的完整基准。

## 离线复现

在项目根目录运行以下命令。首条命令只校验，第二条从本地压缩包重新生成文件，均使用 Python 标准库。

```powershell
python -B scripts/prepare_minif2f.py --check
python -B scripts/prepare_minif2f.py
```

加上 `--lean` 和已安装的 Lean 可执行文件路径，可重新检查全部 76 个 Std 命题能否解析和通过类型检查。程序将原始参数及结论组成返回 `Prop` 的定义，用 `autoImplicit false` 检查。此步骤不构造证明，也不要求 Mathlib。已在本机 Lean 4.36.0 上通过。

```powershell
$lean = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe"
python -B scripts/prepare_minif2f.py --check --lean $lean
```

完整数据上游指定 Lean 4.24.0 和 [Mathlib v4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7)。本脚本只提取完整分区的声明，未在本机编译这套 Mathlib 依赖。原始归档保留占位证明供溯源，不能作为成功证明输入。

## 来源与许可

- `raw/upstream.zip` 来自 [GitHub codeload](https://codeload.github.com/yangky11/miniF2F-lean4/zip/refs/heads/main)。该链接会随分支移动，复现请使用随附 ZIP，脚本核对归档 SHA-256 和内嵌提交号。
- 提交号为 `5746b7d6c47855ce1294bed87329618ff7f1bc31`。
- ZIP 的 SHA-256 为 `ab820bccbda53a769ac796fc702319397bfacb1a858c311b893e5d319fa56b9d`。
- 上游采用 [MIT 许可证](raw/LICENSE)，Copyright (c) Meta Platforms, Inc. and affiliates. [原始说明](raw/README.md) 与许可证一并保留。
