# LeanDojo 训练样本

[Ryan Hsiang, LeanDojo Benchmark 4, v2, Zenodo, 2025](https://doi.org/10.5281/zenodo.15382959) 按 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 授权。原始文件名为 `leandojo_benchmark_4.tar.gz`。本地归档在 `.tmp/dojo.tar.gz`，MD5 为 `1c7c4727e6d94ba79994408efe5f73dd`，与发布页相符。数据使用 Lean 4.19.0 和 [Mathlib 提交 c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b)。随附 [Mathlib 原始许可](LICENSE.mathlib4)。

## 项目内的改动

运行 `python -B scripts/prepare_dojo.py` 从本地归档流式读取 `novel_premises/train.json`。只取 Nat、Int、Rat、NumberTheory 及部分有序环和群目录中有证明轨迹的定理，首个状态只允许一个目标，最多 750 个字符。未合并 random 分区，未读取验证和测试轨迹用于训练。

将上下文逐行改为括号包围的形式，保留目标、定理标识符、原文件相对路径和第一条策略，得到 `dojo_train.jsonl` 的 4,726 条状态。这里的 state 供模型提取特征，可能包含原环境里的符号和局部实例。它不保证能单独作为 Lean 声明编译。训练脚本将其中 3,326 条第一步映射到本地策略族，其余跳过。训练后运行时只使用排名和标准库引理索引，不运行语料中的策略文本。
