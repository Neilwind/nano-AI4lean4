# miniF2F 剩余留出集

[remainder_real.jsonl](remainder_real.jsonl) 由项目已有的 [miniF2F 测试分区](minif2f_test.jsonl) 提取。原始题面来自 [miniF2F Lean 4 移植版](https://github.com/yangky11/miniF2F-lean4/tree/5746b7d6c47855ce1294bed87329618ff7f1bc31)，授权与来源见[原数据集说明](README.md)。文件名中的 `real` 表示使用项目的 Mathlib 子集。

## 取样及复核

沿用[扩展留出集](extended.md)相同的分类、归一化去重、输入检查、模块与固定排序。原先 244 条公开测试声明中，80 条通过形式及隔离条件，63 条通过 Lean 声明类型检查。此前取了 ID 的 SHA-256 升序下的前 36 条。本次取第 37 至 63 条，共 27 条，其中代数 18 条、数论 9 条。全量保留剩余项，没有按题型另行抽样，也未运行求解器筛选。

[生成脚本](../../scripts/prepare_extended.py) 先从原始声明重新计算完整候选池，复核前 36 条的文件摘要和逐字节内容，再确认剩余数为 27。每一条声明在本地模块、无额外命名空间、关闭隐式变量的环境中用返回 `Prop` 的定义检查。另一个独立的 Lean 4.36.0 进程复核这 27 条，均通过。处理阶段基于 ID 和规范化文本同时去重，覆盖原项目训练数据、验证数据与之前固定的各分区。

在项目根目录运行下列命令即可复核。省略 `--check` 会重新生成剩余分区。使用 `--remainder` 时不会改写原 36 条的文件。

```powershell
python -B scripts/prepare_extended.py --remainder --check
```

冻结时文件的 SHA-256 如下。

```text
ce70128a429751858c35b75d28962ca7a252f2fce32ef3f885e888f43bc2e456  data/benchmarks/minif2f_test.jsonl
2e81234395d4059ad2a1e0476d2c7894b316d2a7e5b5196963bd0be672601081  data/benchmarks/extended_real.jsonl
2b9ca5126196a9a7b51d246e3643dd20a16faa3ff06cdb4af2bf23d481843a04  data/benchmarks/remainder_real.jsonl
```

## 局限

本批与先前 36 题来自相同公开题库和同一筛选流程，能检验对剩余题的迁移能力，不能代表完整测试分区或新的分布。按文本和 ID 去重无法排除等价命题或近似题型。类型检查没有验证结论为真，未核对题意及完整 Mathlib 中符号重载的一致性。若据此修正算法，请把后续结果列为已见题上的回归评测。
