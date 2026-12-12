# 模型、语料与离线复现

## 训练内容

当前版本使用稀疏多分类逻辑回归，学习给 18 个策略族排序。输入来自命题本身，包括假设、目标、数域、运算符、相邻记号和数字类型等。特征提取会删除定理名，将一般变量名归一化。推理时按线性得分排序。训练代码使用 softmax 交叉熵、按特征范数缩放的随机梯度、每轮权重衰减和固定随机种子 2026。模型训练 9 轮。

| 来源 | 提取 | 进入最终模型 | 处理方法 |
| --- | ---: | ---: | --- |
| [Lean 4.36 标准库](../data/train/README.md) | 2,507 | 2,243 | 取首策略，term 风格转成 exact 或 rfl |
| [LeanDojo Benchmark 4](../data/train/dojo.md) | 4,726 | 3,326 | 使用 novel_premises 训练分区的首个证明状态 |
| [合成命题](../data/train/seed.md) | 492 | 492 | 117 个模板生成，逐条编译并审计公理 |
| [miniF2F Std 验证集](../reports/portable_valid_base.json) | 34 | 26 | 基础模型找到的首个成功策略族 |
| [miniF2F 实数验证集](../reports/real_valid_base.json) | 20 | 19 | 同上 |
| 合计 | 7,779 | 6,106 | 其中基础训练有 6,061 条，验证反馈有 45 条 |

原始证明的首步可能只是证明的开头。同一目标也可能有多种成功策略。因此模型输出只决定尝试顺序，成功与否全部由 Lean 决定。训练脚本根据样本类型使用 0.45、0.28、2.0、3.0 四种权重。最终模型包含 1,472 个特征和 2,507 条标准库引理的声明与名称。它是一个任务专用的小模型，本轮没有下载或微调 GGUF 大语言模型。

[检索器](../src/policy.py)使用带逆文档频率的 1 到 3 元记号及余弦相似度，提出至多 4 条可供 apply 或 rw 尝试的引理。搜索程序会依据数域和结构过滤候选。实数题优先尝试适用的域运算策略，涉及线性方程和非线性结论时，还可以用有限规模的有理数消元提出中间等式。每条中间等式仍须由 Lean 证明。具体实现见 [engine.py](../src/engine.py) 与 [linear.py](../src/linear.py)。

## 复现顺序

项目内已有原始快照、处理后数据、训练反馈和权重。以下命令在项目根目录运行，只需要 Python 标准库和 Lean 4.36.0。若只想复现最终模型，直接执行最后一条即可。重跑验证时会写入新的反馈，机器负载、时限和 Lean 版本可能影响进入训练的题目。

```powershell
python -B scripts/prepare_training.py --check
python -B scripts/prepare_dojo.py
python -B scripts/make_seed.py --check
python -B scripts/prepare_minif2f.py --check
python -B scripts/prepare_real.py --check
python -B scripts/train.py --base
python -B nano.py bench portable_valid --base --feedback --timeout 2
python -B nano.py bench real_valid --base --feedback --timeout 4
python -B scripts/train.py
```

`models/base.json` 不使用验证反馈。`models/policy.json` 使用两份验证反馈。权重文件内含训练文件的 SHA-256。更换数据后，旧评测报告不再对应新模型，请另做评测并保留原始记录。若要调整策略，可以用 `--epochs` 更改训练轮数，或扩充经检查的训练命题。调整时只使用验证分区。

## 第二版的候选排序和压缩

第二版沿用以上模型，并将 [本地校准表](../models/costs.json) 与模型得分结合。思路参考 [SATzilla 的算法选择方法](https://arxiv.org/abs/1111.2249)。本项目对每个题型记录各策略的通过次数、尝试次数和平均耗时，采用以下简化方法。

1. 从 Std 验证集选取全部 34 题，再从合成训练集按特征指纹去重取 142 题。实数使用全部 20 道验证题。对每道题单独尝试各个适用策略，保留成功和失败的计时，包括失败的开销。[Std](../models/portable_costs.jsonl) 与 [实数](../models/real_costs.jsonl) 分别记录 918 次与 120 次尝试。
2. [调度器](../src/scheduling.py) 先按题型过滤，再从经验成功率至少一半的策略中按 `成功率 / 平均耗时 × 模型先验` 选出至多两个优先项。平均耗时以毫秒计，最低按 1 毫秒。先验由该策略与最高策略的模型得分差缩放后取指数得到。没有数据的题型沿用原有排序。特定结构的直接证明及数域过滤也会影响最终顺序。实际顺序见评测记录中的 `trace`。
3. 每个候选仍须经过 Lean。部署时无需再次校准，也不根据用户题目在线更新。命令行 `--fixed` 关闭学习排序和耗时表，保留结构化的证明构造器和数域规则。它和旧版基线的区别见 [第二版评测](../reports/v2/README.md)。

以下命令复用随附计时记录生成校准表，检查随附的 [INT8 模型](quantized.md)。修改浮点权重后，要用不带 `--check` 的量化命令重新导出。

```powershell
python -B scripts/fit_costs.py
python -B scripts/quantize.py --check
```

如需适配另一台 CPU，可先运行以下命令，再运行上面的校准步骤。命令会覆盖两份本地计时文件。随附原始计时采自旧版核验器，新版核验器或其他硬件可能改变调度表。重新计时后应另存评测快照，原报告的校准表哈希可能不再匹配。

```powershell
python -B scripts/profile_tactics.py portable
python -B scripts/profile_tactics.py real
```

## 第三至第五版的检索与评测

后续三轮沿用相同的 6,106 条训练材料、18 类浮点策略模型和第二版计时校准表。新模块在搜索中按题型生成数学步骤。开发者阅读过失败报告并据此完善算法，这会影响回归成绩，即使没有更新任何权重也应分开报告。不同版本的评测分界见[第五版报告](../reports/v5/README.md)。

可运行 `python -B scripts/index.py` 重建引理检索文件，或用 `python -B scripts/index.py --check` 验证索引一致性。文件缺失或原始引理内容变更后自动回退到运行时生成。使用 `scripts/prepare_extended.py --check` 及其 `--remainder --check` 组合可复核[第一组扩展题](../data/benchmarks/extended.md)与[最后一组留出题](../data/benchmarks/remainder.md)。这两组只用于评测，不能生成训练反馈。

## 隔离与局限

评测程序只允许基础模型在验证分区生成反馈。训练程序逐条检查反馈 ID 属于验证分区，无须读取测试集。126 个验证和测试 ID 互不重复。去掉定理名、空白并统一数域缩写后，所选验证和测试声明在三份基础训练语料中均未发现完全相同的文本。该检查无法排除数学上的等价变形或相似模板。模型能使用 Lean 已导入的数学引理。

自然语言题面转换留待下一阶段。建议分别记录原文、数域、量词、假设和结论，保留人工确认的声明版本。现有的核验程序只负责给定声明的有效证明。
