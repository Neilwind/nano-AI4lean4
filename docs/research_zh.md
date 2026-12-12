# CPU 离线 Lean 4 证明器的选型与评测

首版处理已经确定的 Lean 4 命题。单题的目标是**在截止时间内交付一份能由 Lean 核验的完整证明**。建议先用本地训练的小模型给短证明或策略排序，把更多时间留给 Lean。遇到候选集覆盖不了的题，再评估增加生成模型的收益。下文比较研究方案，项目实际采用的模型、实测数据及运行方式以项目说明和本地结果为准。

## 为什么先学策略排序

以下两题已在本机 Lean 4.36.0 上独立核验。第一题可用自然数线性算术求解，第二题可以直接应用乘法交换律。

```lean
import Std

theorem monotoneDemo : ∀ a b : Nat, a ≤ b → a + 3 ≤ b + 3 := by
  intros
  omega

theorem mulDemo : ∀ a b : Nat, a * b = b * a := by
  intros
  exact Nat.mul_comm _ _
```

训练时可以用类型、运算符、重复子式和假设作为特征，用 Lean 真正接受的候选作为正例。同一题可能有多个正例。无法在时限内完成的候选可以标为本轮失败，但不能据此断言目标为假。

| 研究 | 可借鉴的方法 | 适用边界 |
| --- | --- | --- |
| [TacticToe](https://arxiv.org/abs/1804.00596) | 从已有证明中学习策略，利用近邻预测引导树搜索。论文报告了单 CPU 实验。 | 实验对象为 HOL4。可迁移的是排序与搜索的分工，成功率不能直接用于 Lean 4。 |
| [LeanDojo / ReProver](https://proceedings.neurips.cc/paper_files/paper/2023/hash/4441469427094f8873d0fecb0c4e1cee-Abstract-Datasets_and_Benchmarks.html) | 从当前证明状态检索可访问的引理，再预测下一步。用未见过的前提检验泛化。 | 论文主要结果来自 Lean 3，Lean 4 有[独立实现和模型](https://github.com/lean-dojo/ReProver)。检索范围必须排除待证定理及其后续声明。 |
| [Lean Copilot](https://arxiv.org/abs/2404.12534) | 在 Lean 中组合局部策略建议、最佳优先搜索和前提选择，支持本地推理。 | 需要区分“推进了一步”和“已关闭全部目标”。多步搜索要保存子目标，避免循环重复。 |
| [DeepSeek-Prover-V1.5](https://arxiv.org/abs/2408.08152) 与 [V2](https://arxiv.org/abs/2504.21801) | 分别利用证明器反馈改进搜索、将复杂命题分解为子目标。 | 端侧可先借用反馈和分解方法。独立限制分支数、深度和总时间，避免照搬大规模训练与采样预算。 |

排序器的主要限制是**无法产生候选库之外的新证明**。调试时分别统计两种失败。如果放宽搜索预算后，同一候选库能找到证明，优先改善排序和时延。如果所有候选都不能闭合目标，优先增加引理检索、目标分解或新策略。

## 端侧模型和量化

| 方案 | 资源与依据 | 适合的实验 |
| --- | --- | --- |
| 本地轻量分类器或近邻模型 | 只为有限个候选评分，无需逐 token 解码。训练可用已核验的命题与策略对。 | 与固定顺序作对照，测首选命中率、首次成功前尝试次数和限时通过率。 |
| [ReProver ByT5-small](https://huggingface.co/kaiyuy/leandojo-lean4-tacgen-byt5-small) | 约 0.3B 参数，模型卡标为 F32。输入为 Lean 证明状态，输出为一条策略。 | 适合有状态反馈的搜索。它是编码器和解码器组合的模型，接入前需单独验证运行时兼容性。 |
| [Qwen2.5-Coder-0.5B-Instruct GGUF](https://huggingface.co/Qwen/Qwen2.5-Coder-0.5B-Instruct-GGUF) | [官方文件列表](https://huggingface.co/Qwen/Qwen2.5-Coder-0.5B-Instruct-GGUF/tree/main)标注 Q4_K_M 约 491 MB，FP16 约 1.27 GB。运行时另需上下文缓存和计算缓冲区。 | 支持试验通用代码模型生成短策略。[技术报告](https://arxiv.org/abs/2409.12186)中的代码能力不能代替本地 Lean 通过率。 |

[LLMSTEP 表 2](https://arxiv.org/pdf/2310.18457#page=4)在 6 核 2.6 GHz Intel Core i7 上测了 17 个状态。ReProver 返回 1 条建议平均用时 0.95 秒，返回 10 条为 3.16 秒，同环境 Pythia 2.8B 返回 1 条为 8.39 秒。这里测的是服务返回建议的时间，完整证明还要计入加载、执行策略、重试和最终核验。因此几秒的单题预算很容易被一次长生成用完。这些数字来自论文，本机需要重新测量。

- **量化与训练分开评估。** [AWQ](https://arxiv.org/abs/2306.00978)研究了端侧低比特权重量化，不能把论文的加速比直接套给 GGUF Q4_K_M。[LoRA](https://arxiv.org/abs/2106.09685)冻结基座并学习低秩更新，[QLoRA](https://arxiv.org/abs/2305.14314)进一步量化冻结的基座。后者论文使用 GPU，不能据此承诺 CPU 微调速度。训练一个本地策略排序器、加载量化权重推理、更新大模型参数是三种独立工作。
- **可选生成模型实验。** 依照 [llama.cpp 命令行文档](https://github.com/ggml-org/llama.cpp/blob/master/tools/cli/README.md)，使用本地文件 `-m`、`--offline` 和 `-ngl 0`，先测短上下文和 16–64 个输出 token，比较 1、2、4 个线程。可以用 `--grammar-file` 限制输出格式，仍需 Lean 核验。按本地可执行文件版本确认参数，禁用远程接口，模型、缓存和日志均保留在项目目录内。
- **定位耗时。** 参考 [lm-Meter](https://arxiv.org/abs/2510.06126)按推理阶段计时的方法，将模型加载、提示词处理、输出生成、Lean 初始化与核验分开测量。如果耗时主要来自多次导入库，先复用可信的初始环境，每题重置证明状态并隔离声明。

## 数据集如何使用

本项目的 [miniF2F 快照与筛选说明](../data/benchmarks/README.md)列出了本地文件、版本和复现步骤。下表还列出两份可用于扩充训练数据的公开语料。

| 数据来源 | 适合用途 | 准备工作 |
| --- | --- | --- |
| [LeanDojo Benchmark 4，Lean v4.19.0 版](https://zenodo.org/records/15382959) | 从 mathlib4 提取的定理与证明轨迹。训练状态到策略的预测，或训练引理排序。 | 压缩包 85.7 MB，CC BY 4.0。固定版本并记录来源。分别使用 random 或 novel_premises 划分，避免将两套划分拼接造成交叉。 |
| [NuminaMath-LEAN](https://huggingface.co/datasets/project-numina/NuminaMath-LEAN) | 约十万道形式化题，包含自然语言和 Lean 4，可供后续题意转化研究。 | 数据卡列出 mathlib v4.15.0、Apache 2.0。人工作答优先选 `author = human` 且 `ground_truth_type = complete` 的 `formal_ground_truth`，再逐条复核。数据卡提示部分题意或原答案有误。 |
| [miniF2F 论文](https://arxiv.org/abs/2109.00110)及 [Lean 4 移植](https://github.com/yangky11/miniF2F-lean4) | 竞赛数学外部基准。移植版有 [244 道验证题](https://github.com/yangky11/miniF2F-lean4/blob/main/MiniF2F/Valid.lean)和 [244 道测试题](https://github.com/yangky11/miniF2F-lean4/blob/main/MiniF2F/Test.lean)。 | 用验证集调参，冻结后再跑测试集。保留题号、版本、原声明和筛选规则。[上游示例](https://github.com/yangky11/miniF2F-lean4/blob/main/MiniF2F/Test/mathd_numbertheory_3.lean)有 `import Mathlib` 与 `sorry` 占位符，不能直接作为成功证明。 |

### 不带 mathlib 的评估边界

Lean 自带的 [`omega`](https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/Tactic/Omega/Frontend.html)适用于自然数、整数上的线性算术。[新版 `grind`](https://lean-lang.org/doc/reference/latest/The--grind--tactic)还组合了等式、线性整数算术和交换环等求解器，具体能力依赖 Lean 版本。实数、有限求和、素数等题目常需 mathlib 的定义和引理，或使用 [`norm_num`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/NormNum/Core.html) 等扩展策略。

对无 mathlib 环境，先按依赖和声明能否通过类型检查确定支持的题集，再启动搜索。保留原题号并记录改写，检查数域、自然数截断减法、整除、除法和隐含参数的含义。任何把实数换成整数、删掉假设或改变结论的版本都应单列为改编题。报告“支持题数 / 原始题数”和“限时通过数 / 支持题数”，不得将兼容子集成绩标为完整 miniF2F 成绩。

## 可信评测协议

1. **防止泄漏。** 按源定理或生成模板分组后再划分数据。同一证明的各步、变量重命名、只改常数的变体放入同组。排查跨语料重复项，检索索引也只使用允许的训练资料和目标之前的引理。若预训练模型接触过公开测试集的情况无法核实，应注明这一限制。
2. **固定单题期限。** 使用单调时钟，从接收命题开始给特征提取、模型推理、全部候选和 Lean 核验共用一份预算。截止时终止未完成的计算，迟到的成功也记 0。并列报告超时、未找到证明、输入错误和工具错误。Lean 内部的计算步数限制不能替代实际时间限制。
3. **核对证明对象。** 保持原声明和可信导入固定，只允许候选补充证明。检查全部目标已解决，并用 [`#print axioms`](https://lean-lang.org/doc/reference/latest/Axioms) 复查传递依赖。常规严格评测可以只允许 `propext`、`Classical.choice`、`Quot.sound`，拒绝 `sorryAx`、新增公理及依赖原生计算的额外公理。处理不受信任的完整 Lean 文件还需要隔离与独立核对，参见 [Lean 官方验证指南](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)。
4. **同预算做对照。** 固定 CPU 线程、Lean 及库版本、候选库和题目集合，比较固定顺序、学习排序、增加生成模型三个条件。记录每个截止时间下的通过数、总题数、超时数、全体题耗时中位数与 P95、峰值内存。冷启动与预热结果分开报告。限时多次尝试的通过率与一次生成的 pass@1 含义不同。

后续加入中文题意转换时，单独测量原题与 Lean 声明的语义一致性。可参考 [miniF2F-Lean Revisited](https://arxiv.org/abs/2511.03108) 对自然语言与形式化题面偏差的分析。应核对量词次序、数域、边界条件和所求结论，并排查矛盾假设。Lean 接受证明只能说明所给形式命题成立。
