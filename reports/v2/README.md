# 第二版 CPU 限时评测

本页为历史快照。当前版本的回归和留出题评测见[第五版报告](../v5/README.md)。下文中的独立新题在后续版本已用作开发材料。

在 32 道独立新题上，第二版比旧版多证明 1 题，首轮平均耗时降低 35.3%。在已用于分析旧版失败原因的 72 道回归题上，新增 13 题全部通过。两组题的用途不同，分别报告。

## 评测设定

- 使用 Lean 4.36.0 和本地 Mathlib 子集。两版使用相同的 [浮点模型](../../models/policy.json)、题目顺序、导入、时限与最多 18 个候选。旧版由[固定哈希的源码快照](v1_source.zip)重跑。
- 每个分区从新进程开始，单独测启动。预热后 Std 每题 2 秒，实数 Mathlib 每题 4 秒。命题处理、排序、必要的引理检索、生成和逐候选核验共用同一时限。超时计负。平均值、中位数、P95 全部包含未通过题。P95 使用向上取整的分位位置，16 题时等于最大值。
- [独立新题](../../data/benchmarks/fresh.md) 在评测前定稿，由独立拟题者编写，未提供给模型训练、耗时拟合或策略调整。样本小，题型由人工挑选，不能据此精确估计一般竞赛题的通过率。以后若用这些题改算法，应将其纳入回归测试。
- [miniF2F 子集](../README.md) 来自首版测试中的 Std 42 题、实数 30 题。第二版开发时已分析过旧版的未解题。这个分数只描述已见题上的覆盖率，完整 miniF2F 测试集有 244 题。
- [Std 验证集](portable_valid.json) 通过 30/34，[实数验证集](real_valid.json) 通过 19/20。它们参与过训练反馈或策略校准，均不计入以下分母。

## 首轮对照

各格按旧版 → 第二版列出。首试成功指第一个候选就得到内核确认。

| 分区及原始记录 | 通过 | 首试成功 | 平均 ms | 中位 ms | P95 ms | 启动 s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 新题 Std [旧](fresh_portable_before.json) [新](fresh_portable.json) | 9 → 9 / 16 | 9 → 9 | 455.9 → 275.5 | 171.4 → 176.7 | 1278 → 1069 | 7.41 → 4.38 |
| 新题实数 [旧](fresh_real_before.json) [新](fresh_real.json) | 10 → 11 / 16 | 4 → 9 | 1489.4 → 982.5 | 1656.8 → 692.4 | 2907 → 2571 | 35.54 → 23.06 |
| 回归 Std [旧](portable_test_before.json) [新](portable_test.json) | 31 → 42 / 42 | 26 → 40 | 187.3 → 153.4 | 58.8 → 72.9 | 804 → 693 | 2.50 → 4.18 |
| 回归实数 [旧](real_test_before.json) [新](real_test.json) | 28 → 30 / 30 | 19 → 29 | 666.0 → 432.1 | 376.9 → 278.4 | 2275 → 1694 | 27.47 → 22.64 |

| 首轮合计 | 通过 | 新增 / 丢失 | 首试成功 | 候选次数 | 平均 ms | 中位 ms | 含两次启动的总时间 s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 独立新题 | 19 → 20 / 32 | 1 / 0 | 13 → 18 | 276 → 222 | 972.6 → 629.0 | 726.3 → 342.9 | 74.44 → 47.93 |
| 已见回归题 | 59 → 72 / 72 | 13 / 0 | 45 → 69 | 333 → 81 | 386.8 → 269.5 | 179.5 → 154.2 | 58.27 → 46.62 |

四个分区两版首轮均无超时。新版仍有 12 道独立题在候选预算内没有找到证明。分区总时间直接相加，单题统计从逐题记录合并计算。首轮两个 Std 分区的中位数都略有上升，回归 Std 的启动也变慢了。操作系统缓存、CPU 频率和后台负载都会影响笔记本上的实测值。

## 交换运行顺序再测

[第二轮](repeat/) 每个分区先测新版再测旧版，未修改搜索、模型、校准和预算。两轮的成功题目集合与尝试次数一致。以下显示两轮计时与逐题比较。每题节省时间为旧版减新版，再对同组所有题求中位数。

| 集合与轮次 | 旧版平均 ms | 新版平均 ms | 平均耗时降幅 | 逐题节省中位数 ms | 更快的题数 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 新题第一轮 | 972.6 | 629.0 | 35.3% | 201.1 | 23/32 |
| 新题第二轮 | 725.7 | 465.4 | 35.9% | 140.5 | 27/32 |
| 回归第一轮 | 386.8 | 269.5 | 30.3% | −3.5 | 34/72 |
| 回归第二轮 | 455.2 | 235.1 | 48.3% | 41.3 | 53/72 |

第一轮回归中，节省的时间集中在少数需要多次尝试的题目上。两次测量足以观察到平均用时变化的方向，仍不足以给出适用于其他机器的加速比保证。

## 各项改动的贡献

- [核验器](../../docs/worker.md) 并行预读依赖，复用同一声明上一次失败的增量快照，减少重复错误渲染。固定相同的 179 次 Std 验证候选交替回放，判定全部一致。候选检查合计平均从 8.68 秒降至 5.54 秒。
- 遇到适用的数学结构时，[数论](../../src/arithmetic.py)、[模运算](../../src/residues.py)与[实数](../../src/real_extra.py)模块直接生成可供 Lean 检验的数学步骤。程序没有按测试 ID 查找答案。旧版每题都执行检索，第二版在独立新题中仅 7/32 题执行检索，在已见回归题中为 0/72。
- [固定顺序 Std](fresh_portable_fixed.json) 和 [固定顺序实数](fresh_real_fixed.json) 关闭模型排序与耗时校准，保留新版数学构造和核验器。与第二版默认首轮相比，固定顺序同样通过 20/32，首试成功 5 题，尝试 250 次，平均 599.6 毫秒，中位 370.3 毫秒。学习排序首试成功 18 题、共尝试 222 次，平均 629.0 毫秒，中位 342.9 毫秒。不同策略的单次代价差别很大。现有实验支持首试命中率提升，无法把全部提速或新增通过归功于模型排序。
- [INT8 和 gzip](../../docs/quantized.md) 将排序器文件从 528,780 字节缩至 73,808 字节。按需解码并缓存 128 行后，模型和打分器保留的 Python 分配量降低约 42.4%。单次打分从约 160 微秒增至 186 微秒，保留浮点默认值。[INT8 实测](portable_test_int8.json) 在 Std 回归题中也通过 42/42，首试成功 40 题。该组一次运行的端到端速度受系统负载影响，不用于推断量化的加速比。

## 独立核验与复现

第二版首轮导出的 92 条成功证明已交由独立的 Lean 进程编译并核对传递公理。查看 [新题 Std](fresh_portable.lean)、[新题实数](fresh_real.lean)、[回归 Std](portable_test.lean)、[回归实数](real_test.lean) 和另行复核的 [INT8 回归 Std](portable_test_int8.lean)。核验脚本还比对命题原文、搜索轨迹、模型及数据摘要。验证通过仅适用于输入的 Lean 声明。

在项目根目录运行下列命令。旧版会解压到项目内 `.tmp/ref` 并在需要时编译。新评测默认写入 `outputs`，随附 JSON 快照保留。`replay.py` 复查的是随附记录，并重新生成对应的 Lean 文件。下列 `nano.py bench` 现在使用项目当前版本。需要重新测第二版默认搜索时改用 `python -B scripts/reference_v2.py fresh_portable`，按需替换数据集名。

```powershell
python -B scripts/reference.py fresh_portable
python -B nano.py bench fresh_portable --timeout 2
python -B scripts/reference.py fresh_real
python -B nano.py bench fresh_real --timeout 4
python -B scripts/reference.py portable_test
python -B nano.py bench portable_test --timeout 2
python -B scripts/reference.py real_test
python -B nano.py bench real_test --timeout 4
python -B nano.py bench fresh_portable --timeout 2 --fixed
python -B nano.py bench fresh_real --timeout 4 --fixed
python -B nano.py bench portable_test --timeout 2 --int8
python -B scripts/replay.py v2/portable_test v2/real_test v2/fresh_portable v2/fresh_real
python -B scripts/replay.py v2/portable_test_int8
```

[配对统计脚本](../../scripts/compare.py) 检查数据摘要、ID 顺序、模型和预算，列出逐题得失和耗时变化。运行以下命令依次统计首轮、第二轮、固定顺序对照和上面自行生成的结果。

```powershell
python -B scripts/compare.py --dir reports/v2
python -B scripts/compare.py --dir reports/v2/repeat
python -B scripts/compare.py --dir reports/v2 --group fresh --reference fixed
python -B scripts/compare.py --dir outputs
```

更多资料见 [校准与训练](../../docs/training.md)、[CPU 端侧推理调研](../../docs/edge_optimization.md)、[证明搜索调研](../../docs/proof_optimization.md) 与 [运行说明](../../README.md)。
