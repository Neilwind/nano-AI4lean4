# 第五版 CPU 限时评测

**留出结果。** 本轮最后 27 道公开题中，第二版与第五版通过相同的 9 道。新增算法改善了先前失败题型，对最后 27 道的通过率没有继续提升。评测使用 Lean 4.36.0。运行时只需要本地文件。

## 三轮开发怎样隔离题目

每次先冻结程序和新题，再运行旧版和当轮新版。第二版的源码与[哈希](../../scripts/reference_v2.py)一同保留。下表专列各次**首次接触**一批题时的结果。当轮完成后查阅了部分失败题，再优化后同一题集进入回归评测。不同题集难度差别较大。

| 当轮新题 | 同机第二版 | 当轮新版 | 新增 / 丢失 | 后续处理 |
| --- | ---: | ---: | ---: | --- |
| 第三版 · [48 道独立拟题](../../data/benchmarks/challenge.md) | 30/48 | [15/24](../v3/challenge_std.json) + [18/24](../v3/challenge_real.json) = 33/48 | 3 / 0 | 第四版开始用作回归 |
| 第四版 · [36 道公开扩展题](../../data/benchmarks/extended.md) | 12/36 | [13/36](../v4/extended_real.json) | 1 / 0 | 第五版开始用作回归 |
| 第五版 · [剩余 27 道公开题](../../data/benchmarks/remainder.md) | [9/27](remainder_real_before.json) | [9/27](remainder_real.json) | 0 / 0 | 未根据该组题目调整算法 |

两批公开题取自 [miniF2F Lean 4 固定版本](https://github.com/yangky11/miniF2F-lean4/tree/5746b7d6c47855ce1294bed87329618ff7f1bc31)。筛选只依据领域、去重、输入语法与本地环境类型检查，按 ID 摘要固定次序，选择前 36 题和余下全部 27 题。它们覆盖当前筛选规则通过的全部 63 题，不代表完整的 244 道测试题。文件名中的 `real` 表示使用 Mathlib，包含部分非实数命题。这些公开材料可能在其他来源出现过。未校对每道题与原始文字的语义等价性。

[第二版的 32 道独立题](../../data/benchmarks/fresh.md)在本轮最开始就转为回归材料。[验证分区](../../docs/training.md)参与了初版训练反馈或策略耗时拟合。所有版本共用相同的 18 类策略权重与本地校准文件。新版手工实现的数学推理规则也影响通过率，不能将全部变化归因于模型学习。

## 第五版分区结果

| 题集及本版 JSON | 第二版通过 | 第五版通过 | 第五版首试成功 | 第五版平均 ms | 导出证明 |
| --- | ---: | ---: | ---: | ---: | --- |
| 留出 [27 道](remainder_real.json) | 9 | 9 | 3 | 1137.9 | [Lean](remainder_real.lean) |
| 回归 [扩展 36 道](extended_real.json) | 12 | 28 | 26 | 1026.6 | [Lean](extended_real.lean) |
| 回归 [Challenge Std](challenge_std.json) | 14 | 24 | 24 | 311.6 | [Lean](challenge_std.lean) |
| 回归 [Challenge 实数](challenge_real.json) | 16 | 24 | 24 | 631.8 | [Lean](challenge_real.lean) |
| 回归 [Fresh Std](fresh_portable.json) | 9 | 16 | 16 | 158.5 | [Lean](fresh_portable.lean) |
| 回归 [Fresh 实数](fresh_real.json) | 11 | 16 | 16 | 446.0 | [Lean](fresh_real.lean) |
| 回归 [原 Std](portable_test.json) | 42 | 42 | 42 | 159.5 | [Lean](portable_test.lean) |
| 回归 [原实数](real_test.json) | 30 | 30 | 30 | 267.5 | [Lean](real_test.lean) |

188 道回归题合计 134 → 180 道通过。首批扩展题有 2 道超时，均按失败计。原 72 道的旧成绩保存在[第二版](../v2/README.md)。其余分区保留本轮相应的 `_before.json`。同一组第二版快照在后续报告中复用。除最终留出题外，增量改动均可能针对已经看到的失败模式。

[Std 验证](portable_valid.json)通过 33/34，[实数验证](real_valid.json)通过 20/20。唯一未通过的验证题下文给出反证。它仍按未通过统计。

## 时限与同机比较

- Std 每题 2 秒，Mathlib 每题 4 秒，两版都最多尝试 18 条候选。已预热。命题处理、计划生成、检索和全部 Lean 尝试共同计时。超时即判负并结束工作进程。重新加载 Lean 的时间与首次启动时间单列在 JSON 的 `restart_ms`、`startup_ms`，计入批次 `wall_s`。
- 最后一组初次独立运行的平均耗时为 378.0 → 1,137.9 毫秒，首选成功为 2 → 3 题，两版均未超时。两次启动时间分别为 8.98 和 23.59 秒。两版共享同一 Lean 二进制和导入，计时受到当时系统负载明显影响。没有删除慢的测量。
- [交替测量脚本](../../scripts/interleave.py)使用同一预热进程，轮换同一道题先跑旧搜索还是新搜索。旧搜索走兼容路径并现场构建检索索引。各自独立保存排序器和检索对象。前一次失败后插入无关的简单定理以清空失败快照，防止两次搜索复用同题失败状态。此实验用于解释速度，正式计分保留前述独立运行结果。

### 分开看速度和通过率

[同一进程逐题交替结果](remainder_real_paired.json)如下。两版在这 27 题上均无超时，未增加通过题。第五版平均用时比旧版高约 8.5%，不能声称整套系统对新题普遍加速。同期还在执行独立的本地核验，绝对毫秒数受机器负载影响。

| 搜索方式 | 通过 | 首试成功 | 平均 ms | 中位数 ms | P95 ms | 平均尝试 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 第二版兼容路径 | 9/27 | 2 | 908.8 | 733.9 | 2227.0 | 10.19 |
| 第五版 | 9/27 | 3 | 985.7 | 799.3 | 2603.3 | 10.44 |

第五版在三批回归题上减少了总候选数。32 道 Fresh 为 222 → 32，48 道 Challenge 为 323 → 48，36 道扩展题为 391 → 146。较长的构造式证明有时比多个简单尝试更耗时。Python 索引加载和 Lean 启动的单项实验见[优化记录](../../docs/research_v5.md)。

### 继续加大搜索是否有效

在正式测量后，只更改候选上限，在最后 27 道题上增测两次。三次都使用第五版、Mathlib 和单题 4 秒。三份记录中成功的 ID、完整导出代码和公理列表逐一相同。属于事后对照，不能当作另外两组独立新题。

| 上限与原始文件 | 通过 | 超时 | 尝试总数 | 平均 ms | 中位数 ms | 批次含启动 s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [12](budgets/limit_12.json) | 9/27 | 0 | 232 | 931.1 | 578.9 | 49.97 |
| [18，默认](remainder_real.json) | 9/27 | 0 | 282 | 1137.9 | 947.0 | 54.56 |
| [48](budgets/limit_48.json) | 9/27 | 3 | 337 | 1585.3 | 1331.3 | 136.84 |

把上限从 18 调至 12 后，少尝试 50 次，实测均值低 18.2%。增至 48 后，超时重启累计消耗约 71.5 秒。以上耗时来自不同批次。可以用 12 次作为低延迟选项，其他命题也可能要到后面的候选才能完成。保持默认值 18，不按留出集成绩改动默认参数。

本轮停止的依据是验证集的未解项已有内核反证，最后一组新题在增加证明规则与搜索次数后均无新增通过。没有证据表明继续扩大当前搜索能带来收益。这个观察限于当前程序、候选族、题库和时限，不构成最优性结论。

## 证明和题面审计

所有成功均由本机 Lean 核验，未放宽公理允许集合。八个非验证分区的 189 份成功证明已全部通过独立编译和传递公理审计。独立的 [复核脚本](../../scripts/replay.py) 核对题目、权重和校准文件摘要，重建搜索顺序，逐条验证输出是否保持原始声明，再编译导出的 Lean 源文件并执行 `#print axioms`。只允许 `propext`、`Classical.choice` 和 `Quot.sound`。未找到证明不表示命题为假。

启用 Mathlib 的自动化测试共 43 项，全部通过。另用新版兼容路径检查第二至第五版的归档报告，分别有 232、206、242 与 269 条逐题记录重建出相同候选前缀。该项包含重复测量，旨在检查历史报告可复核性，不计入通过题数。

有两道题已额外给出反证，原声明不改，原分母和失败记录保留。

- [mathd_numbertheory_126](../../examples/counterexample_126.lean) 的最小性前提固定了 x。取 x = 37、a = 1480 时，最大公约数为 40，最小公倍数为 1480，任何满足相同条件的 b 因 `gcd × lcm = b × 40` 都等于 1480。这样全部前提成立，结论 a = 8 却不成立。
- [mathd_algebra_208](../../examples/counterexample_208.lean) 在本项目的 Mathlib 导入下，`1000000^(1/3)` 的指数可按自然数除法解释。原式并未得到题目可能期待的实数立方根语义。Lean 已在完全相同的导入下证明整条等式的否定。换用其他导入时应重新核对重载记号，不能把该反证直接外推至其他环境。

## 复现

在项目根目录执行。[冻结清单](frozen.json) 记录评测当时的文件摘要。发布版更新了 `src/runtime.py` 和核验器的编译选项，重新构建的 `Worker.exe` 摘要会变化。另存了[第二版](../v3/v2_source.zip)、[第三版](../v3/v3_source.zip)、[第四版](../v4/v4_source.zip)的源文件。归档统一了时间戳，内部源码保持不变。实验命令默认写入 `outputs/`。独立复核重新生成报告对应的 Lean 文件，不改原始 JSON。

```powershell
python -B scripts/reference_v2.py remainder_real
python -B nano.py bench remainder_real --timeout 4
python -B scripts/compare.py --dir outputs --group remainder
python -B scripts/interleave.py remainder_real
python -B nano.py bench remainder_real --timeout 4 --attempts 12 --output outputs/limit_12.json
python -B nano.py bench remainder_real --timeout 4 --attempts 48 --output outputs/limit_48.json
python -B scripts/compare.py --dir reports/v3
python -B scripts/compare.py --dir reports/v4
python -B scripts/compare.py --dir reports/v5
python -B scripts/replay.py
$env:NANO_TEST_MATHLIB = '1'
python -B -m unittest discover -s tests -v
```

调研和方法见[第三至第五版优化实验](../../docs/research_v5.md)。完整使用方法见[项目首页](../../README.md)。
