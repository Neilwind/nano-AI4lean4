# 初版 CPU 评测

当前版本的限时结果、独立题集和优化前后对照请见 [第五版报告](v5/README.md)，另保留[第二版报告](v2/README.md)。本页保留初版数据供历史复核。

使用 Lean 4.36.0，核验进程用 Lean 自带编译器和共享库构建。评测均在本地完成。模型是 [policy.json](../models/policy.json)，训练数据与调整方法见 [训练说明](../docs/training.md)。

## 测试结论

在两个互不重叠的测试子集中，**共证明 59 / 72 题**。其中 31 份 Std 证明和 28 份 Mathlib 证明已经用独立的 Lean 命令行重新编译并通过公理审计。其余 13 题在候选预算内没有找到证明。两组时限不同，建议分别看成绩。

| 测试集与策略 | 时限 | 通过 | 首条候选通过 | 全体中位数 | P95 | 平均耗时 | 平均尝试 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Std 学习排序](portable_test.json) | 2 s | 31/42 (73.8%) | 26 | 92.5 ms | 1073.8 ms | 272.2 ms | 5.69 |
| [Std 固定顺序](portable_test_fixed.json) | 2 s | 31/42 (73.8%) | 16 | 128.4 ms | 1089.3 ms | 278.0 ms | 5.86 |
| [实数学习排序](real_test.json) | 4 s | 28/30 (93.3%) | 19 | 331.1 ms | 1841.8 ms | 605.7 ms | 3.13 |
| [实数固定顺序](real_test_fixed.json) | 4 s | 28/30 (93.3%) | 19 | 357.8 ms | 1579.4 ms | 602.6 ms | 3.27 |

两种方式使用相同候选、数域过滤规则、检索、尝试上限和单题预算。固定组关闭模型排序。学习排序在 Std 组首条候选多通过 10 题，中位耗时降低约 28%。两组最终通过数均未提高。实数组中位耗时略降，但 P95 和平均耗时略有上升。这里各测一次，结果受系统负载和内存缓存影响，不能据此断言整体提速。

学习排序组 Std 预热约 4.99 秒，包含预热的整批时间为 16.51 秒。Mathlib 预热约 26.12 秒，整批为 44.50 秒。单独循环 5 遍这 72 条命题测得，策略打分中位数约 0.24 毫秒，检索中位数约 3.13 毫秒。其余耗时主要是 Lean 加载、尝试和核验。

### 复核证明

- [31 份 Std 测试证明](portable_test.lean) 和 [28 份实数测试证明](real_test.lean)
- [Std 对照证明](portable_test_fixed.lean) 和 [实数对照证明](real_test_fixed.lean)
- [Std 基础模型验证证明](portable_valid_base.lean) 和 [实数基础模型验证证明](real_valid_base.lean)

在项目根目录执行下面的命令。第一条只复核学习排序测试结果，第二条复核全部 6 份快照。脚本对照数据集和模型哈希、定理 ID、原始目标、候选顺序及时间预算，并重新生成上面的 Lean 源码文件。随后独立调用 Lean，核对每条定理的 `#print axioms` 结果。

```powershell
python -B scripts/replay.py portable_test real_test
python -B scripts/replay.py portable_test real_test portable_test_fixed real_test_fixed portable_valid_base real_valid_base
```

每份 JSON 中都有 config、summary、records。records 还保留未通过的题目、诊断和搜索记录。ranking 是过滤前策略族排名，trace 是实际按顺序完成的候选。实际超时时，最后一个被终止的候选可能只计入 attempts。

### 评测约定与限制

- 预先按 [Std 兼容性](../data/benchmarks/README.md) 与 [实数语法](../data/benchmarks/real.md) 选择子集。两组合计覆盖 miniF2F 测试分区 244 道中的 72 道。剩余 172 道未计入本次测试，不能将子集结果解读为完整 miniF2F 成绩。
- 每题最多 18 个候选。在环境就绪后开始计时，包含解析、排序、检索、构造及 Lean 接受证明所需的全部尝试。成功率分母包含所有选入题目，任何超时、未解、输入无效或运行错误都记为失败。统计时间包含失败题。P95 使用最近秩法。
- 本次正式测试没有触发超时。另用极短时限和模拟迟到成功验证了超时路径，覆盖模型初始化、Lean 预热、进行中的证明及下一题重新启动。
- [Std 验证集](portable_valid_base.json) 通过 26/34，[实数验证集](real_valid_base.json) 通过 19/20。这 45 条成功策略反馈已用于最终模型训练，不能把验证集和测试集合并计算泛化成绩。
- 目前还不支持自动理解中文题面、任意 Mathlib 定义或完整的竞赛数学证明。某道题没有解出也不能用作数学反例。
