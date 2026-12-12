# 使用与评测指南

## 示例

在 Mathlib 模式输入下面的声明，保留变量、假设和结论即可。

```lean
theorem solve_system (x y : ℝ) (h₁ : x + y = 7) (h₂ : 3 * x + y = 45) :
  x ^ 2 - y ^ 2 = 217
```

下面是首版生成并核验的分步证明。新版先尝试预计耗时更短的候选，可能直接输出 `grind`。完整导入在 [examples/linear.lean](../examples/linear.lean)。

```lean
theorem solve_system (x y : ℝ) (h₁ : x + y = 7) (h₂ : 3 * x + y = 45) :
    x ^ 2 - y ^ 2 = 217 := by
  have hv0 : x = 19 := by linarith
  have hv1 : y = -12 := by linarith
  norm_num [hv0, hv1]
```

更多示例见 [取模](../examples/mod.lean)、[平方展开](../examples/square.lean) 和 [第五版的证明文件](../reports/v5/README.md)。

## 命令行

使用便携包时，在解压后的目录中打开 PowerShell。以下命令无需本机 Python。

```powershell
.\nano.cmd doctor
.\nano.cmd shell
.\nano.cmd prove --file examples\mod.txt --warm --timeout 2 --output outputs\mod.lean
.\nano.cmd shell --mathlib --timeout 4
```

最后一条需要 Full 版。按 Ctrl+C 或输入 `:q` 退出交互模式。其他程序可通过 `--json` 读取结果，见 [Python 调用示例](../examples/use_portable.py)。源码维护者可参考[便携包构建与验证](../docs/deploy.md#重新打包)。

## 从源码运行

在项目根目录打开 PowerShell。需安装 Python 3.12 和 Lean 4.36.0，桌面使用 Tk。首次运行可执行 `python -B nano.py build` 编译核验器。如需实数和素数，先按 [Mathlib 说明](../vendor/mathlib/README.md) 恢复模块。多题优先使用 `shell`，它只预热一次。每行输入一条命题，用 `:q` 退出。

```powershell
python -B nano.py shell --timeout 2
python -B nano.py shell --core --timeout 2
python -B nano.py shell --mathlib --timeout 4
python -B nano.py shell --mathlib --timeout 4 --attempts 12
python -B nano.py shell --int8 --timeout 2
```

也可以一次只证明一题，支持 UTF-8 文件、命令行文本或标准输入。

```powershell
python -B nano.py prove "theorem add_bound (x y : Nat) (h : x ≤ y) : x + 3 ≤ y + 3"
python -B nano.py prove "∀ n : Nat, n + 1 > n" --warm --timeout 2 --json
python -B nano.py prove --file examples/mod.txt --warm --timeout 2 --output outputs/mod.lean
python -B nano.py prove --file examples/linear.txt --mathlib --warm --timeout 4 --output outputs/linear.lean
```

- 接受单条 `theorem`、`lemma`、`example` 或直接给出一个命题表达式。使用显式绑定。可省略标题，例如 `∀ n : Nat, n ≤ n + 2`。Std 中将 `ℕ`、`ℤ`、`ℚ` 展开为 `Nat`、`Int`、`Rat`。
- 输入上限 4096 个字符。不要粘贴导入、注释、完整文件、已有证明、`sorry` 或自定义命令。程序可以接受末尾留空的 `:= by`。Mathlib 采用 [20 个本地入口模块](../vendor/mathlib.json)，完整库和任意用户工程的语法没有接入。
- `--attempts` 控制单题最多候选数，默认 18。仅在核验成功时写出 `--output`。如复用旧文件名，失败时已有文件保持原样，请以本次退出码和 `passed` 为准。
- `--core` 在 `shell` 与 `prove` 中仅导入 Init，适合简单整数和自然数题，启动更快。它和 `--mathlib` 互斥。默认 Std 的可用声明更丰富。
- 若优先低延迟，可试 `--attempts 12`。在 27 道公开留出题的追加实验中，12、18 和 48 次都通过相同的 9 道。12 次用时最短。更少的候选可能丢失其他题的证明，默认仍为 18 次。
- `prove` 成功退出码为 0，未通过为 1，参数或初始化错误可返回 2。`--json` 包含结果、尝试次数、耗时、完整源码、公理依赖、模型排序及逐步搜索记录。`failed` 只表示当前预算内没有找到证明，不能用来断言命题为假。

## 时间预算

| 模式 | 计时范围 | 默认时限 |
| --- | --- | --- |
| 桌面、shell、bench、prove --warm | 环境就绪后，命题解析、策略排序、引理检索、全部候选和 Lean 核验共同计时 | 2 秒 |
| prove 单次冷启动 | 包含模型初始化与 Lean 加载，机器较慢时可显式修改 | Std 12 秒，Mathlib 90 秒 |

统一使用 `--timeout` 指定秒数，允许小数，范围为大于 0 且不超过 3600。到达截止时间直接记为 `timeout`、`passed=false`，即使迟到的证明正确也不给分。超时后终止核验子进程，重新预热才能继续下一题。界面、交互模式和批量评测会自动重新预热。系统回收进程、打印和写文件可能令墙钟时间多出少量开销，计分不延长。

预热时间随系统负载波动较大，尤其是 Mathlib。**若要求计入模型和 Lean 初始化，请使用不带 `--warm` 的 `prove --timeout`**。预算从程序读取题目后开始，Python 解释器启动和题目文件读取不计入。

## 模型与核验

[训练脚本](../scripts/train.py)用 6,106 条样本拟合一个 18 类策略排序器。第二版用 1,038 次本机 Lean 尝试的结果校准候选顺序，还能为整除、因数、幂、模运算、单项式方程和根式生成证明。只有搜索到依赖外部引理的候选时，才构造并查询本地标准库索引。

桌面和命令行默认使用 [浮点版](../models/policy.json)，约 516 KiB。命令行 `--int8` 启用 [INT8 压缩版](../models/policy.int8.gz)，约 72 KiB。它能降低排序器常驻内存，但本机纯打分略慢，且不会压缩 Lean 本身。详见 [量化实测](../docs/quantized.md)。

后续三轮增加了存在见证合成、同余与互素推理、平方和及区间不等式、归纳、有限求和和整数系数消元。数学构造器与学习排序器共用一个时限。检索按需读取预计算索引。见[第三至第五版优化实验](../docs/research_v5.md)、[CPU 端侧推理](../docs/edge_optimization.md)、[证明搜索](../docs/proof_optimization.md)、[Lean 核验器](../docs/worker.md) 和 [首版选型](../docs/research_zh.md)。目前采用本地小模型，未微调 llama.cpp 大语言模型。

[Lean 核验进程](../src/Worker.lean)只接收单条声明，复用初始环境，每个候选独立检查，不保留上一道题的声明。只有 Lean 内核确认加入的定理才可能通过。程序排除占位证明并检查传递公理依赖，仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。它面向本机受信任的数学输入，不应作为公开的任意 Lean 代码执行服务。

## 评测结果与复现

| 题集 | 第五版评测用途 | 第二版通过 | 第五版通过 |
| --- | --- | ---: | ---: |
| [miniF2F 扩展剩余题](../data/benchmarks/remainder.md) | 最终留出 | 9/27 | 9/27 |
| [miniF2F 首批扩展](../data/benchmarks/extended.md) | 已见回归 | 12/36 | 28/36 |
| [Challenge](../data/benchmarks/challenge.md) | 已见回归 | 30/48 | 48/48 |
| [Fresh](../data/benchmarks/fresh.md) | 已见回归 | 20/32 | 32/32 |
| [miniF2F 原子集](../reports/v2/README.md) | 已见回归 | 72/72 | 72/72 |

Std 单题限时 2 秒，Mathlib 限时 4 秒，每题最多 18 个候选。新算法解决了多类已见题，但在最后 27 道题上没有新增通过。同一进程交替实测的单题均值为 909 → 986 毫秒。详见[第五版原始结果、速度对照与公理审计](../reports/v5/README.md)。不能把回归成绩外推到完整 miniF2F 或未见题。

```powershell
python -B nano.py bench portable_test --timeout 2
python -B nano.py bench real_test --timeout 4
python -B nano.py bench fresh_portable --timeout 2
python -B nano.py bench fresh_real --timeout 4
python -B nano.py bench challenge_std --timeout 2
python -B nano.py bench challenge_real --timeout 4
python -B nano.py bench extended_real --timeout 4
python -B nano.py bench remainder_real --timeout 4
python -B nano.py bench portable_test --timeout 2 --fixed
python -B scripts/compare.py
python -B scripts/replay.py
$env:NANO_TEST_MATHLIB = '1'
python -B -m unittest discover -s tests -v
```

`bench` 默认把新结果写到 `outputs/`。随附的 `reports/` 保存本次评测快照，`scripts/replay.py` 读取这些快照并将成功证明交给独立的 Lean 进程。训练语料、许可证、反馈和复现命令见 [训练说明](../docs/training.md)。
