# Lean 核验器的 CPU 优化

核验器仍以单行 JSON 交互，输入定理名与一条完整声明，成功返回 Lean 实际记录的公理列表。操作只用本地 Lean 4.36.0 的模块和内存。Python 侧的单题总时限覆盖所有候选，超时仍会结束工作进程。

## 改动

- **预读依赖。** 常规 Lean 文件在没有 `module` 头时需要传递导入的各个 olean 与 IR 文件。借助 Lean 的任务池提前读取同一层的依赖，同一模块只排队一次。最后仍按深度优先的依赖顺序提交，由单线程调用 Lean 的 `finalizeImport`，保留完整依赖、环境扩展与零信任级别。每个进程只有一个基础环境，设为持久对象，进程退出后由系统回收。
- **复用失败后的局部分析。** 同一条声明连续试多个证明时，把紧邻的上一次失败快照传给 Lean 官方的 `processCommandsIncrementally`。每次仍从相同的初始环境与空命令状态出发，真正能否复用定理头或部分策略由 Lean 的语法和位置检查决定。更换声明、成功或解析失败就丢弃旧快照。没有把之前的结果直接作为新判定。
- **压缩重复诊断。** 前端只展示第一个失败原因。同一声明连续失败时，仅第一次完整渲染 elaboration 错误。后续失败返回 `tactic failed`，语法错误仍保留详情。
- **保留拒绝条件。** 先将输入完整解析为单条 theorem 命令。核验程序拒绝已存在的名字、额外命令、Lean 错误、缺失的内核定理以及类型或证明中的占位符。传递公理只允许 `propext`、`Classical.choice` 和 `Quot.sound`。关闭异步 elaboration，核验成功必须在截止时间内返回。

曾试验直接调用单命令 elaborator 并关闭 IDE 信息树。它在固定回放中没有稳定提速，且关闭信息树与 Lean 增量前端的部分处理不兼容，最终保留官方的完整增量前端。

## 固定候选回放

[独立脚本](../scripts/bench_worker.py)按 [Std 基础验证报告](../reports/portable_valid_base.json)逐条恢复 34 个验证命题的 179 次候选，包含未通过的尝试。每条检查成功与否和成功时的公理集合。另有 17 个断言检查同名重试、占位证明、额外声明、未经允许的公理及跨命题隔离。附加断言不计入表内时间。这里固定了候选，未运行策略排序或检索。

测试采用 Lean 4.36.0，`LEAN_NUM_THREADS=2`，使用相同的 C 后端和动态库编译。按旧、新、新、旧的顺序启动独立进程。启动时间从创建子进程到读取 READY。核验时间包含本地管道交互。

| 版本与次序 | 启动 | 179 次合计 | 单次中位数 |
| --- | ---: | ---: | ---: |
| 旧版，第 1 次 | 5539.56 ms | 9198.92 ms | 30.17 ms |
| 新版，第 1 次 | 3842.23 ms | 5332.91 ms | 10.10 ms |
| 新版，第 2 次 | 3525.44 ms | 5739.59 ms | 11.11 ms |
| 旧版，第 2 次 | 4838.61 ms | 8161.62 ms | 28.08 ms |

两轮的启动时间均值从 5.19 秒降到 3.68 秒，候选核验总时间均值从 8.68 秒降到 5.54 秒，分别缩短约 29% 和 36%。机器同时有其他本地任务，且运行次数有限，不能将这些百分比直接用于端到端速度预测。单候选命中的题无法从重试时的增量复用获益。

同份最终源码的预部署二进制还通过 [实数验证报告](../reports/real_valid_base.json) 中 20 个声明、72 次候选的核对。该次启动用时 22.31 秒，候选核验合计 12.82 秒。此项只做兼容性检查，没有配对测量旧版。

## 重建与诊断

在项目根目录运行以下命令。重建前关闭占用该二进制的 Windows 进程。

```powershell
python -B nano.py build
python -B scripts/bench_worker.py
python -B scripts/bench_worker.py --core
python -B scripts/bench_worker.py --dataset real
```

第三版开始可用 `--core` 在只导入 Init 的环境中重新检查相同的 Std 候选序列与拒绝条件，见[对照实验](research_v5.md)。

如需交替对照，可在重建前将旧版核验器备份到 `.tmp/worker-old/Worker.exe`。

```powershell
python -B scripts/bench_worker.py --worker .tmp/worker-old/Worker.exe --worker build/Worker.exe --rounds 2
```

并行预读使用固定版本的 [Lean.Environment](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Environment.lean) 内部加载 API，专门针对普通文件的完整导入。增量接口见 [Lean.Elab.Frontend](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Elab/Frontend.lean)。升级 Lean 时需复核这些接口和导入规则后重新构建。当前版本可在启动前用 `$env:NANO_SERIAL_IMPORT = '1'` 跳过预读，改由 `Lean.importModules` 加载，便于排查兼容性。恢复默认可在当前终端执行 `Remove-Item Env:NANO_SERIAL_IMPORT`。这只控制加载方式，不改变验证强度。
