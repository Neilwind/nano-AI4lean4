# miniF2F 扩展留出集

[extended_real.jsonl](extended_real.jsonl) 从项目内的 [miniF2F 测试分区](minif2f_test.jsonl) 中额外选取 36 条声明，其中代数 27 条，数论 9 条。文件名中的 `real` 表示使用本地 Mathlib 环境，其中也包含非实数命题。原始材料来自 [miniF2F Lean 4 移植版](https://github.com/yangky11/miniF2F-lean4/tree/5746b7d6c47855ce1294bed87329618ff7f1bc31)。来源及授权说明见[原数据集说明](README.md)。

## 冻结规则

1. 在 244 条公开测试声明中，取 ID 以 `algebra_`、`numbertheory_`、`mathd_algebra_`、`mathd_numbertheory_` 开头的 156 条。这一步使用来源分类，未根据题目预计通过率取舍。
2. 排除与以下材料 ID 或规范化声明相同的项。对照材料包括完整 miniF2F 验证分区、原 Std 和实数测试及验证子集、32 道 fresh 题、48 道 challenge 题、标准库训练声明、合成训练声明、LeanDojo 训练状态及两份验证反馈。反馈文件只提供 ID，另通过验证声明比对文本。规范化仅去掉定理声明前缀和名称、统一数域记法并忽略空白。候选之间按相同规则去重。
3. 按项目输入解析器的 Mathlib 模式检查字符、长度和单条声明格式，要求声明名称与 ID 相同，并能定位最外层结论。以上步骤后共有 80 条。
4. 按 ID 的 UTF-8 字节计算 SHA-256，按摘要升序排列。使用[离线 Mathlib 清单](../../vendor/mathlib.json)中的导入，关闭隐式变量，不打开附加命名空间。每条仅将顶层定理改写为返回 `Prop` 的定义，保持局部参数、假设、结论，交给 Lean 4.36.0 处理。按行归属剔除产生错误的声明，剩下 63 条。
5. 固定选择前 36 条，在仅含这些声明的独立进程中重复检查，36 条均通过。输出保留原始声明、ID、分区和来源路径，导入替换为本地模块清单，`opens` 设为空。定稿时没有运行证明搜索。

## 复核与适用范围

在项目根目录执行下列命令，脚本会依次启动两个独立 Lean 进程，分别检查候选池和最终分区。临时声明文件位于 `.tmp/extended/`。检查模式逐字节比对，省略 `--check` 会重新生成分区。

```powershell
python -B scripts/prepare_extended.py --check
```

冻结快照的 SHA-256 如下。

```text
ce70128a429751858c35b75d28962ca7a252f2fce32ef3f885e888f43bc2e456  data/benchmarks/minif2f_test.jsonl
091aa3bd2e82895035821651110d2ceea6a778222bc4664414bffae297c15a25  vendor/mathlib.json
2e81234395d4059ad2a1e0476d2c7894b316d2a7e5b5196963bd0be672601081  data/benchmarks/extended_real.jsonl
```

筛选受题目分类、接口字符、已有分区和本地可用模块影响，不能据此估计完整 miniF2F 测试分区的表现。文本去重不能排除变量重命名、数学等价及相似题型。公开题目也可能已在其他来源中出现。检查仅确认当前环境中声明可形成命题，没有校对原文题意、假设一致性或与完整 Mathlib 环境下重载记法的语义等价性。若依据本分区反馈调整算法，应把后续成绩列入回归评测。
