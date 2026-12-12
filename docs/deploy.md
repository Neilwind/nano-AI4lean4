# NanoLean 离线部署

## 给使用者

**在 Windows x64 上，选一个 ZIP，全部解压，双击 `NanoLean.exe`。** 保留预填的题目，按 Ctrl+Enter，出现「Lean 核验通过」后点击「复制源码」。可以在预热期间提交题目。全程使用本机 CPU，无需账户、联网、安装 Python 或配置 Lean。

| 选择 | 适用范围 | 建议可用空间，含原 ZIP |
| --- | --- | ---: |
| Full 完整版 | 默认推荐。包含 Std 和本项目使用的 Mathlib 子集，支持实数代数、素数等 | 6 GB |
| Std 精简版 | 自然数、整数运算、基础数论、同余 | 2 GB |

压缩包内已有中文 `使用说明.txt`。从本机向另一台电脑离线分发时，只需复制一个 ZIP。不要打包自己的工作目录或已经使用过的输出目录。两个版本都能独立运行，无需叠加解压。

1. 选择可写的短路径，用「全部解压」把所有文件放在一起。保留启动程序旁的 `app` 和 `examples`。
2. 在桌面窗口输入一条 Lean 4 数学命题。可以粘贴 `∀ n : Nat, n ≤ n + 2`。Full 版试用实数代数时可直接选「实数平方」。当前不接受中文题面。
3. 默认每题 2 秒，复杂实数题可试 4 秒。首次加载或切换库可能需要几十秒，慢速磁盘可能更久。桌面版在预热结束后开始单题计时，超过时限直接计为失败。失败不能判定原命题为假。
4. 更新时将新包完整解压到另一个目录，保留需要的证明文件。退出程序后可移动或移除整个旧目录。无需修改注册表或系统环境变量。

## 遇到问题

首先在解压目录双击 `环境自检.cmd`。它检查写权限、Python、Tcl/Tk、Lean 版本、本地模型，并实际核验正确和错误的示例。Full 版还会加载 Mathlib。只需等待检查结束。

| 现象 | 处理 |
| --- | --- |
| 双击后启动失败、缺少运行库 | 确认是 Windows x64，使用短而可写的本地路径重新完整解压。请勿直接在压缩包预览中启动或单独复制 EXE。 |
| 界面正在加载 | 可先提交一题，等待自动运行。反复启动会重新加载库。 |
| 找不到实数、素数等定义 | 使用 Full 并选择 Mathlib。命令行加 `--mathlib`。Full 只带[指定模块](../vendor/mathlib/README.md)，无法任意导入整个 Mathlib。 |
| 输出文件未生成 | 仅证明成功时写入。命令行文件路径相对于解压目录，输出用 `outputs\名称.lean`，避开 `app`。 |
| Windows 提示未知发布者 | 本地构建的启动器未进行代码签名。先核实文件来源，遵循设备安全策略。摘要可检查文件在复制过程中是否损坏。 |

要核对完整版，先从可信来源取得对应的 `.zip.sha256` 文件。在 ZIP 所在目录打开 PowerShell，以下命令应返回 `True`。精简版将 `Full` 替换为 `Std`。

```powershell
$zip = 'NanoLean-Full-win64.zip'
$expected = ((Get-Content -Raw "$zip.sha256") -split '\s+')[0]
(Get-FileHash -Algorithm SHA256 $zip).Hash -eq $expected
```

## 接入其他程序

在解压后的目录中打开 PowerShell。第一条命令核验取模题，第二条输出 JSON，第三条开启可连续输入多题的常驻进程。按 `:q` 回车退出。

```powershell
.\nano.cmd prove --warm --timeout 2 --file examples\mod.txt --output outputs\mod.lean
.\nano.cmd prove --warm --timeout 2 --file examples\mod.txt --json
.\nano.cmd shell --timeout 2 --json
```

`prove` 的退出码 0 表示证明通过，1 表示未通过，2 常见于参数或环境错误。`--warm` 把加载时间单独记为 `warmup_ms`，省略它会把初始化计入单题预算。使用 `shell --json` 时每行发送一条 UTF-8 命题，从标准输出逐行读取 JSON，状态提示走标准错误。

源码目录提供[独立的 Python 调用示例](../examples/use_portable.py)。在现有 Python 程序中复制 `prove` 函数，将第一项参数设为解压目录即可。它调用包内解释器，命题通过标准输入传递。读取结果时先检查 `passed`，通过后再取 `code`。只使用受信任的本地数学输入。

## 重新打包

以下步骤仅供维护者在源码目录内使用。生成的 ZIP、解压目录和运行时均为本地产物，不随 Git 源码分发。构建使用开发版 Python 3.12 和 Lean 4.36.0 的 Windows x64 工具链，后者提供编译器。必要时将 `NANO_LEAN` 指向真实的 `lean.exe`。

已准备好运行时和依赖的本机可直接离线运行以下命令。打包会更新 `dist` 中同名 ZIP 和摘要文件，已解压目录保持原样。

```powershell
python -B scripts/portable.py
python -B scripts/verify_portable.py std
python -B scripts/verify_portable.py full
```

- 只需精简版时用 `python -B scripts/portable.py --std-only` 并仅验证 `std`。依赖未变且已有缓存时，可加 `--reuse` 复用已压缩的 Lean 文件。
- 从源码首次准备依赖时，按[便携 Python 构建说明](python_runtime.md)及 [Mathlib 恢复说明](../vendor/mathlib/README.md)操作。有对应缓存时运行 `python -B scripts/portable_python.py` 和 `python -B scripts/fetch_mathlib.py` 即可离线恢复。显式加 `--download` 才允许获取缺失的公开依赖。Std 无需第二步。
- 验证脚本会校验 SHA-256、解压到项目内的新目录并检查 CRC，再屏蔽系统 Python、Lean 和 elan 的路径，运行命令行证明、导出文件及隐藏窗口首题测试。每次完整验证会在 `.tmp` 中保留一份解压副本。可用 `--dest dist/NanoLean` 指定新的空目录，`--retest --dest dist/NanoLean` 只复测已有目录，跳过 ZIP 校验。
- 分发包按清单收集本地模型、运行库、应用代码、公开示例和许可文件。训练集、评测报告、个人输出、临时目录不随包分发。
