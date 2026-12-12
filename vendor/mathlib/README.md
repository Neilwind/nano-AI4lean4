# Mathlib 4.36.0 离线子集

本项目使用 [Mathlib 4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) 的 1,575 个编译模块，配套 Lean 4.36.0。项目根目录下的 [vendor/mathlib.json](../mathlib.json) 列出了 20 个入口模块和 8 个库搜索目录。路径均相对于项目根目录。请按列表导入，`import Mathlib` 需要完整库。

入口包含实数、平方根、素数、整除和同余的相关定义，以及 `ring`、`linarith`、`norm_num`、`positivity`、`field_simp`、`interval_cases`、`linear_combination` 等证明策略。使用新版 `Mathlib.Basic.Real.Basic` 和 `Mathlib.Analysis.Real.Sqrt`，本地也保留兼容旧入口的两个模块。Std 模式独立运行。

## 还原和验证

平时直接运行证明工具即可。以下命令在项目根目录使用，不调用 Git、Lake 或全局安装器。

```powershell
# 校验本地压缩包的 SHA-256
python -B scripts/fetch_mathlib.py --check

# 从已有压缩包离线还原
python -B scripts/fetch_mathlib.py

# 如果缺少压缩包，显式选择从官方公开缓存下载
python -B scripts/fetch_mathlib.py --download
```

默认使用当前用户目录下已安装的 Lean 4.36.0 工具链。也可用 `--lean` 指向工具链中的实际 `lean.exe`，相同目录需有 `leantar.exe`。下载只对官方 `https://cache.mathlib.org/mathlib4-master/f/` 下固定的缓存文件发出 HTTPS GET。脚本首先比对 [清单](artifacts.sha256) 本身的摘要，再逐个校验缓存文件。压缩包保存在项目的 `.tmp/mathlib-artifacts/`，编译模块解包至 `vendor/mathlib/.lake/`。

以下命令仅为当前 PowerShell 进程配置搜索路径，并运行一个真实的 Lean 核验示例。首次加载大量模块可能耗时数十秒，应将冷启动耗时与已预热服务的单题耗时分别记录。

```powershell
$config = Get-Content -Raw vendor/mathlib.json | ConvertFrom-Json
$env:LEAN_PATH = ($config.paths | ForEach-Object { (Resolve-Path $_).Path }) -join [IO.Path]::PathSeparator
$lean = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe"
$imports = ($config.modules | ForEach-Object { "import $_" }) -join "`n"
"$imports`nexample (x : Real) : (x+1)^2 = x^2 + 2*x + 1 := by ring`nexample : Nat.Prime 11 := by norm_num" | & $lean --stdin
```

## 来源和许可

[sources.json](sources.json) 记录 Mathlib 与其上游依赖的公开仓库和提交号。缓存文件名按该版 [Cache/Hashing.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Cache/Hashing.lean) 的计算方式，从官方源码和锁定依赖得到。`artifacts.sha256` 的三列依次为下载后记录的 SHA-256、官方缓存文件名、Lean 模块名。这里的摘要用于复现同一份下载内容，未做单独的上游签名认证。

Mathlib、aesop、batteries、importGraph、LeanSearchClient、plausible、proofwidgets 和 Qq 使用 Apache-2.0。依赖清单中的 Cli 使用 MIT 许可。各仓库的原始许可证保留在 [LICENSES](LICENSES/) 目录。
