# 第四版的 Std 数论与归纳证明

[实现](../src/nt_v4.py) 在已有候选之外增加五种证明构造。开发时参考了第三版 `challenge_std` 中的 5 道未解题，全部现已通过本地 Lean 核验。这 5 道题用于开发，不能用来估计新题通过率。

## 多项式最大公约数

设 f 和 g 是单变量自然数多项式。尝试长除法求非负系数商 q 和正常数余数 r。生成的证明先用 [Nat.gcd_dvd](https://lean-lang.org/doc/api/Init/Data/Nat/Gcd.html#Nat.gcd_dvd) 得到公约数整除 f 和 g，再证明它整除 f − qg。由 `grind` 检查 f = qg + r，`omega` 检查截断减法，最后得到公约数至多为 r。若 r = 1 就得到互素。系数不整除、商有负系数或余数不是正常数时跳过。当前多项式次数上限为 6。

## 互素、幂与整除

若 a 与 b 互素，则 a 与 b 的自然数次幂也互素。若另有 a 整除该幂，直接应用 [Nat.Coprime.eq_one_of_dvd](https://lean-lang.org/doc/api/Init/Data/Nat/Coprime.html#Nat.Coprime.eq_one_of_dvd)。类似地可以在 a 整除 bc 时消去互素因子 b。此类候选只需组合已有引理，无需枚举幂。

## 最小公倍数和相邻倍数

由 [Nat.lcm_eq_left_iff_dvd](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Data/Nat/Lcm.lean) 将最小公倍数等式化为 b 整除 a。若 k 是目标中的倍数，证明 kb − a 被 b 整除且小于 b，就能推出这个差为零。仍需在 Lean 中由上下界推出 a = kb，因为自然数减法在零处截断。

## 非线性假设的余数投影

若目标是模 m 的等式或常数整除，检查假设中的幂是否满足每个余数 i 都有 iᵈ ≡ i (mod m)。对满足条件的幂，沿用[第三版](nt_v3.md)的幂同余证明，用 `decide` 独立核验表格，再用 [omega](https://lean-lang.org/doc/api/Lean/Elab/Tactic/Omega.html) 组合这些线性余数事实。当前支持 2 至 12 的模数、2 至 9 的指数与最多 5 个不同幂项。例如由两个整数的立方差是 18，可知两数之差被 3 整除。

## 多项式与指数函数比较

要证 nᵈ ≤ bⁿ，寻找起点 s，使 sᵈ ≤ bˢ 且关于 i 的多项式 b(i+s)ᵈ − (i+s+1)ᵈ 的所有系数非负。程序按二项式公式推测这些系数，Lean 证明对应的多项式恒等式，再对 i 归纳。起点以前的有限区间由 `decide` 核验，允许指定例外或给出下界。搜索限于 s ≤ 32、2 ≤ d ≤ 5 和 2 ≤ b ≤ 9。

## 复测

[自动化测试](../tests/test_nt_v4.py) 包含 9 道独立变式的 Lean 核验和 7 个边界检查。该组变式用于实现测试，不计入独立基准分数。

```powershell
python -B -m unittest discover -s tests -p test_nt_v4.py -v
```
