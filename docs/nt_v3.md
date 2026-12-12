# 第三版的整除、同余与最大公约数证明

[数论生成器](../src/nt_v3.py) 在 Std 环境中提出三类证明。Python 负责选择引理、构造表达式和排除明显不适用的候选。Lean 核验每个步骤。开发时使用了第二版已知失败题，因此新覆盖的 5 道题属于回归测试。

## 先求余，再检查有限表

对 `6 ∣ n ^ 3 - n`，先证明 `n ^ 3 % 6 = n % 6`。把幂底数改写为 `n % 6`，就只需检查 0 至 5 六个余数。自然数使用 [Nat.pow_mod](https://lean-lang.org/doc/api/Init/Data/Nat/Lemmas.html#Nat.pow_mod)，整数使用 [Int.mul_emod](https://lean-lang.org/doc/api/Init/Data/Int/DivMod/Bootstrap.html#Int.mul_emod) 对指数归纳证明对应的幂同余式。对于负整数也用非负的欧几里得余数。自然数有截断减法，因此只在最外层被整除的差上使用两边同余这个充分条件。

非线性部分化简后，让 Lean 的 [decide](https://lean-lang.org/doc/api/Init/Tactics.html) 检查有限表，再让 [omega](https://lean-lang.org/doc/api/Lean/Elab/Tactic/Omega.html) 处理余数界、整除条件与最后的线性推论。这个组合用到了模数为常数时的线性化。Lean 的实现说明引用了 William Pugh 的 [The Omega Test](https://doi.org/10.1145/125826.125848)。不使用 `native_decide`。

例如有条件 `y % 2 = 1` 时，证明 `y ^ 2 % 8 = 1` 只需保留余数表中的奇数行。前提模数必须整除目标模数，才能直接在表上判断该条件。也支持同一个余数表达式的多个析取分支，例如 `m ^ 2 % 4 = 0 ∨ m ^ 2 % 4 = 1`。

## 组合整除引理

把 `a ∣ b` 看作从 a 到 b 的边，以目标除数为起点按层搜索。找到一条链后用 [Nat.dvd_trans 与相关引理](https://lean-lang.org/doc/api/Init/Data/Nat/Dvd.html) 或对应的整数引理合并证明。和与差需两项都能被目标除数整除，乘积只需找到一个这样的因子。正整数次幂用递推展开一次即可。例如在 `a ∣ b`、`b ∣ c` 下可推出 `a ∣ b ^ 2 - 7 * c ^ 4`。

## 用整数系数消元求公约数

对正系数 k、j 和自然数 n，设 A = kn + u，B = jn + v，g = gcd(k,j)。由 [Nat.gcd_dvd_left 和 Nat.gcd_dvd_right](https://lean-lang.org/doc/api/Init/Data/Nat/Gcd.html) 得到 gcd(A,B) 整除 A 和 B。分别乘 j/g 和 k/g 后作差即可消去 n。根据两个常数的大小选取减法方向。若差为 1，就证明了互素。若差是某个正常数 d，且 d 还整除 A 和 B 的全部系数，则可证 gcd(A,B) = d。否则仍可用非零差作上界。

若题目已给出 `Nat.gcd a b = d` 与 `a + b = s` 且 s > d，可以分别排除 a 或 b 为零的情况，再把两条整除关系与次序条件交给 `omega`。这一步并不保证所有和与公约数约束都有唯一解。

## 限制与复测

同余分支最多处理两个变量、36 个余数赋值、10 个算术运算、4 个同余前提及 6 个析取项。指数为 1 到 12 的常数。整除关系图最多 32 条边，搜索深度上限为 6。算法会跳过不支持的表达式，其他候选可以继续搜索。编译与内核检查仍受单题总时限约束。

[专项测试](../tests/test_nt_v3.py) 包含 14 个交给本地 Lean 核验的变式和 14 个反例或范围检查。可在项目根目录复测。

```powershell
python -B -m unittest discover -s tests -p test_nt_v3.py -v
```
