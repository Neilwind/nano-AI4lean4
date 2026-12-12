# 用有理数配平方构造 Lean 证明

[实数证明模块](../src/real_v3.py) 对结构匹配的目标至多提交一条候选证明。Python 负责找辅助式，Lean 负责核验。求解器无需外部数值优化包，也不在运行时联网。

## 研究依据

[John Harrison 的平方和方法](https://www.cl.cam.ac.uk/~jrh13/papers/sos.pdf)将寻找非线性不等式的证书和在证明器内检查证书分开。已有 Lean 4 项目 [leanprover/sos](https://github.com/leanprover/sos) 展示了使用 CSDP、将浮点 Gram 矩阵有理化并在 Lean 中验证的完整流程。[Isabelle 的 Sum of Squares 实现](https://isabelle.in.tum.de/website-Isabelle2025-1/dist/library/HOL/HOL-Analysis/ISABELLE_HOME/src/HOL/Library/Sum_of_Squares/sum_of_squares.ML.html) 也可用于理解如何组织搜索和验证。

本机要求限制单题时间。为减少启动外部求解器的代价，项目选择直接对低次多项式做精确有理数运算。二次型逐项配方，四次式只枚举少量 Gram 矩阵。无法得到证书时交给其他策略继续搜索。上面这些项目仅用作调研参考。

## 三个例子

### 有线性约束的二次极值

假设 `x + 2*y = 3`，要证明 `x^2 - 2*x + y^2 + 4*y + 5 ≥ 36/5`。程序计算使约束平面与目标等值面相切的乘数，配平方后得到两个一次式。生成的核验步骤是

```lean
linarith only [h, sq_nonneg (5 * x - 11), sq_nonneg (5 * y - 2)]
```

该方法也能处理同方向半空间约束。程序会检查所用乘数的符号。另有规则把等式两边同时平方、提取二次式的有理根、对柯西不等式的线性目标添加平方界限。

### 四次式

对 `a^3*b + b^3*a ≤ a^4+b^4`，把 `a^2`、`a*b` 和 `b^2` 视作变量。在这种表示下，`(a*b)^2` 与 `a^2*b^2` 的系数分配会改变矩阵，原多项式保持不变。程序在有限种分配间寻找可配平方的矩阵，并优先使用平方项更少的结果。

```lean
linarith only [sq_nonneg (2 * (a * b) - (a ^ 2) - (b ^ 2)), sq_nonneg ((a ^ 2) - (b ^ 2))]
```

### 根式与倒数

实数平方根之和或差可以先由 `Real.sqrt_mul` 得到乘积，再由 `sq_eq_sq₀` 把两边平方。平方前要在 Lean 内证明符号条件。根式之差需要比较两个被开方数。已知乘积不是完全平方数时，候选可以保留符号平方根。对互为倒数的两个分式，先用 `field_simp` 证明乘积为 1，再使用平方差或正性。缺少非零条件、顺序或正性证明时，这些步骤可能失败。

## 边界与核验

只对显式实数变量、有限项数和系数大小的表达式生成候选。二次式至多处理 6 个变量，四次式至多处理 4 个变量。单个多项式子表达式长度、语法树节点数、分数位数及输出长度都有限制。表示的次数主要为 2 或 4，不覆盖一般多项式优化问题。配方搜索失败不能推出命题为假。

[专项测试](../tests/test_real_v3.py) 有 21 条正确变体和 3 条故意改错的反例。测试同时覆盖正负根式差、符号下标、权重、线性约束、分母和嵌套幂上限。正例与反例都是开发测试，不能用来估计未知题的通过率。以下命令会调用本地 Mathlib 检查全组候选。

```powershell
$env:NANO_TEST_MATHLIB = '1'
python -B -m unittest discover -s tests -p test_real_v3.py -v
```
