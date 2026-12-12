# Lean 4 算术策略训练集

`lean_train.jsonl` 收录 2507 条已发表的定理片段，含自然数 979 条、整数 1261 条、有理数 267 条。
从 [Lean 4.36.0 源码](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/lean/Init/Data) 的 29 个算术模块提取，包含整除、同余运算、最大公约数、乘方与不等式等。
固定提交为 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，生成文件的 SHA-256 为 `a3059df943c308f89b75b9272a8eb7d3ef991a669bc511a4b9a492cf03ed02e0`。

## 离线重建

在项目根目录运行 `python scripts/prepare_training.py --check` 可重新提取并比对现有数据和说明。去掉 `--check` 可重新生成。
脚本默认读取当前用户已经安装的官方 Lean 4.36.0，也可用 `--lean-home 路径` 指定同时包含 `bin`、`src/lean` 和 `LICENSE` 的发行包根目录。
只用 Python 标准库和 Lean，自行调用具体的 Lean 可执行文件，无需启动 elan 或下载依赖。

## 格式与适用范围

每行一个 UTF-8 JSON 对象。`id` 是完整常量名，`statement` 是去掉属性与修饰符的定理声明，`proof` 是以 `by` 开头的证明。
`source` 与 `line` 指向该提交下的原文件和起始行号，行号从 1 开始。
`proof_kind` 为 `tactic` 的 1631 条保留原策略，另有 876 条单行证明项标为 `term`，其中 `rfl` 转为 `by rfl`，其余转为 `by exact 项`。
提取器使用 Lean 语法树辨认声明及证明边界，核对编译库中相同名称的定理及其所在模块，再对转换后的声明做语法解析。
只保留语法解析成功的简单赋值声明。跳过方程式、多行证明项、带附加终止说明或局部定义的声明，并排除 `sorry`、`admit` 等占位符。

这些片段用于学习策略分布。它们保留原文件中依赖命名空间、局部变量和记号的写法，未逐条恢复上下文或单独重验。
评测必须使用独立的题目。直接用这些命题测试会使证明器有机会引用标准库中的同名答案。

## 来源与版权

下表列出有样本的原文件，文件散列按 LF 换行计算。源代码的版权、作者署名和 Apache 2.0 许可文本附后。
本项目对源码做了摘录、筛选、格式转化及上述证明项改写。

| 源文件 | 样本 | SHA-256 |
| --- | ---: | --- |
| `src/lean/Init/Data/Int/Basic.lean` | 7 | `3eb0cffab46abec89c702c72a12a29c0bc9b4666d82ab43c7cd79d01e4f8ea72` |
| `src/lean/Init/Data/Int/Compare.lean` | 11 | `dad8c93067d59e2cbfbc38079f3c3a2468d32156dde521527ce6737c87dae208` |
| `src/lean/Init/Data/Int/DivMod/Basic.lean` | 9 | `3b831c3aee5aea53a8c40eb6332e5bd8de74b3e552df183da1f70412da978e95` |
| `src/lean/Init/Data/Int/DivMod/Bootstrap.lean` | 50 | `bd55b51820dbc53925d34190fcb5de38afc5d6b3528759101fe6da87973026c1` |
| `src/lean/Init/Data/Int/DivMod/Lemmas.lean` | 455 | `3675ff5212781c8b30e8e3b780e95aa31d6842ebd26a96d79f776c147e0cd32f` |
| `src/lean/Init/Data/Int/DivMod/Pow.lean` | 4 | `c2e594cd63e093a8e39d6b73306bc76211da2be18a2f711c50c4a2d39a06fb49` |
| `src/lean/Init/Data/Int/Gcd.lean` | 195 | `b0ff98e0d337270d2c8703771b4ba639b80696fc3ab39512126877231836170f` |
| `src/lean/Init/Data/Int/Lemmas.lean` | 128 | `84a9cbfa60b94eafdf86b23bc15d710386767930aa3e3c0a273ddbd99b55e01f` |
| `src/lean/Init/Data/Int/LemmasAux.lean` | 57 | `0825a8f73573a8c6d26e2a9f2c7d13161f2c0fd6d59726fd4ed55c0e00ff6ef8` |
| `src/lean/Init/Data/Int/Order.lean` | 323 | `a92a3e1832b1c0b7e5dd8a66f3b101b0a4ba5abc2bedffd31d767a09f448d753` |
| `src/lean/Init/Data/Int/Pow.lean` | 22 | `398fa945ac68449be11d47e73322df956fd3da2c44f2af232602baaef8c24f8b` |
| `src/lean/Init/Data/Nat/Basic.lean` | 241 | `33ad9b6c54390d03b88774388f829f0871265ebcf926f11a9aa275c8bf98054d` |
| `src/lean/Init/Data/Nat/Compare.lean` | 10 | `276ed8bb20e86143475fd016fb282e00b33c3f66012d4cdc0cbdb5706ff83d2f` |
| `src/lean/Init/Data/Nat/Coprime.lean` | 39 | `05b67b9e50bb0b92ba80dc4a8074580c14a8bdcdbdc150486f4796d104c8426a` |
| `src/lean/Init/Data/Nat/Div/Basic.lean` | 54 | `0c8fc51180b0d4fb6319e8a44acd7999f3a1b3aad21d8da5c0ad575914f9d120` |
| `src/lean/Init/Data/Nat/Div/Lemmas.lean` | 36 | `d1aad60aa5d00bb7111af2603e32b896a0db97234c7ed4c3f0b37acd5da3def3` |
| `src/lean/Init/Data/Nat/Dvd.lean` | 31 | `12cd37a3909fddc05c1f5541662d1a099c083aa1084777ded9d583c7a6780f96` |
| `src/lean/Init/Data/Nat/Gcd.lean` | 95 | `672c96102205b59a47742be74c959ed780ba319713baaa8a2eeede2cdc46cbea` |
| `src/lean/Init/Data/Nat/Lcm.lean` | 53 | `c4accc5e10306750e0c990d43eebf4b02bf8444bb3a56be6c4aef663bcf5018c` |
| `src/lean/Init/Data/Nat/Lemmas.lean` | 366 | `749bd2dff09bbdeb506452821de7dbce5ab74de90f2b645bf57b73261d5f042d` |
| `src/lean/Init/Data/Nat/Log2.lean` | 1 | `8a4f220b2ef46bf434e0bafd4274e9a897674d665f1863024c77e74ae16766d4` |
| `src/lean/Init/Data/Nat/MinMax.lean` | 27 | `8421d0c74512a48937f454d411278900d15aa6dca67d8e7617d6604369194cd2` |
| `src/lean/Init/Data/Nat/Mod.lean` | 12 | `08624fdf16e09f65f3f7bf07e9d8ee7dedd4cbebe0c4006756af3de15e3cd83d` |
| `src/lean/Init/Data/Nat/PowMod.lean` | 3 | `a534a2b696b4a6f17bf988efa717c744c034044438374e19ca878c2cb17e3ea4` |
| `src/lean/Init/Data/Nat/Power2/Basic.lean` | 3 | `7953cbe00921321fa73432c7b30464390674409f615146d21e2b3f6792efe2aa` |
| `src/lean/Init/Data/Nat/Power2/Lemmas.lean` | 6 | `c6197ce8f28b7d5434da1625c13ecfc33989809fdc3b70b12d692037f1121cc3` |
| `src/lean/Init/Data/Nat/Sqrt/Lemmas.lean` | 2 | `e0527b1ac296129fc01678ef43aef51a170e31f728f1d5747cdb8092a3b6ecdb` |
| `src/lean/Init/Data/Rat/Basic.lean` | 2 | `30b77ea0918aa986f6617bef4ad99a8d79cd538a714c9f05134bcb6a5e490cc8` |
| `src/lean/Init/Data/Rat/Lemmas.lean` | 265 | `fb4134a5287f2ece513f686633599ecfcab42e78893fd32f3c9a721b1346b401` |

`Int/Basic.lean`

```text
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura

The integers, with addition, multiplication, and subtraction.
```

`Int/Compare.lean`

```text
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro, Paul Reichert
```

`Int/DivMod/Basic.lean`、`Int/DivMod/Bootstrap.lean`

```text
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Mario Carneiro
```

`Int/DivMod/Lemmas.lean`

```text
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Mario Carneiro, Kim Morrison, Markus Himmel
```

`Int/DivMod/Pow.lean`

```text
Copyright (c) 2025 Lean FRO, LLC All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
```

`Int/Gcd.lean`

```text
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Markus Himmel
```

`Int/Lemmas.lean`、`Int/Order.lean`、`Int/Pow.lean`

```text
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Deniz Aydin, Floris van Doorn, Mario Carneiro
```

`Int/LemmasAux.lean`、`Nat/Div/Lemmas.lean`

```text
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
```

`Nat/Basic.lean`

```text
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Leonardo de Moura
```

`Nat/Compare.lean`、`Nat/Dvd.lean`、`Nat/MinMax.lean`、`Nat/Sqrt/Lemmas.lean`

```text
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
```

`Nat/Coprime.lean`

```text
Copyright (c) 2014 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro
```

`Nat/Div/Basic.lean`

```text
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
```

`Nat/Gcd.lean`

```text
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro, Markus Himmel
```

`Nat/Lcm.lean`

```text
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro, Markus Himmel
```

`Nat/Lemmas.lean`

```text
Copyright (c) 2014 Floris van Doorn (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro, Floris van Doorn
```

`Nat/Log2.lean`

```text
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner, Robin Arnez
```

`Nat/Mod.lean`

```text
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
```

`Nat/PowMod.lean`

```text
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
```

`Nat/Power2/Basic.lean`

```text
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
```

`Nat/Power2/Lemmas.lean`

```text
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel, Adomas Baliuka
```

`Rat/Basic.lean`

```text
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
```

`Rat/Lemmas.lean`

```text
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Johannes Hölzl, Robin Arnez
```

## 发行包 LICENSE 原文

```text
Apache License 2.0 (Apache)
Apache License
Version 2.0, January 2004
http://www.apache.org/licenses/

TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

1. Definitions.

"License" shall mean the terms and conditions for use, reproduction, and distribution as defined by Sections 1 through 9 of this document.

"Licensor" shall mean the copyright owner or entity authorized by the copyright owner that is granting the License.

"Legal Entity" shall mean the union of the acting entity and all other entities that control, are controlled by, or are under common control with that entity. For the purposes of this definition, "control" means (i) the power, direct or indirect, to cause the direction or management of such entity, whether by contract or otherwise, or (ii) ownership of fifty percent (50%) or more of the outstanding shares, or (iii) beneficial ownership of such entity.

"You" (or "Your") shall mean an individual or Legal Entity exercising permissions granted by this License.

"Source" form shall mean the preferred form for making modifications, including but not limited to software source code, documentation source, and configuration files.

"Object" form shall mean any form resulting from mechanical transformation or translation of a Source form, including but not limited to compiled object code, generated documentation, and conversions to other media types.

"Work" shall mean the work of authorship, whether in Source or Object form, made available under the License, as indicated by a copyright notice that is included in or attached to the work (an example is provided in the Appendix below).

"Derivative Works" shall mean any work, whether in Source or Object form, that is based on (or derived from) the Work and for which the editorial revisions, annotations, elaborations, or other modifications represent, as a whole, an original work of authorship. For the purposes of this License, Derivative Works shall not include works that remain separable from, or merely link (or bind by name) to the interfaces of, the Work and Derivative Works thereof.

"Contribution" shall mean any work of authorship, including the original version of the Work and any modifications or additions to that Work or Derivative Works thereof, that is intentionally submitted to Licensor for inclusion in the Work by the copyright owner or by an individual or Legal Entity authorized to submit on behalf of the copyright owner. For the purposes of this definition, "submitted" means any form of electronic, verbal, or written communication sent to the Licensor or its representatives, including but not limited to communication on electronic mailing lists, source code control systems, and issue tracking systems that are managed by, or on behalf of, the Licensor for the purpose of discussing and improving the Work, but excluding communication that is conspicuously marked or otherwise designated in writing by the copyright owner as "Not a Contribution."

"Contributor" shall mean Licensor and any individual or Legal Entity on behalf of whom a Contribution has been received by Licensor and subsequently incorporated within the Work.

2. Grant of Copyright License.

Subject to the terms and conditions of this License, each Contributor hereby grants to You a perpetual, worldwide, non-exclusive, no-charge, royalty-free, irrevocable copyright license to reproduce, prepare Derivative Works of, publicly display, publicly perform, sublicense, and distribute the Work and such Derivative Works in Source or Object form.

3. Grant of Patent License.

Subject to the terms and conditions of this License, each Contributor hereby grants to You a perpetual, worldwide, non-exclusive, no-charge, royalty-free, irrevocable (except as stated in this section) patent license to make, have made, use, offer to sell, sell, import, and otherwise transfer the Work, where such license applies only to those patent claims licensable by such Contributor that are necessarily infringed by their Contribution(s) alone or by combination of their Contribution(s) with the Work to which such Contribution(s) was submitted. If You institute patent litigation against any entity (including a cross-claim or counterclaim in a lawsuit) alleging that the Work or a Contribution incorporated within the Work constitutes direct or contributory patent infringement, then any patent licenses granted to You under this License for that Work shall terminate as of the date such litigation is filed.

4. Redistribution.

You may reproduce and distribute copies of the Work or Derivative Works thereof in any medium, with or without modifications, and in Source or Object form, provided that You meet the following conditions:

1. You must give any other recipients of the Work or Derivative Works a copy of this License; and

2. You must cause any modified files to carry prominent notices stating that You changed the files; and

3. You must retain, in the Source form of any Derivative Works that You distribute, all copyright, patent, trademark, and attribution notices from the Source form of the Work, excluding those notices that do not pertain to any part of the Derivative Works; and

4. If the Work includes a "NOTICE" text file as part of its distribution, then any Derivative Works that You distribute must include a readable copy of the attribution notices contained within such NOTICE file, excluding those notices that do not pertain to any part of the Derivative Works, in at least one of the following places: within a NOTICE text file distributed as part of the Derivative Works; within the Source form or documentation, if provided along with the Derivative Works; or, within a display generated by the Derivative Works, if and wherever such third-party notices normally appear. The contents of the NOTICE file are for informational purposes only and do not modify the License. You may add Your own attribution notices within Derivative Works that You distribute, alongside or as an addendum to the NOTICE text from the Work, provided that such additional attribution notices cannot be construed as modifying the License.

You may add Your own copyright statement to Your modifications and may provide additional or different license terms and conditions for use, reproduction, or distribution of Your modifications, or for any such Derivative Works as a whole, provided Your use, reproduction, and distribution of the Work otherwise complies with the conditions stated in this License.

5. Submission of Contributions.

Unless You explicitly state otherwise, any Contribution intentionally submitted for inclusion in the Work by You to the Licensor shall be under the terms and conditions of this License, without any additional terms or conditions. Notwithstanding the above, nothing herein shall supersede or modify the terms of any separate license agreement you may have executed with Licensor regarding such Contributions.

6. Trademarks.

This License does not grant permission to use the trade names, trademarks, service marks, or product names of the Licensor, except as required for reasonable and customary use in describing the origin of the Work and reproducing the content of the NOTICE file.

7. Disclaimer of Warranty.

Unless required by applicable law or agreed to in writing, Licensor provides the Work (and each Contributor provides its Contributions) on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied, including, without limitation, any warranties or conditions of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A PARTICULAR PURPOSE. You are solely responsible for determining the appropriateness of using or redistributing the Work and assume any risks associated with Your exercise of permissions under this License.

8. Limitation of Liability.

In no event and under no legal theory, whether in tort (including negligence), contract, or otherwise, unless required by applicable law (such as deliberate and grossly negligent acts) or agreed to in writing, shall any Contributor be liable to You for damages, including any direct, indirect, special, incidental, or consequential damages of any character arising as a result of this License or out of the use or inability to use the Work (including but not limited to damages for loss of goodwill, work stoppage, computer failure or malfunction, or any and all other commercial damages or losses), even if such Contributor has been advised of the possibility of such damages.

9. Accepting Warranty or Additional Liability.

While redistributing the Work or Derivative Works thereof, You may choose to offer, and charge a fee for, acceptance of support, warranty, indemnity, or other liability obligations and/or rights consistent with this License. However, in accepting such obligations, You may act only on Your own behalf and on Your sole responsibility, not on behalf of any other Contributor, and only if You agree to indemnify, defend, and hold each Contributor harmless for any liability incurred by, or claims asserted against, such Contributor by reason of your accepting any such warranty or additional liability.
```
