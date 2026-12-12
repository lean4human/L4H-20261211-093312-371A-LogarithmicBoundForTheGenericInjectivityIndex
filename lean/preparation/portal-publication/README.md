# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Logarithmic bound for the generic injectivity index

## Original statement

    For integers $D\ge 2$ and $2\le d\le D^2$, let $L$ be a $d$-dimensional complex linear subspace of $M_D(\mathbb C)$. For each positive integer $k$, set
    $$
    L^k=\operatorname{span}_{\mathbb C}\{X_1\cdots X_k:X_1,\ldots,X_k\in L\}.
    $$
    Let $GC_{D,d}$ be the least positive $k$ for which $L^k=M_D(\mathbb C)$ on a nonempty Zariski-open subset of the Grassmannian of $d$-dimensional subspaces of $M_D(\mathbb C)$.
    
    The conjecture in the original preprint asserts a logarithmic upper bound on $GC_{D,d}$ as $D$ grows. Show that there are a real constant $C>0$ and an integer $D_0\ge 2$ such that
    $$
    GC_{D,d}\le C\log D
    \qquad\text{for all }D\ge D_0\text{ and }2\le d\le D^2.
    $$

## Source or original work

    Adam Czapliński, Mateusz Michałek, and Tim Seynnaeve. Uniform matrix product states from an algebraic geometer’s point of view. Original preprint, 2019, Section Three, subsection One, Remark Three dot Four, printed page nine.

## Definitions and assumptions

    Here $\log$ is the natural logarithm and products have exactly $k$ factors. The full-span condition holds exactly when the matrix of word coordinates has a nonzero minor of order $D^2$. If there are fewer than $D^2$ word columns, no such minor exists. Thus, for a given length, one linearly independent tuple witnessing full span suffices to prove the generic condition. This gives the witness formulation in the Lean target. Any two-dimensional witness extends to each permitted larger dimension by inclusion of subspaces. Consequently the bound with constants uniform in $d$ is equivalent to the bound for $d=2$, and also to a logarithmic upper bound for each fixed $d\ge 2$. When $D>1$, a one-dimensional subspace has powers of dimension at most one.

## Source attribution

Authors: Adam Czapliński, Mateusz Michałek, Tim Seynnaeve

Location: Section Three, subsection One, Remark Three dot Four, printed page nine of the original preprint. Section Three, subsection Four restates the index using matrix tuples.

Czapliński, Michałek, and Seynnaeve explicitly conjectured the logarithmic bound. Jia and Capel subsequently proved a logarithmic generic quantum Wielandt bound.

Previous manuscript commit: `f0d6221a8419891b42afad2c61624811adbaa238`

## 中文题面

设 $D\ge 2$ 和 $2\le d\le D^2$ 为整数，$L$ 是 $M_D(\mathbb C)$ 中的 $d$ 维复线性子空间。对每个正整数 $k$，定义
$$
L^k=\operatorname{span}_{\mathbb C}\{X_1\cdots X_k:X_1,\ldots,X_k\in L\}.
$$
在 $M_D(\mathbb C)$ 的 $d$ 维子空间所组成的格拉斯曼簇上，使等式 $L^k=M_D(\mathbb C)$ 在某个非空 Zariski 开集上成立的最小正整数 $k$，记为 $GC_{D,d}$。

预印本原文猜想，当 $D$ 增长时，$GC_{D,d}$ 有对数上界。证明存在实常数 $C>0$ 和整数 $D_0\ge 2$，使得
$$
GC_{D,d}\le C\log D
\qquad\text{对所有 }D\ge D_0\text{ 和 }2\le d\le D^2\text{ 成立。}
$$

## 中文假设

这里 $\log$ 表示自然对数，乘积恰有 $k$ 个因子。把各矩阵字的坐标排成列，满张成当且仅当这个矩阵至少有一个非零的 $D^2$ 阶子式。如果字列数少于 $D^2$，则不存在这样的子式。因此在指定长度上，一个线性无关且满张成的矩阵组就足以推出泛型结论。Lean 目标采用这个存在性表述。包含某个二维见证的任一允许维数的子空间在同一长度也满张成。因此，对 $d$ 一致的上界等价于 $d=2$ 时的上界，也等价于对每个固定 $d\ge 2$ 都有对数上界。当 $D>1$ 时，一维子空间的各次幂维数至多为一。
