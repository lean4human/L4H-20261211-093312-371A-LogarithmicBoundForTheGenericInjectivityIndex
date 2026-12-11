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

    Here $\log$ is the natural logarithm and products have exactly $k$ factors. The full-span condition is the nonvanishing of at least one maximal minor of the matrix of word coordinates. Thus, for a given length, one linearly independent tuple witnessing full span suffices to prove the generic condition. This gives the witness formulation in the Lean target. Any two-dimensional witness extends to each permitted larger dimension by inclusion of subspaces. Consequently the bound with constants uniform in $d$ is equivalent to the bound for $d=2$, and also to a logarithmic upper bound for each fixed $d\ge 2$. When $D>1$, a one-dimensional subspace has powers of dimension at most one.
