# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Relative convexity of polytope degree regions

## Original statement

    For every integer matrix $A\in\mathbb Z^{n\times d}$ and every degree threshold $k\in\{0,\ldots,d\}$, the set $S^{\ge k}(A)$ is convex relative to $S(A)$. Here $P_A(b)=\{x\in\mathbb R^d:Ax\le b\}$, $S(A)$ is the support cone of $A$, and
    $$
    S^{\ge k}(A)=\{b\in S(A):\deg h^*_{P_A(b)}\ge k\}.
    $$

## Source or original work

    Juliet Whidden, Lattice points in convex combinations of polytopes, arXiv:2612.21284v1, 2026. Section 1, Conjecture 1.3(i), p. 2, restated in Section 2, p. 4.

## Definitions and assumptions

    An element $b$ of $S(A)$ is an integer vector for which $P_A(b)$ is a full-dimensional integral polytope and every row hyperplane $A_i x=b_i$ supports $P_A(b)$. Thus every row has a nonzero normal, and equality is attained on $P_A(b)$ for every row. An integral polytope is the convex hull of a finite nonempty set of lattice points.
    
    Relative convexity means that for each finite nonempty family $b_1,\ldots,b_s\in S^{\ge k}(A)$ and real weights $\alpha_i\in[0,1]$ summing to one, if $b=\sum_i\alpha_i b_i$ lies in $S(A)$, then $b\in S^{\ge k}(A)$. By Proposition 1.2 and Theorem 2.3, the degree inequality for a support-cone member is equivalent to the existence of a lattice point in the ambient interior of $(d-k+1)P_A(b)=P_A((d-k+1)b)$.
