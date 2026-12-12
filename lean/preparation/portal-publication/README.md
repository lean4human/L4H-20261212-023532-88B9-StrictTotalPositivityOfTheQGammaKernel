# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strict Total Positivity of the q-Gamma Hankel Kernel

## Original statement

    For every real $q$ with $0<q<1$, is the kernel $K_q(x,y)=\Gamma_q(x+y)$ on $(0,\infty)\times(0,\infty)$ strictly totally positive of every order?
    
    In other words, for every integer $m\ge 1$ and every two strictly increasing lists of positive real numbers $0<x_1<\cdots<x_m$ and $0<y_1<\cdots<y_m$, does
    $$
    \det\bigl[\Gamma_q(x_i+y_j)\bigr]_{i,j=1}^m>0
    $$
    hold?

## Source or original work

    Dmitrii Karp, Anna Vishnyakova and Yi Zhang, Unimodality preservation by ratios of functional series and integral transforms, 2025, second arXiv version. Section Three, printed page seven, Example Seven, the paragraph stating the continuous kernel conjecture.

## Definitions and assumptions

    For real $0<q<1$ and $z>0$, use the product definition of the q-gamma function. For each finite index $n\ge 0$, take the empty product at $n=0$ to be one.
    
    $$
    (a;q)_n=\prod_{k=0}^{n-1}(1-aq^k),\qquad
    (a;q)_\infty=\prod_{k=0}^{\infty}(1-aq^k),\qquad
    \Gamma_q(z)=(1-q)^{1-z}\frac{(q;q)_\infty}{(q^z;q)_\infty}.
    $$
