# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do all prefix corrections in Cloitre’s V-toothpick sequence vanish?

## Original statement

    Let \(e_j(c)=[z^j]E_c(z)\) be the degree-\(j\) coefficient of the signed V-toothpick kernel at column \(c\). For each \(j\ge 1\), put \(p_j=2^{\lfloor\log_2 j\rfloor+2}\) and
    \[
    \pi_j(r)=e_j\bigl(j-1+((r-j+1)\bmod p_j)\bigr),\qquad 0\le r<p_j.
    \]
    The remainder of the signed integer \(r-j+1\) is taken in \(\{0,\ldots,p_j-1\}\).
    
    For every integer \(j\ge 1\) and every integer \(c\) with \(0\le c\le j-2\), does the prefix agree with its period translate and the period-list entry,
    \[
    e_j(c)=e_j(c+p_j)=\pi_j(c\bmod p_j),
    \]
    so that the prefix correction \(\eta_j(c)=e_j(c)-\pi_j(c\bmod p_j)\) vanishes? For \(j=1\) the prefix is empty.

## Source or original work

    Benoît Cloitre, On the V-toothpick sequence, arXiv:2611.23172v1 (2026). §9 (p. 30), using (43) in §8.4 (p. 29) and (17) in §4.5 (p. 14).

## Definitions and assumptions

    In the honeycomb graph, \(A(x,y)=(0,x,y)\) is adjacent to \(B(x,y)\), \(B(x-1,y)\), and \(B(x,y-1)\), where \(B(x,y)=(1,x,y)\). For a power of two \(M>c\), take
    \[
    \Omega_{M,c}=\{(b,x,y): b\in\{0,1\},\ x,y\in\mathbb Z,\ x,y\ge 0,\ x+y<M,\ 2x+y+b<2M-c\}.
    \]
    Write \(L_{M,c}(z)\) for its birth polynomial, seeded at \(A(0,0)\) at time zero. At each tick, vertices born on the previous tick propose to their retained neighbors. An untouched vertex receiving exactly one proposal is born, and one receiving several proposals is blocked. Both statuses persist. The coefficient of \(z^t\) in \(L_{M,c}\) counts births at time \(t\). Equation (17) defines
    \[
    E_c(z)=z^{-(2M-c-1)}\bigl(L_{M,c}(z)-L_{M,c+1}(z)\bigr).
    \]
    Lemma 17 makes this independent of \(M\), and the Lean target uses the least eligible \(M\). Coefficients and corrections are integers.
