# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Porto et al.’s conjecture on the Bell nonlocality and Kochen–Specker contextuality trade-off for binary cycles

## Original statement

    Let $n\ge 3$ be an integer. Consider the bipartite generalized Bell scenario in which Alice has two incompatible binary measurements and Bob has $n$ binary measurements $B_0,\ldots,B_{n-1}$ with contexts $\{B_i,B_{i+1}\}$, with indices read modulo $n$.
    
    For every normalized affine generalized Bell inequality $S_{\mathrm{GBell}}$ on joint behaviors, every normalized affine noncontextuality inequality $S_{\mathrm{NC}}$ on Bob’s behaviors, and every joint nonsignaling and nondisturbing (NSND) behavior $p$, prove that
    $$
    S_{\mathrm{GBell}}(p)+S_{\mathrm{NC}}(p^B)\le 1,
    $$
    where $p^B$ is Bob’s marginal.

## Source or original work

    Lucas E. A. Porto, Gabriel Ruffolo, Rafael Rabelo, Marcelo Terra Cunha, and Paweł Kurzyński, “Trade-off relations between Bell nonlocality and local Kochen–Specker contextuality in generalized Bell scenarios,” New Journal of Physics 26 (2024), 083028, DOI 10.1088/1367-2630/ad7167. The page numbers refer to arXiv:2405.02964v2. arXiv:2405.02964v2, §5.1, Conjecture 1, PDF p. 12, referring to equation (12) in §3, PDF p. 9. The binary two-setting scenario is specified in §2.3, PDF p. 7.

## Definitions and assumptions

    Write $p_{x,i}(a,b,c)$ for the joint probability of Alice’s outcome $a$ at setting $x\in\{0,1\}$ and Bob’s ordered outcomes $(b,c)$ in context $\{B_i,B_{i+1}\}$. All outcomes are binary. An NSND table is nonnegative, sums to $1$ at each $(x,i)$, and satisfies the equations below for all indicated indices and outcomes.
    $$
    \begin{aligned}
    \sum_b p_{x,i}(a,b,c)&=\sum_d p_{x,i+1}(a,c,d),\\
    \sum_a p_{x,i}(a,b,c)&=\sum_a p_{y,i}(a,b,c),\\
    \sum_{b,c}p_{x,i}(a,b,c)&=\sum_{b,c}p_{x,j}(a,b,c).
    \end{aligned}
    $$
    In particular, $p^B_i(b,c)=\sum_a p_{0,i}(a,b,c)$.
    
    The generalized-local set is the convex hull of product tables $\alpha_x(a)r_i(b,c)$. Each $\alpha_x$ is a probability distribution, and $r$ is a nondisturbing Bob table. Thus $r$ is nonnegative, normalized in each context, and obeys $\sum_b r_i(b,c)=\sum_d r_{i+1}(c,d)$. Bob’s noncontextual set is the convex hull of the deterministic context tables obtained by assigning a binary outcome to every $B_i$.
    
    Normalization means that $S_{\mathrm{GBell}}\le 0$ on generalized-local behaviors and that its attained maximum over NSND behaviors is $1$. It also means that $S_{\mathrm{NC}}\le 0$ on Bob’s noncontextual behaviors and that its attained maximum over Bob marginals of NSND behaviors is $1$.
