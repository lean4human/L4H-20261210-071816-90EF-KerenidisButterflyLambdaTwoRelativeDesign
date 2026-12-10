# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kerenidis's Conjecture 20 on the relative exterior-square butterfly 2-design bound

## Original statement

    Let $n=2^K$ for $K\in\mathbb{N}$ and let $W_n$ be the single-particle unitary of the single-pass unitary butterfly with independent uniformly random parameters, as defined in equations (13)–(14) of the paper. Write $V_n=\Lambda^2\mathbb{C}^n$ and $A(U)=\Lambda^2(U)^{\otimes 2}$ acting on $V_n\otimes V_n$. Define the second-moment maps on $\operatorname{End}(V_n\otimes V_n)$ by
    $$
    \Phi_B(Y)=\mathbb{E}[A(W_n)Y A(W_n)^\dagger],\qquad
    \Phi_H(Y)=\int_{U(n)} A(U)Y A(U)^\dagger\,d\mu_H(U),
    $$
    where $\mu_H$ is normalized Haar probability on $U(n)$. For such maps, $F\preceq G$ means that $G-F$ is completely positive.
    
    Is there a real constant $c$ and a natural number $N_0$ such that for every $K\in\mathbb{N}$ with $n=2^K\geq N_0$, there is a real $\varepsilon$ with $0\leq\varepsilon\leq c/n$ satisfying
    $$
    (1-\varepsilon)\Phi_H\preceq\Phi_B\preceq(1+\varepsilon)\Phi_H?
    $$
    This is the relative $O(1/n)$ error assertion of Conjecture 20, equation (39).

## Source or original work

    Iordanis Kerenidis, Scalable Quantum Machine Learning: Trainability, Expressivity and Efficiency, arXiv:2607.24014v2 (2026), DOI 10.48550/arXiv.2607.24014. §IV, Conjecture 20, p. 16 (PDF p. 16), equations (38)–(39), relative CP inequalities. The circuit is specified in §III C, p. 10, equations (13)–(14), with RBS in equation (8), p. 8.

## Definitions and assumptions

    Index the $n$ modes by binary strings of length $K$, identifying bit $0$ with stride $1$. In layer $\ell=1,\ldots,K$, apply the full-width phase diagonal $D_\ell$ followed by the disjoint RBS blocks $R_\ell$ on pairs that differ only in bit $\ell-1$. The single-particle diagonal entry at mode $j$ is
    $$
    (D_\ell)_{jj}=\exp\!\left(i\left(\tfrac12\sum_{a=0}^{n-1}\varphi_{\ell,a}-\varphi_{\ell,j}\right)\right).
    $$
    Each RBS block has matrix $\begin{pmatrix}\cos\theta&\sin\theta\\-\sin\theta&\cos\theta\end{pmatrix}$ in the two-mode basis. All RBS angles and all phase angles are independent uniform variables on $[0,2\pi)$. The circuit is $W_n=(R_K D_K)\cdots(R_1D_1)$. In the ordered wedge basis $e_i\wedge e_j$ with $i<j$, the entries of $\Lambda^2(U)$ are the corresponding two-by-two minors of $U$. Complete positivity includes complex linearity and positivity of every finite matrix amplification.
