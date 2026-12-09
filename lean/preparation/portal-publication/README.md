# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kulhandjian–Hanzo Conjecture 24 on the distance of binary Singer–quadric codes

## Original statement

    For every integer $d\ge 2$ and every primitive element $\alpha$ of $K=\mathbb F_{2^{d+1}}$, the binary Singer–quadric code $\mathcal Q(2,d)$ has $u=M_Q\tau_H=\mathbf{1}$ and minimum Pauli distance $2$. More explicitly, $Z_iZ_j=(e_i+e_j,0)$ lies in the centralizer $\mathcal C$ for every pair of distinct positions $i,j$. The operator $Z_0Z_1$ lies in $\mathcal C\setminus\mathcal S$ and has weight $2$, and every element of $\mathcal C\setminus\mathcal S$ has weight at least $2$. Here $e_i$ is the coordinate unit vector at $i$.

## Source or original work

    Michel Kulhandjian and Lajos Hanzo, arXiv:2610.02392v1, §VII.E, Proposition 23 and Conjecture 24, p. 19. §X, p. 27 asks for an analytical settlement. §V.A, p. 11 and Appendix A, pp. 27–28 specify the construction.

## Definitions and assumptions

    Fix $q=2$ and set $n=2^{d+1}-1$. A primitive $\alpha$ has multiplicative order $n$. Index the positions by $0,\ldots,n-1$. Write $\operatorname{Tr}$ for the trace from $K$ to $\mathbb F_2$. The binary indicators $(\tau_H)_i$ and $(\tau_Q)_i$ are $1$ exactly when $\operatorname{Tr}(\alpha^i)=0$ and $\operatorname{Tr}(\alpha^{3i})=0$, respectively. Use the circulant convention $\operatorname{circ}(v)_{ij}=v_{(i-j)\bmod n}$. Put $A=\operatorname{circ}(\tau_H)$, $M_Q=\operatorname{circ}(\tau_Q)$ and $H=(H_z\mid H_x)=(A\mid M_QA)$ over $\mathbb F_2$. The stabilizer space $\mathcal S$ is the row space of $H$. The centralizer $\mathcal C$ consists of the binary pairs $(a,b)$ satisfying $aH_x^{\mathsf T}=bH_z^{\mathsf T}$. The Pauli weight of $(a,b)$ is the number of positions $i$ with $(a_i,b_i)\ne(0,0)$.
