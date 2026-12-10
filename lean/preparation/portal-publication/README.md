# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ordinary distance integrality of connected cographs (Manna–Mandal–Tura, Open Problem 14.1)

## Original statement

    Give a necessary and sufficient characterization of finite connected cographs whose ordinary distance eigenvalues are all integers.
    
    The Lean goal formalizes the following criterion in terms of the cotree. Every finite connected cograph $G$ admits a binary cotree $T$ with a single leaf or a join at the root. At each leaf put $(P,S)=(x,1)$ in $\mathbb Z[x]^2$. At an internal node with child pairs $(P_L,S_L)$ and $(P_R,S_R)$, take $c=2$ for a disjoint union and $c=1$ for a join, and set
    $$
    \begin{aligned}
    P&=P_LP_R-c^2S_LS_R,\\
    S&=S_LP_R+P_LS_R+2cS_LS_R.
    \end{aligned}
    $$
    Let $P_T$ be the first polynomial at the root, let $n$ be the number of leaves, and set $B=2(n-1)$. Prove that for every such cotree of $G$, the ordinary distance spectrum of $G$ is integral if and only if
    $$
    P_T(x)\ \Bigm|\ \prod_{k=-B}^{B}(x-k)^n\qquad\text{in }\mathbb Z[x].
    $$

## Source or original work

    Pallabi Manna, Santanu Mandal, and Fernando C. Tura, The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix, arXiv:2611.06981v1 (2026). §14, Open Problem 14.1, printed p. 22, the last sentence as applied to the ordinary distance matrix of general cographs. The opening paragraph of §2 imposes connectivity for distance-type matrices. See §1.1 for cographs and cotrees, §2 for $D(G)$, Proposition 2.6 for diameter, and §6 for ordinary distance spectra.

## Definitions and assumptions

    A cograph is a finite simple undirected graph with no induced path $P_4$ on four vertices. The connected class includes the one-vertex graph. The ordinary distance matrix is $D(G)=(d_G(u,v))_{u,v\in V(G)}$, where $d_G(u,v)$ is shortest-path length and $d_G(u,u)=0$. Its eigenvalues are real because $D(G)$ is symmetric.
    
    The leaves of a binary cotree represent single vertices. Each internal node combines the graphs of its two children by disjoint union or by join. A join adds every edge between the two parts. An internal node with more than two children in a cotree can be represented by repeated binary operations with the same label. The graph at the root represents $G$ up to isomorphism.
