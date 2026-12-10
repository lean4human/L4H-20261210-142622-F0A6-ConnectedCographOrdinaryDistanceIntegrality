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

## Source attribution

Authors: Pallabi Manna, Santanu Mandal, Fernando C. Tura

Location: §14, Open Problem 14.1, printed p. 22, the last sentence as applied to the ordinary distance matrix of general cographs. The opening paragraph of §2 imposes connectivity for distance-type matrices.

Manna, Mandal, and Tura posed this characterization and gave the connected-cograph distance identity and local spectral results. TrureTuring’s registered_result treats the C-graph subclass through its creation-block quotient.

Manna、Mandal 和 Tura 提出该刻画问题，并给出连通余图的距离矩阵恒等式及局部谱结果。TrureTuring 的 registered_result 通过创建块商矩阵处理 C-图子类。

Previous manuscript commit: `2b734ba5817b77a50ec89c6083096a0a3f32d902`

## 中文题面

给出有限连通余图的普通距离特征值全为整数的充要刻画。

Lean 目标把这一要求具体化为以下余树判据。每个有限连通余图 $G$ 都可以用二叉余树 $T$ 表示，$T$ 为单叶树或根标为联结。在每片叶上取 $\mathbb Z[x]^2$ 中的 $(P,S)=(x,1)$。设某内部节点的两个子节点对应 $(P_L,S_L)$ 和 $(P_R,S_R)$。该节点为不交并时取 $c=2$，为联结时取 $c=1$，定义
$$
\begin{aligned}
P&=P_LP_R-c^2S_LS_R,\\
S&=S_LP_R+P_LS_R+2cS_LS_R.
\end{aligned}
$$
令 $P_T$ 为根上的第一个多项式，令 $n$ 为叶数，并取 $B=2(n-1)$。证明对 $G$ 的任意这种余树，$G$ 的普通距离谱为整谱当且仅当
$$
P_T(x)\ \Bigm|\ \prod_{k=-B}^{B}(x-k)^n\qquad\text{在 }\mathbb Z[x]\text{ 中}.
$$
