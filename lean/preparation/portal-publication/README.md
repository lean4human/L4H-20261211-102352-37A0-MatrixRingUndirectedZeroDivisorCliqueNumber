# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Largest cliques in undirected compressed zero-divisor graphs of matrix rings

## Original statement

    Determine the size of the largest clique in the undirected compressed zero-divisor graph $\overline{\Theta}(M_n(\mathbb F_q))$ for every $n$ and $q$ in the stated range.
    
    The Lean target asks for the verification of the following explicit counting formula. Set $N=|R|=q^{n^2}$ and $b=2^N+1$. Define the set of ordered pairs
    $$E=\{(X,Y)\in R^2 \mid X\ne Y\ \text{and}\ \bigl(X\sim Y\ \text{or}\ (XY\ne 0\ \text{and}\ YX\ne 0)\bigr)\}.$$
    For $S\subseteq E$, let $V(S)$ be the set of matrices appearing as either endpoint of a pair in $S$. Form the integer
    $$T=\sum_{S\subseteq E}(-1)^{|S|}b^{|V(S)|}(b+1)^{N-|V(S)|}.$$
    Prove that $T>0$ and that the largest clique has exactly $\lfloor\log_b T\rfloor$ vertices. This entails exhibiting a clique of that size and proving that every clique has at most that many vertices.

## Source or original work

    Alen Đurić, Sara Jevđenić, and Nik Stopar. Compressed Zero-Divisor Graphs of Noncommutative Rings. First arXiv version, October 2018. Section Three, printed page fourteen, Question Three dot Eight. See also Definition Two dot Five on printed page six.

## Definitions and assumptions

    Let $n\ge 1$ be an integer and $q>1$ any prime power. Let $R=M_n(\mathbb F_q)$, where $\mathbb F_q$ is the field with $q$ elements. Matrix multiplication is the usual one. For $X,Y\in R$, write $X\sim Y$ if there exist two units $U,V\in R^\times$ such that $X=YU=VY$.
    
    The vertices of $\overline{\Theta}(R)$ are the $\sim$-classes of all matrices in $R$, including the classes of zero and the identity. There is an undirected edge between $[X]$ and $[Y]$ exactly when $XY=0$ or $YX=0$. The graph can have loops. A clique is a set of vertices in which every two distinct vertices are adjacent.
