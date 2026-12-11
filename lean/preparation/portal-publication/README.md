# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sahbi’s Hall-type matching question for hypercubes

## Original statement

    Under the assumptions below, does the bipartite graph with parts $T$ and $B$ and with all the edges of $Q_n$ between them always have a matching saturating $T$? Equivalently, must there exist an injective map $f\colon T\to B$ such that $t$ and $f(t)$ are adjacent in $Q_n$ for every $t\in T$?

## Source or original work

    Rafik Sahbi, Sub-quorum colorings of graphs, arXiv preprint, September 2026. Section Six, subsection Two, final paragraph on page eleven. The definition of a feasible pair precedes Lemma Five dot Four on pages six and seven.

## Definitions and assumptions

    Let $n\ge 2$ be any integer. The hypercube $Q_n$ has vertex set $V=\{0,1\}^n$, and two vertices are adjacent exactly when they differ in one coordinate.
    
    Let $M$ be any matching in $Q_n$, and let $V(M)$ be its set of endpoints. Let $T\subseteq V$ satisfy $T\cap V(M)=\varnothing$. Put $A=T\cup V(M)$ and $B=V\setminus A$. Assume $|N_{Q_n}(t)\cap A|\le 1$ for every $t\in T$, where $N_{Q_n}(t)$ is the set of neighbors of $t$.
