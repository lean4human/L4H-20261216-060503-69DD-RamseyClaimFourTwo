# Hall's inequality for the oriented subdivision embedding

## Original statement

In the bipartite graph from the chosen pairs of suitable candidates in Section 4, every subset of left vertices has a neighborhood of at least its cardinality. A left vertex specifies either a branch vertex or an arc and one candidate at each endpoint.

## Source or original work

Ai, Shi and Yuster state the result and give its context in the cited edition.

## Definitions and assumptions

Vertex sets are finite, and weights and capacities are real-valued. The ordered tournament, capacity, and candidate conditions are those stated at the cited locator.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Subdivided acyclic digraphs have linear oriented Ramsey numbers

https://arxiv.org/pdf/2612.22807v1

File SHA-256: 484dcde89600e6d0ef464a5fce612385cf99e00fb916ecfb420e864c913d3c17

Section 4, Claim 2

It remains to choose one vertex in each $C_{i}$ and the subdivision vertices for all arcs of $D$. Consider a bipartite graph $G$ with partite sets $\mathcal{W}$ and $V$ defined as follows. The set $\mathcal{W}$ consists of a vertex $\beta_{i}$ for every $i\in[n]$ and a vertex $\gamma(e,x,y)$ for every arc $e$ of $D$ and all $x\in C_{e^{-}}$ and $y\in C_{e^{+}}$. The vertex $\beta_{i}$ is adjacent to the two vertices of $C_{i}$, and the vertex $\gamma(e,x,y)$ is adjacent to all the vertices of $\Lambda(x,y)$. For a set $Q\subseteq\mathcal{W}$, let $N_{G}(Q)$ be the set of vertices of $V$ which are adjacent to at least one vertex of $Q$. For every set $Q\subseteq\mathcal{W}$, we have $|N_{G}(Q)|\geq|Q|$.
