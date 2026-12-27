# Hamilton Cycles in 5-Connected Line Graphs (Kaiser–Vrána 2012, 2020)

A complete, sorry-free Lean 4 (`v4.37.1`) / Mathlib formalization of **T. Kaiser and P. Vrána's theorem** (2012, *European J. Combin.* 33, pp. 924–947, [`arXiv:1009.3754`](https://arxiv.org/abs/1009.3754)), proving that every $5$-connected line graph of minimum degree at least $6$ is Hamiltonian—and in fact Hamilton-connected for all finite simple graphs $G$ with no $\delta(G) \ge 3$ restriction—powered by their **Skeletal Lemma** (2020, [`arXiv:2001.00037`](https://arxiv.org/abs/2001.00037)).

In particular, this repository proves verbatim the `research solved` target `ThomassenLineGraphConjecture.thomassen_line_graph_conjecture.variants.five_connected_minDegree_six` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f1a3c195f344443d9086d175f44f3ae9a57587d2/FormalConjectures/Other/ThomassenLineGraphConjecture.lean):

> For every finite simple graph $G$, if $L(G)$ is $5$-connected and $\delta(L(G)) \ge 6$, then $L(G)$ is Hamiltonian.

## Formalized Main Results (`Challenge.lean` / `Solution.lean`)

1. **`ThomassenLineGraphConjecture.thomassen_line_graph_conjecture.variants.five_connected_minDegree_six`** — Verbatim `formal-conjectures` statement (**Kaiser–Vrána 2012, Theorem 1**): every $5$-connected line graph of minimum degree at least $6$ is Hamiltonian.
2. **`ThomassenLineGraphConjecture.kaiser_vrana_hamilton_connected_line_graph`** — **Kaiser–Vrána (2012), Section 9 / Theorem 25:** every $5$-connected line graph $L(G)$ of minimum degree at least $6$ is Hamilton-connected (without requiring $\delta(G) \ge 3$).
3. **`ThomassenLineGraphConjecture.kaiser_vrana_dominating_eulerian`** — **Kaiser–Vrána (2012), Proposition 22:** every finite loopless essentially $5$-edge-connected multigraph with minimum edge weight at least $6$ contains a connected Eulerian subgraph spanning all vertices of degree at least $4$.
4. **`ThomassenLineGraphConjecture.kaiser_vrana_even_quasitree_join`** — **Kaiser–Vrána (2012), Lemmas 18, 21 & 26:** every anticonnected quasitree of a finite $3$-hypergraph $H$ yields a connected $X$-join spanning $V$ in the expansion multigraph $\mathrm{Gr}(H)$ for every even subset $X \subseteq V$.
5. **`ThomassenLineGraphConjecture.kaiser_vrana_spanning_quasitree`** — **Kaiser–Vrána (2012), Theorem 4:** every finite $4$-edge-connected $3$-hypergraph with no $3$-hyperedge in any $4$-edge-cut admits an anticonnected quasitree.
6. **`ThomassenLineGraphConjecture.kaiser_vrana_skeletal_lemma`** — **Kaiser–Vrána (2020), Corollary 8 (Skeletal Lemma):** every finite $3$-hypergraph admits an acyclic quasigraph $\pi$ and a $\pi$-skeletal partition $P$ of $V$.

## Proof Structure (~14,700 lines across 8 modules)

- `Challenge.lean`: self-contained Mathlib-only specification of `SimpleGraph.IsKConnected` (verbatim from `formal-conjectures`), `SimpleGraph.IsHamiltonConnected`, multigraph / $3$-hypergraph / quasigraph definitions, and all six target theorems.
- `KaiserVrana/Defs.lean` (653 lines): core definitions for finite loopless multigraphs, essential edge-connectivity, edge weights, connected $X$-joins, $3$-hypergraphs, quasigraphs, contractions, expansion multigraphs `Gr(H)`, and quasicycles.
- `KaiserVrana/AntiConn.lean` (890 lines): connectivity and anticonnectivity on vertex subsets, components, solid/skeletal partitions, bridges, antibridges, and redundant hyperedges.
- `KaiserVrana/PlaneSeq.lean` (1,471 lines): the iterative plane partition sequence, exposure codes, decisive edges, lexicographic signatures, and the `Better` ordering for the Skeletal Lemma.
- `KaiserVrana/Skeletal.lean` (2,606 lines): complete proof of **Kaiser–Vrána (2020), Corollary 8** (`exists_acyclic_skeletal`).
- `KaiserVrana/SpanningQuasitree.lean` (1,596 lines): deficit induction and contraction argument proving **Kaiser–Vrána (2012), Theorem 4** (`kaiser_vrana_spanning_quasitree`).
- `KaiserVrana/EvenJoin.lean` (1,609 lines): merge-tree edge switching, parity balancing, and lifting to $\mathrm{Gr}(H)$, proving **Kaiser–Vrána (2012), Lemmas 18, 21 & 26** (`kaiser_vrana_even_quasitree_join`).
- `KaiserVrana/EssentialMultigraph.lean` (5,043 lines): base case via `kaiser_vrana_spanning_quasitree` / `kaiser_vrana_even_quasitree_join`, degree/pendant/split/parallel reductions, hub shortcuts, `kaiser_vrana_essential_X_join`, and **Proposition 22** (`kaiser_vrana_dominating_eulerian`).
- `KaiserVrana/LineGraph.lean` (836 lines): line-graph translation, Hierholzer's theorem for closed and open Eulerian trails, clique-star trail splicing, Hamilton-connectedness (`kaiser_vrana_hamilton_connected_line_graph`), and the verbatim `formal-conjectures` theorem.
- `KaiserVrana.lean` & `Solution.lean`: root library export and sorry-free proofs matching `Challenge.lean`.

## Verification

```bash
lake --wfail build KaiserVrana Solution
python3 scripts/check-lean-sources.py
ruby test/validate_formalization_test.rb
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Packaged for submission to the [Palomar Registry](https://submit.palomar-registry.org/) (`version: "v0.4"`).
