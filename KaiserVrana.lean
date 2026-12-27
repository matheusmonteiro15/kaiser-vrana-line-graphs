module

public import KaiserVrana.Defs
public import KaiserVrana.AntiConn
public import KaiserVrana.PlaneSeq
public import KaiserVrana.Skeletal
public import KaiserVrana.SpanningQuasitree
public import KaiserVrana.EvenJoin
public import KaiserVrana.EssentialMultigraph
public import KaiserVrana.LineGraph

/-!
# Hamilton Cycles in 5-Connected Line Graphs (Kaiser–Vrána 2012, 2020)

Root library module aggregating the complete, sorry-free Lean 4 / Mathlib formalization of:
* **Kaiser–Vrána (2020), Corollary 8 (Skeletal Lemma):** `KaiserVrana.exists_acyclic_skeletal`
* **Kaiser–Vrána (2012), Theorem 4 (Spanning Quasitree):** `KaiserVrana.kaiser_vrana_spanning_quasitree`
* **Kaiser–Vrána (2012), Lemmas 18, 21 & 26 (Even Quasitree X-Join):** `KaiserVrana.kaiser_vrana_even_quasitree_join`
* **Kaiser–Vrána (2012), Proposition 22 (Dominating Eulerian Subgraph):** `KaiserVrana.kaiser_vrana_dominating_eulerian`
* **Kaiser–Vrána (2012), Section 9 / Theorem 25 (Hamilton-Connected Line Graphs):** `KaiserVrana.kaiser_vrana_hamilton_connected_line_graph`
* **Kaiser–Vrána (2012), Theorem 1 (`formal-conjectures` target):** `KaiserVrana.thomassen_line_graph_conjecture_five_connected_minDegree_six`
-/
