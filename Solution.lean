module

public import KaiserVrana

/-!
# Proved Solution for Hamilton Cycles in 5-Connected Line Graphs (Kaiser–Vrána 2012, 2020)

Connects all six theorems declared in `Challenge.lean` to the complete, sorry-free proofs in
`KaiserVrana`.
-/

@[expose] public section

open SimpleGraph KaiserVrana

namespace ThomassenLineGraphConjecture

open scoped Classical in
/-- Every $5$-connected line graph of minimum degree at least $6$ is Hamiltonian [KV12]. -/
theorem thomassen_line_graph_conjecture.variants.five_connected_minDegree_six :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsKConnected G.lineGraph 5 → 6 ≤ G.lineGraph.minDegree → G.lineGraph.IsHamiltonian :=
  fun G _ h5 hδ6 =>
    KaiserVrana.thomassen_line_graph_conjecture_five_connected_minDegree_six G h5 hδ6

open scoped Classical in
/-- **Kaiser–Vrána (2012), Section 9 / Theorem 25.**
Every `5`-connected line graph `G.lineGraph` of a finite simple graph `G` with minimum degree at
least `6` is Hamilton-connected (with no `δ(G) ≥ 3` restriction). -/
theorem kaiser_vrana_hamilton_connected_line_graph
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h5 : G.lineGraph.IsKConnected 5) (hδ6 : 6 ≤ G.lineGraph.minDegree) :
    G.lineGraph.IsHamiltonConnected :=
  KaiserVrana.kaiser_vrana_hamilton_connected_line_graph G h5 hδ6

open scoped Classical in
/-- **Kaiser–Vrána (2012), Proposition 22.**
Every finite loopless essentially `5`-edge-connected multigraph `M` with minimum edge weight at
least `6` contains a connected Eulerian subgraph spanning `{v | 4 ≤ M.degree v}`. -/
theorem kaiser_vrana_dominating_eulerian {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
    (M : Multigraph V E) (hL : M.IsLoopless)
    (hEss5 : M.IsEssentiallyEdgeConnected 5) (hW6 : M.MinEdgeWeightGe 6) :
    ∃ (S : Finset V) (F : Finset E),
      M.IsConnectedEulerianSpanning (Finset.univ.filter fun v : V => 4 ≤ M.degree v) S F :=
  KaiserVrana.kaiser_vrana_dominating_eulerian M hL hEss5 hW6

/-- **Kaiser–Vrána (2012), Lemmas 18, 21 & 26.**
Every anticonnected quasitree of a finite `3`-hypergraph `H` gives a connected `X`-join spanning
all vertices of `H` in the expansion multigraph `H.expand` for every even `X ⊆ V`. -/
theorem kaiser_vrana_even_quasitree_join {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
    {H : Hypergraph3 V E}
    (π : Quasigraph H) (hTree : π.IsQuasitree) (hAnti : AnticonnectedOn H π Finset.univ)
    (X : Finset V) (hEvenX : Even X.card) :
    ∃ (S : Finset H.ExpandVert) (F : Finset H.ExpandEdge),
      H.expand.IsConnectedXJoin
        (X.map ⟨Sum.inl, Sum.inl_injective⟩)
        (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
        S F :=
  KaiserVrana.kaiser_vrana_even_quasitree_join π hTree hAnti X hEvenX

/-- **Kaiser–Vrána (2012), Theorem 4.**
Every finite `4`-edge-connected `3`-hypergraph with no `3`-hyperedge in any `4`-edge-cut admits
an anticonnected quasitree. -/
theorem kaiser_vrana_spanning_quasitree {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
    (H : Hypergraph3 V E)
    (hConn4 : H.IsKEdgeConnected 4) (hNo3 : H.NoThreeEdgeInCutOfSize 4) :
    ∃ π : Quasigraph H, π.IsQuasitree ∧ AnticonnectedOn H π Finset.univ :=
  KaiserVrana.kaiser_vrana_spanning_quasitree H hConn4 hNo3

/-- **Kaiser–Vrána (2020), Corollary 8 (Skeletal Lemma).**
Every finite `3`-hypergraph admits an acyclic quasigraph `π` and a `π`-skeletal partition `P`. -/
theorem kaiser_vrana_skeletal_lemma {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    (H : Hypergraph3 V E) :
    ∃ (π : Quasigraph H) (P : VPart V), π.IsAcyclic ∧ IsSkeletal H π P :=
  KaiserVrana.exists_acyclic_skeletal H

end ThomassenLineGraphConjecture
