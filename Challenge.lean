module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Challenge: Hamilton Cycles in 5-Connected Line Graphs (Kaiser–Vrána 2012, 2020)

This module states six theorems on Hamilton cycles and Hamilton-connectedness in `5`-connected
line graphs, dominating Eulerian subgraphs in essentially `5`-edge-connected multigraphs,
`X`-joins in `3`-hypergraphs, spanning quasitrees, and the Kaiser–Vrána Skeletal Lemma (2020),
including the verbatim target statement
`ThomassenLineGraphConjecture.thomassen_line_graph_conjecture.variants.five_connected_minDegree_six`
from `google-deepmind/formal-conjectures` (`FormalConjectures/Other/ThomassenLineGraphConjecture.lean`):

1. `ThomassenLineGraphConjecture.thomassen_line_graph_conjecture.variants.five_connected_minDegree_six`
   — Kaiser–Vrána (2012), Theorem 1: every `5`-connected line graph of minimum degree at least `6`
   is Hamiltonian.
2. `ThomassenLineGraphConjecture.kaiser_vrana_hamilton_connected_line_graph`
   — Kaiser–Vrána (2012), Section 9 / Theorem 25: every `5`-connected line graph of minimum degree
   at least `6` is Hamilton-connected (for all finite simple graphs `G`, without assuming `δ(G) ≥ 3`).
3. `ThomassenLineGraphConjecture.kaiser_vrana_dominating_eulerian`
   — Kaiser–Vrána (2012), Proposition 22: every finite loopless essentially `5`-edge-connected
   multigraph with minimum edge weight at least `6` contains a connected Eulerian subgraph spanning
   all vertices of degree at least `4`.
4. `ThomassenLineGraphConjecture.kaiser_vrana_even_quasitree_join`
   — Kaiser–Vrána (2012), Lemmas 18, 21 & 26: every anticonnected quasitree of a finite
   `3`-hypergraph yields a connected `X`-join spanning `V` in its expansion multigraph `Gr(H)`
   for every even subset `X ⊆ V`.
5. `ThomassenLineGraphConjecture.kaiser_vrana_spanning_quasitree`
   — Kaiser–Vrána (2012), Theorem 4: every finite `4`-edge-connected `3`-hypergraph with no
   `3`-hyperedge in any `4`-edge-cut admits a quasitree `π` that is anticonnected on `V`.
6. `ThomassenLineGraphConjecture.kaiser_vrana_skeletal_lemma`
   — Kaiser–Vrána (2020), Corollary 8 (Skeletal Lemma): every finite `3`-hypergraph admits an
   acyclic quasigraph `π` and a `π`-skeletal partition `P` of `V`.
-/

@[expose] public section

namespace SimpleGraph

/-- `G` is `k`-connected: it has more than `k` vertices, and it stays connected after the
removal of any set of fewer than `k` vertices. (Verbatim from `FormalConjecturesForMathlib`.) -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

/-- `G` is **Hamilton-connected** if for every pair of distinct vertices `u ≠ v`, there is a
Hamiltonian path in `G` from `u` to `v`. -/
def IsHamiltonConnected {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian

end SimpleGraph

namespace KaiserVrana

/-! ### Finite Multigraphs -/

/-- A finite multigraph with vertex type `V` and edge type `E`, specified by its incidence map
sending each edge to its unordered pair of endpoints in `Sym2 V`. -/
structure Multigraph (V E : Type*) where
  ends : E → Sym2 V

namespace Multigraph

section Basic

variable {V E : Type*} (M : Multigraph V E)

/-- A multigraph is loopless if no edge has both endpoints equal. -/
def IsLoopless : Prop :=
  ∀ e : E, ¬ (M.ends e).IsDiag

/-- The underlying simple graph of a loopless multigraph. -/
def toSimpleGraph (hL : M.IsLoopless) : SimpleGraph V where
  Adj u v := ∃ e : E, M.ends e = s(u, v)
  symm := ⟨fun _ _ ⟨e, he⟩ => ⟨e, by rw [he, Sym2.eq_swap]⟩⟩
  loopless := ⟨fun v ⟨e, he⟩ => hL e (he ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩

/-- A loopless multigraph is connected if its underlying simple graph is connected. -/
def IsConnected (hL : M.IsLoopless) : Prop :=
  (M.toSimpleGraph hL).Connected

/-- A loopless multigraph is acyclic (a forest) if it has no parallel edges and its underlying
simple graph is acyclic. -/
def IsAcyclic (hL : M.IsLoopless) : Prop :=
  Function.Injective M.ends ∧ (M.toSimpleGraph hL).IsAcyclic

/-- A loopless multigraph is a tree if it is connected and acyclic. -/
def IsTree (hL : M.IsLoopless) : Prop :=
  M.IsConnected hL ∧ M.IsAcyclic hL

/-- Degree of a vertex `v` in the sub-multigraph on edge set `F`. -/
noncomputable def subDegree (F : Finset E) (v : V) : ℕ :=
  by classical exact (F.filter fun e => v ∈ M.ends e).card

/-- Degree of a vertex `v` in a finite multigraph `M`. -/
noncomputable def degree [Fintype E] (v : V) : ℕ :=
  M.subDegree Finset.univ v

/-- Edges crossing the cut `[A, Aᶜ]`. -/
noncomputable def cutEdges [Fintype E] (A : Finset V) : Finset E :=
  by classical exact Finset.univ.filter fun e => ∃ u v, M.ends e = s(u, v) ∧ u ∈ A ∧ v ∉ A

/-- Edges with both endpoints inside `A`. -/
noncomputable def inducedEdges [Fintype E] (A : Finset V) : Finset E :=
  by classical exact Finset.univ.filter fun e => ∀ u ∈ M.ends e, u ∈ A

/-- Edges with both endpoints outside `A`. -/
noncomputable def outsideEdges [Fintype E] (A : Finset V) : Finset E :=
  by classical exact Finset.univ.filter fun e => ∀ u ∈ M.ends e, u ∉ A

/-- The weight of an edge `e` in `M`: the number of other edges `f ≠ e` sharing an endpoint
with `e`. This equals the degree of `e` in the line graph of `M`. -/
noncomputable def edgeWeight [Fintype E] (e : E) : ℕ :=
  by classical exact
    (Finset.univ.filter fun f : E => f ≠ e ∧ ∃ v, v ∈ M.ends e ∧ v ∈ M.ends f).card

/-- `M` has minimum edge weight at least `w`. -/
def MinEdgeWeightGe [Fintype E] (w : ℕ) : Prop :=
  ∀ e : E, w ≤ M.edgeWeight e

/-- `M` is **essentially `k`-edge-connected** if it has more than `k` edges and every cut
separating two nonempty sets of edges has size at least `k`. -/
def IsEssentiallyEdgeConnected [Fintype E] (k : ℕ) : Prop :=
  k < Fintype.card E ∧
  ∀ A : Finset V,
    (M.inducedEdges A).Nonempty →
    (M.outsideEdges A).Nonempty →
    k ≤ (M.cutEdges A).card

/-- A sub-multigraph `(S, F)` of `M` is a **connected `X`-join** spanning `W` if:
`W ⊆ S`, `S` is nonempty, every edge of `F` lies inside `S`, `(S, F)` is connected, and
for every `v : V`, `Odd (M.subDegree F v) ↔ v ∈ X`. -/
def IsConnectedXJoin (X W S : Finset V) (F : Finset E) : Prop :=
  W ⊆ S ∧
  S.Nonempty ∧
  (∀ e ∈ F, ∀ v ∈ M.ends e, v ∈ S) ∧
  (∀ u ∈ S, ∀ v ∈ S,
    Relation.ReflTransGen (fun a b : V => a ∈ S ∧ b ∈ S ∧ ∃ e ∈ F, M.ends e = s(a, b)) u v) ∧
  (∀ v : V, Odd (M.subDegree F v) ↔ v ∈ X)

/-- A connected Eulerian subgraph of `M` spanning `W` is a connected `∅`-join spanning `W`. -/
def IsConnectedEulerianSpanning (W S : Finset V) (F : Finset E) : Prop :=
  M.IsConnectedXJoin ∅ W S F

end Basic

end Multigraph

/-! ### Helper Definitions for `3`-Hypergraphs and Quasigraphs -/

/-- The unique pair of vertices of a `2`-element `Finset`. -/
noncomputable def finsetPairSym2 {α : Type*} (s : Finset α) (hs : s.card = 2) : Sym2 α := by
  classical
  have hex : ∃ a b : α, a ≠ b ∧ s = {a, b} := Finset.card_eq_two.mp hs
  exact s(hex.choose, hex.choose_spec.choose)

theorem mem_finsetPairSym2 {α : Type*} {s : Finset α} (hs : s.card = 2) (x : α) :
    x ∈ finsetPairSym2 s hs ↔ x ∈ s := by
  classical
  unfold finsetPairSym2
  set hex := Finset.card_eq_two.mp hs
  have hspec : s = {hex.choose, hex.choose_spec.choose} := hex.choose_spec.choose_spec.2
  rw [Sym2.mem_iff]
  conv_rhs => rw [hspec]
  simp only [Finset.mem_insert, Finset.mem_singleton]

theorem finsetPairSym2_not_isDiag {α : Type*} {s : Finset α} (hs : s.card = 2) :
    ¬ (finsetPairSym2 s hs).IsDiag := by
  classical
  unfold finsetPairSym2
  set hex := Finset.card_eq_two.mp hs
  rw [Sym2.mk_isDiag_iff]
  exact hex.choose_spec.choose_spec.1

/-- Abbreviation for a partition of the whole vertex type `V`. -/
abbrev VPart (V : Type*) [Fintype V] [DecidableEq V] := Finpartition (Finset.univ : Finset V)

/-- Given a partition `P` of a `Finset X` and a subset `S : Finset V`, the finset of parts
`A ∈ P.parts` intersecting `S` (viewed as elements of the subtype `{A // A ∈ P.parts}`). -/
noncomputable def imageParts {V : Type*} [DecidableEq V] {X : Finset V} (P : Finpartition X)
    (S : Finset V) : Finset {A : Finset V // A ∈ P.parts} :=
  by classical exact P.parts.attach.filter fun A => (S ∩ A.1).Nonempty

/-- A vertex subset `S` **crosses** a partition `P` if `S` intersects at least two distinct
classes of `P`. -/
def Crosses {V : Type*} [DecidableEq V] {X : Finset V} (P : Finpartition X) (S : Finset V) : Prop :=
  ∃ A ∈ P.parts, ∃ B ∈ P.parts, A ≠ B ∧ (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty

theorem card_imageParts_le {V : Type*} [DecidableEq V] {X : Finset V} (P : Finpartition X)
    (S : Finset V) : (imageParts P S).card ≤ S.card := by
  classical
  by_cases hne : (imageParts P S).Nonempty
  · have hchoose : ∀ A : {A : Finset V // A ∈ P.parts}, A ∈ imageParts P S → ∃ x, x ∈ S ∩ A.1 :=
      fun A hA => (Finset.mem_filter.mp hA).2
    obtain ⟨A₀, hA₀⟩ := hne
    let v₀ : V := (hchoose A₀ hA₀).choose
    refine Finset.card_le_card_of_injOn
      (fun A => if h : A ∈ imageParts P S then (hchoose A h).choose else v₀) ?_ ?_
    · intro A hA
      have hA' : A ∈ imageParts P S := hA
      dsimp only
      rw [Finset.mem_coe, dite_eq_left_of_eq_true (eq_true hA')]
      exact (Finset.mem_inter.mp (hchoose A hA').choose_spec).1
    · intro A hA B hB heq
      have hA' : A ∈ imageParts P S := hA
      have hB' : B ∈ imageParts P S := hB
      dsimp only at heq
      rw [dite_eq_left_of_eq_true (eq_true hA'), dite_eq_left_of_eq_true (eq_true hB')] at heq
      have hxA : (hchoose A hA').choose ∈ A.1 := (Finset.mem_inter.mp (hchoose A hA').choose_spec).2
      have hxB : (hchoose A hA').choose ∈ B.1 :=
        heq ▸ (Finset.mem_inter.mp (hchoose B hB').choose_spec).2
      exact Subtype.ext (P.eq_of_mem_parts A.2 B.2 hxA hxB)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

theorem crosses_iff_two_le_card_imageParts {V : Type*} [DecidableEq V] {X : Finset V}
    (P : Finpartition X) (S : Finset V) : Crosses P S ↔ 2 ≤ (imageParts P S).card := by
  classical
  rw [show (2 : ℕ) ≤ (imageParts P S).card ↔ 1 < (imageParts P S).card from Nat.succ_le_iff,
    Finset.one_lt_card]
  constructor
  · rintro ⟨A, hA, B, hB, hAB, hSA, hSB⟩
    exact ⟨⟨A, hA⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hSA⟩,
      ⟨B, hB⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hSB⟩,
      fun h => hAB (congrArg Subtype.val h)⟩
  · rintro ⟨⟨A, hA⟩, hAmem, ⟨B, hB⟩, hBmem, hne⟩
    exact ⟨A, hA, B, hB, fun h => hne (Subtype.ext h),
      (Finset.mem_filter.mp hAmem).2, (Finset.mem_filter.mp hBmem).2⟩

/-! ### 3-Hypergraphs -/

/-- A `3`-hypergraph with vertex type `V` and hyperedge index type `E`, where each hyperedge
has cardinality `2` or `3`. Parallel hyperedges are allowed because hyperedges are indexed by `E`. -/
structure Hypergraph3 (V E : Type*) where
  verts : E → Finset V
  card_verts : ∀ e : E, (verts e).card = 2 ∨ (verts e).card = 3

namespace Hypergraph3

variable {V E : Type*}

theorem card_verts_le_three (H : Hypergraph3 V E) (e : E) : (H.verts e).card ≤ 3 :=
  (H.card_verts e).elim (fun h => h.symm ▸ Nat.le_succ 2) (fun h => h.symm ▸ Nat.le_refl 3)

/-- The hyperedges of `H` crossing the bipartition `(A, Aᶜ)`. -/
noncomputable def cutEdges [Fintype E] (H : Hypergraph3 V E) (A : Finset V) : Finset E :=
  by classical exact Finset.univ.filter fun e : E =>
    (∃ u ∈ H.verts e, u ∈ A) ∧ (∃ v ∈ H.verts e, v ∉ A)

/-- `H` is `k`-edge-connected if every nonempty proper vertex subset `A ⊂ V` is crossed by at
least `k` hyperedges. -/
def IsKEdgeConnected [Fintype V] [Fintype E] (H : Hypergraph3 V E) (k : ℕ) : Prop :=
  ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → k ≤ (H.cutEdges A).card

/-- No `3`-hyperedge of `H` is contained in any edge-cut of size `k`. -/
def NoThreeEdgeInCutOfSize [Fintype V] [Fintype E] (H : Hypergraph3 V E) (k : ℕ) : Prop :=
  ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → (H.cutEdges A).card = k →
    ∀ e ∈ H.cutEdges A, (H.verts e).card ≠ 3

/-- The contracted `3`-hypergraph `H / P` with respect to a partition `P` of `V`. Its
hyperedges are the `P`-crossing hyperedges `e` mapped to `imageParts P (H.verts e)`. -/
noncomputable def contract [Fintype V] [DecidableEq V] (H : Hypergraph3 V E) (P : VPart V) :
    Hypergraph3 {A : Finset V // A ∈ P.parts} {e : E // Crosses P (H.verts e)} where
  verts e := imageParts P (H.verts e.1)
  card_verts e :=
    let hge : 2 ≤ (imageParts P (H.verts e.1)).card :=
      (crosses_iff_two_le_card_imageParts P (H.verts e.1)).mp e.2
    let hle : (imageParts P (H.verts e.1)).card ≤ 3 :=
      (card_imageParts_le P (H.verts e.1)).trans (H.card_verts_le_three e.1)
    (Nat.eq_or_lt_of_le hle).elim Or.inr
      (fun h => Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ h) hge))

/-- Vertex type of the expansion multigraph `Gr(H)`. -/
abbrev ExpandVert (H : Hypergraph3 V E) := V ⊕ {e : E // (H.verts e).card = 3}

/-- Edge type of the expansion multigraph `Gr(H)`. -/
abbrev ExpandEdge (H : Hypergraph3 V E) :=
  {e : E // (H.verts e).card = 2} ⊕
    Σ e : {e : E // (H.verts e).card = 3}, {v : V // v ∈ H.verts e.1}

/-- The expansion multigraph `Gr(H)` of a `3`-hypergraph `H`. -/
noncomputable def expand (H : Hypergraph3 V E) :
    Multigraph (ExpandVert H) (ExpandEdge H) where
  ends
    | Sum.inl e => (finsetPairSym2 (H.verts e.1) e.2).map Sum.inl
    | Sum.inr ⟨e, v⟩ => s(Sum.inl v.1, Sum.inr e)

end Hypergraph3

/-! ### Quasigraphs -/

/-- A **quasigraph** `π` in a `3`-hypergraph `H`: assigns to each hyperedge `e` a subset
`π.rep e ⊆ H.verts e` which is either empty or has cardinality `2`. -/
@[ext]
structure Quasigraph {V E : Type*} (H : Hypergraph3 V E) where
  rep : E → Finset V
  rep_sub : ∀ e : E, rep e ⊆ H.verts e
  rep_card : ∀ e : E, rep e = ∅ ∨ (rep e).card = 2

namespace Quasigraph

variable {V E : Type*} {H : Hypergraph3 V E}

/-- Whether hyperedge `e` is used by `π`. -/
def used (π : Quasigraph H) (e : E) : Prop :=
  (π.rep e).Nonempty

theorem used_iff_card_eq_two (π : Quasigraph H) (e : E) :
    π.used e ↔ (π.rep e).card = 2 :=
  ⟨fun h => (π.rep_card e).elim (fun h0 => absurd h0 h.ne_empty) id,
   fun h2 => Finset.card_pos.mp (h2.symm ▸ Nat.succ_pos 1)⟩

theorem card_rep_le_two (π : Quasigraph H) (e : E) : (π.rep e).card ≤ 2 :=
  (π.rep_card e).elim (fun h0 => h0.symm ▸ Finset.card_empty.symm ▸ Nat.zero_le 2)
    (fun h2 => h2.symm ▸ Nat.le_refl 2)

/-- The complement sub-hypergraph `π̄` consisting of all hyperedges not used by `π`. -/
def complement (π : Quasigraph H) : Hypergraph3 V {e : E // ¬ π.used e} where
  verts e := H.verts e.1
  card_verts e := H.card_verts e.1

/-- The contracted quasigraph `π / P` in `H / P`. -/
noncomputable def contract [Fintype V] [DecidableEq V] (π : Quasigraph H) (P : VPart V) :
    Quasigraph (H.contract P) where
  rep e := by
    classical
    exact if Crosses P (π.rep e.1) then imageParts P (π.rep e.1) else ∅
  rep_sub e := by
    classical
    split_ifs with hc
    · intro A hA
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hA).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        ⟨x, Finset.mem_inter.mpr ⟨π.rep_sub e.1 (Finset.mem_inter.mp hx).1,
          (Finset.mem_inter.mp hx).2⟩⟩⟩
    · exact Finset.empty_subset _
  rep_card e := by
    classical
    split_ifs with hc
    · exact Or.inr (Nat.le_antisymm
        ((card_imageParts_le P (π.rep e.1)).trans (π.card_rep_le_two e.1))
        ((crosses_iff_two_le_card_imageParts P (π.rep e.1)).mp hc))
    · exact Or.inl rfl

/-- The underlying loopless multigraph `π*` on vertex set `V` and edge set `{e // π.used e}`. -/
noncomputable def toMultigraph (π : Quasigraph H) :
    Multigraph V {e : E // π.used e} where
  ends e := finsetPairSym2 (π.rep e.1) ((π.used_iff_card_eq_two e.1).mp e.2)

theorem toMultigraph_isLoopless (π : Quasigraph H) : π.toMultigraph.IsLoopless :=
  fun e => finsetPairSym2_not_isDiag ((π.used_iff_card_eq_two e.1).mp e.2)

/-- The underlying simple graph of `π*` (forgetting parallel edges). -/
def simpleGraph (π : Quasigraph H) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : E, u ∈ π.rep e ∧ v ∈ π.rep e
  symm := ⟨fun _ _ ⟨hne, e, hu, hv⟩ => ⟨hne.symm, e, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- `π` is **acyclic** (a quasiforest) if `π*` is a forest (no parallel edges and underlying
simple graph is acyclic). -/
def IsAcyclic (π : Quasigraph H) : Prop :=
  π.toMultigraph.IsAcyclic π.toMultigraph_isLoopless

/-- `π` is a **quasitree** if `π*` is a tree. -/
def IsQuasitree (π : Quasigraph H) : Prop :=
  π.toMultigraph.IsTree π.toMultigraph_isLoopless

/-- `π` is a **quasicycle** if `π*` consists of a single cycle. -/
def IsQuasicycle (π : Quasigraph H) : Prop :=
  (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ π.used e₁ ∧ π.rep e₁ = π.rep e₂ ∧
    ∀ e : E, π.used e → e = e₁ ∨ e = e₂) ∨
  (Function.Injective π.toMultigraph.ends ∧
    ∃ (v : V) (p : π.simpleGraph.Walk v v), p.IsCycle ∧
      ∀ s : Sym2 V, s ∈ p.edges ↔ ∃ e : {e : E // π.used e}, π.toMultigraph.ends e = s)

end Quasigraph

/-- A `3`-hypergraph `H` is **acyclic** if it contains no quasicycle. -/
def Hypergraph3.IsHyperAcyclic {V E : Type*} (H : Hypergraph3 V E) : Prop :=
  ¬ ∃ γ : Quasigraph H, γ.IsQuasicycle

/-- Step relation of `π*` restricted to `X`. -/
def StepOn {V E : Type*} {H : Hypergraph3 V E} (π : Quasigraph H) (X : Finset V) (a b : V) : Prop :=
  a ∈ X ∧ b ∈ X ∧ π.simpleGraph.Adj a b

/-- `π` is **connected on `X`** if `X` is nonempty and every two vertices of `X` are joined by
a walk in `π*` staying inside `X`. -/
def ConnectedOn {V E : Type*} {H : Hypergraph3 V E} (π : Quasigraph H) (X : Finset V) : Prop :=
  X.Nonempty ∧ ∀ u ∈ X, ∀ v ∈ X, Relation.ReflTransGen (StepOn π X) u v

/-- `π` is **anticonnected on `X` in `H`** if for every nontrivial partition `R` of `X`,
there is an `R`-crossing hyperedge `e` of `H` whose representation `π.rep e` is contained
in one of the classes of `R` (this automatically includes `π.rep e = ∅`). -/
def AnticonnectedOn {V E : Type*} [DecidableEq V] (H : Hypergraph3 V E) (π : Quasigraph H)
    (X : Finset V) : Prop :=
  ∀ R : Finpartition X, R ≠ ⊤ →
    ∃ e : E, Crosses R (H.verts e) ∧ ∃ A ∈ R.parts, π.rep e ⊆ A

/-- A partition `P` of `V` is **`π`-solid** if `π` is both connected and anticonnected on
every class `X ∈ P.parts`. -/
def IsSolid {V E : Type*} [Fintype V] [DecidableEq V] (H : Hypergraph3 V E) (π : Quasigraph H)
    (P : VPart V) : Prop :=
  ∀ X ∈ P.parts, ConnectedOn π X ∧ AnticonnectedOn H π X

/-- A partition `P` of `V` is **`π`-skeletal** if `P` is `π`-solid and the complement of `π / P`
in `H / P` is acyclic. -/
def IsSkeletal {V E : Type*} [Fintype V] [DecidableEq V] (H : Hypergraph3 V E) (π : Quasigraph H)
    (P : VPart V) : Prop :=
  IsSolid H π P ∧ (π.contract P).complement.IsHyperAcyclic

end KaiserVrana

open SimpleGraph KaiserVrana

namespace ThomassenLineGraphConjecture

open scoped Classical in
/-- Every $5$-connected line graph of minimum degree at least $6$ is Hamiltonian [KV12]. -/
theorem thomassen_line_graph_conjecture.variants.five_connected_minDegree_six :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsKConnected G.lineGraph 5 → 6 ≤ G.lineGraph.minDegree → G.lineGraph.IsHamiltonian := by
  sorry

open scoped Classical in
/-- **Kaiser–Vrána (2012), Section 9 / Theorem 25.**
Every `5`-connected line graph `G.lineGraph` of a finite simple graph `G` with minimum degree at
least `6` is Hamilton-connected (with no `δ(G) ≥ 3` restriction). -/
theorem kaiser_vrana_hamilton_connected_line_graph
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h5 : G.lineGraph.IsKConnected 5) (hδ6 : 6 ≤ G.lineGraph.minDegree) :
    G.lineGraph.IsHamiltonConnected := by
  sorry

open scoped Classical in
/-- **Kaiser–Vrána (2012), Proposition 22.**
Every finite loopless essentially `5`-edge-connected multigraph `M` with minimum edge weight at
least `6` contains a connected Eulerian subgraph spanning `{v | 4 ≤ M.degree v}`. -/
theorem kaiser_vrana_dominating_eulerian {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
    (M : Multigraph V E) (hL : M.IsLoopless)
    (hEss5 : M.IsEssentiallyEdgeConnected 5) (hW6 : M.MinEdgeWeightGe 6) :
    ∃ (S : Finset V) (F : Finset E),
      M.IsConnectedEulerianSpanning (Finset.univ.filter fun v : V => 4 ≤ M.degree v) S F := by
  sorry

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
        S F := by
  sorry

/-- **Kaiser–Vrána (2012), Theorem 4.**
Every finite `4`-edge-connected `3`-hypergraph with no `3`-hyperedge in any `4`-edge-cut admits
an anticonnected quasitree. -/
theorem kaiser_vrana_spanning_quasitree {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
    (H : Hypergraph3 V E)
    (hConn4 : H.IsKEdgeConnected 4) (hNo3 : H.NoThreeEdgeInCutOfSize 4) :
    ∃ π : Quasigraph H, π.IsQuasitree ∧ AnticonnectedOn H π Finset.univ := by
  sorry

/-- **Kaiser–Vrána (2020), Corollary 8 (Skeletal Lemma).**
Every finite `3`-hypergraph admits an acyclic quasigraph `π` and a `π`-skeletal partition `P`. -/
theorem kaiser_vrana_skeletal_lemma {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    (H : Hypergraph3 V E) :
    ∃ (π : Quasigraph H) (P : VPart V), π.IsAcyclic ∧ IsSkeletal H π P := by
  sorry

end ThomassenLineGraphConjecture
