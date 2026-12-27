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
# Core Definitions for Kaiser–Vrána (2012, 2020)

Defines:
1. Verbatim `SimpleGraph.IsKConnected` from `FormalConjecturesForMathlib` and
   `SimpleGraph.IsHamiltonConnected`.
2. Finite loopless multigraphs `Multigraph V E`, edge weights, cuts, essential edge-connectivity,
   acyclic multigraphs, and connected `X`-joins / Eulerian subgraphs.
3. Finite `3`-hypergraphs `Hypergraph3 V E`, quasigraphs `Quasigraph H`, underlying graphs,
   acyclicity, quasicycles, deletion/addition of edge representations, partition contractions
   `H.contract P` and `π.contract P`, and the expansion multigraph `H.expand` (`Gr(H)`).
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

theorem IsLoopless.ne_of_ends {M : Multigraph V E} (hL : M.IsLoopless) {e : E} {u v : V}
    (he : M.ends e = s(u, v)) : u ≠ v := by
  intro huv
  subst huv
  exact hL e (he ▸ Sym2.mk_isDiag_iff.mpr rfl)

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

/-- Restrict a multigraph to an edge subset `F : Finset E`. -/
def restrictEdges (F : Finset E) : Multigraph V F where
  ends e := M.ends e.1

theorem restrictEdges_isLoopless (hL : M.IsLoopless) (F : Finset E) :
    (M.restrictEdges F).IsLoopless := fun e => hL e.1

/-- Degree of a vertex `v` in the sub-multigraph on edge set `F`. -/
noncomputable def subDegree (F : Finset E) (v : V) : ℕ :=
  by classical exact (F.filter fun e => v ∈ M.ends e).card

theorem subDegree_eq_card_filter [DecidableEq V] (F : Finset E) (v : V) :
    M.subDegree F v = (F.filter fun e => v ∈ M.ends e).card := by
  classical
  unfold subDegree
  congr 1
  ext e
  simp

/-- Degree of a vertex `v` in a finite multigraph `M`. -/
noncomputable def degree [Fintype E] (v : V) : ℕ :=
  M.subDegree Finset.univ v

/-- Incident edges of `v` in `M`. -/
noncomputable def incEdges [Fintype E] (v : V) : Finset E :=
  by classical exact Finset.univ.filter fun e => v ∈ M.ends e

theorem card_incEdges [Fintype E] (v : V) : (M.incEdges v).card = M.degree v := by
  classical
  simp [incEdges, degree, subDegree]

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

/-- Handshaking lemma for an edge subset `F` of a loopless multigraph. -/
theorem sum_subDegree [Fintype V] (hL : M.IsLoopless) (F : Finset E) :
    ∑ v : V, M.subDegree F v = 2 * F.card := by
  classical
  conv_lhs => simp only [subDegree, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ F, ∑ v : V, (if v ∈ M.ends e then (1 : ℕ) else 0) = 2 := by
    intro e _
    induction he : M.ends e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := hL.ne_of_ends he
      have hset : (Finset.univ.filter fun x : V => x ∈ s(u, v)) = {u, v} := by
        ext x; simp [Sym2.mem_iff]
      rw [← Finset.sum_filter, hset, Finset.sum_pair huv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_degree [Fintype V] [Fintype E] (hL : M.IsLoopless) :
    ∑ v : V, M.degree v = 2 * Fintype.card E := by
  simpa [degree] using M.sum_subDegree hL Finset.univ

end Basic

end Multigraph

/-- View a simple graph `G` as a loopless multigraph on `(V, G.edgeSet)`. -/
def ofSimpleGraph {V : Type*} (G : SimpleGraph V) : Multigraph V G.edgeSet where
  ends e := e.1

theorem ofSimpleGraph_isLoopless {V : Type*} (G : SimpleGraph V) :
    (ofSimpleGraph G).IsLoopless :=
  fun e => G.not_isDiag_of_mem_edgeSet e.2

/-! ### Helper for 2-element `Finset`s and `Finpartition` crossings -/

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

theorem finsetPairSym2_eq_mk {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 2)
    {a b : α} (h : s = {a, b}) : finsetPairSym2 s hs = s(a, b) := by
  apply Sym2.ext
  intro x
  rw [mem_finsetPairSym2 hs, h, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]

theorem finsetPairSym2_eq_iff {α : Type*} {s₁ s₂ : Finset α} (h₁ : s₁.card = 2)
    (h₂ : s₂.card = 2) : finsetPairSym2 s₁ h₁ = finsetPairSym2 s₂ h₂ ↔ s₁ = s₂ := by
  constructor
  · intro heq
    ext x
    rw [← mem_finsetPairSym2 h₁, ← mem_finsetPairSym2 h₂, heq]
  · intro heq
    subst heq
    rfl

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

theorem not_crosses_iff_exists_part_subset {V : Type*} [Fintype V] [DecidableEq V] (P : VPart V)
    (S : Finset V) : ¬ Crosses P S ↔ S = ∅ ∨ ∃ A ∈ P.parts, S ⊆ A := by
  classical
  constructor
  · intro hnc
    by_cases hS : S.Nonempty
    · right
      obtain ⟨v, hv⟩ := hS
      refine ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v), ?_⟩
      intro w hw
      by_contra hnot
      apply hnc
      refine ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v),
              P.part w, P.part_mem.mpr (Finset.mem_univ w), ?_,
              ⟨v, Finset.mem_inter.mpr ⟨hv, P.mem_part_self.mpr (Finset.mem_univ v)⟩⟩,
              ⟨w, Finset.mem_inter.mpr ⟨hw, P.mem_part_self.mpr (Finset.mem_univ w)⟩⟩⟩
      intro heq
      exact hnot (heq ▸ P.mem_part_self.mpr (Finset.mem_univ w))
    · left
      exact Finset.not_nonempty_iff_eq_empty.mp hS
  · rintro (rfl | ⟨C, hC, hSC⟩) ⟨A, hA, B, hB, hAB, ⟨u, hu⟩, ⟨v, hv⟩⟩
    · simp at hu
    · simp only [Finset.mem_inter] at hu hv
      have hAC : A = C := P.eq_of_mem_parts hA hC hu.2 (hSC hu.1)
      have hBC : B = C := P.eq_of_mem_parts hB hC hv.2 (hSC hv.1)
      exact hAB (hAC.trans hBC.symm)

theorem not_crosses_of_subset_part {V : Type*} [DecidableEq V] {X : Finset V} (P : Finpartition X)
    {S A : Finset V} (hA : A ∈ P.parts) (hSA : S ⊆ A) : ¬ Crosses P S := by
  rintro ⟨B, hB, C, hC, hBC, ⟨u, hu⟩, ⟨v, hv⟩⟩
  simp only [Finset.mem_inter] at hu hv
  have hBA : B = A := P.eq_of_mem_parts hB hA hu.2 (hSA hu.1)
  have hCA : C = A := P.eq_of_mem_parts hC hA hv.2 (hSA hv.1)
  exact hBC (hBA.trans hCA.symm)

theorem crosses_of_le {V : Type*} [DecidableEq V] {X : Finset V} {P Q : Finpartition X}
    (hPQ : P ≤ Q) {S : Finset V} (hQ : Crosses Q S) : Crosses P S := by
  obtain ⟨A, hA, B, hB, hAB, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hQ
  simp only [Finset.mem_inter] at hu hv
  have huX : u ∈ X := Q.le hA hu.2
  have hvX : v ∈ X := Q.le hB hv.2
  obtain ⟨PA, hPA, huPA⟩ := P.exists_mem huX
  obtain ⟨PB, hPB, hvPB⟩ := P.exists_mem hvX
  refine ⟨PA, hPA, PB, hPB, ?_, ⟨u, Finset.mem_inter.mpr ⟨hu.1, huPA⟩⟩,
    ⟨v, Finset.mem_inter.mpr ⟨hv.1, hvPB⟩⟩⟩
  intro hEq
  subst hEq
  obtain ⟨C, hC, hPAC⟩ := hPQ hPA
  have hAC : A = C := Q.eq_of_mem_parts hA hC hu.2 (hPAC huPA)
  have hBC : B = C := Q.eq_of_mem_parts hB hC hv.2 (hPAC hvPB)
  exact hAB (hAC.trans hBC.symm)

/-! ### 3-Hypergraphs -/

/-- A `3`-hypergraph with vertex type `V` and hyperedge index type `E`, where each hyperedge
has cardinality `2` or `3`. Parallel hyperedges are allowed because hyperedges are indexed by `E`. -/
structure Hypergraph3 (V E : Type*) where
  verts : E → Finset V
  card_verts : ∀ e : E, (verts e).card = 2 ∨ (verts e).card = 3

namespace Hypergraph3

variable {V E : Type*}

theorem card_verts_ge_two (H : Hypergraph3 V E) (e : E) : 2 ≤ (H.verts e).card := by
  rcases H.card_verts e with h | h <;> omega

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

/-- Degree of a vertex `v` in `H`: the number of hyperedges containing `v`. -/
noncomputable def degree [Fintype E] (H : Hypergraph3 V E) (v : V) : ℕ :=
  by classical exact (Finset.univ.filter fun e : E => v ∈ H.verts e).card

/-- Sum of all vertex degrees of `H`. -/
theorem sum_degree [Fintype V] [Fintype E] (H : Hypergraph3 V E) :
    ∑ v : V, H.degree v = ∑ e : E, (H.verts e).card := by
  classical
  simp only [degree, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter]
  have hflt : (Finset.univ.filter fun v : V => v ∈ H.verts e) = H.verts e := by
    ext v; simp
  rw [hflt, Finset.sum_const, smul_eq_mul, mul_one]

/-- Deleting a single hyperedge `e₀` from `H`. -/
def deleteEdge (H : Hypergraph3 V E) (e₀ : E) : Hypergraph3 V {e : E // e ≠ e₀} where
  verts e := H.verts e.1
  card_verts e := H.card_verts e.1

/-- Restricting `H` to a subset of hyperedges `F : Finset E`. -/
def restrictEdges (H : Hypergraph3 V E) (F : Finset E) : Hypergraph3 V F where
  verts e := H.verts e.1
  card_verts e := H.card_verts e.1

/-- Contracting a partition `P` of `V` in `H`: vertices are the classes `{A // A ∈ P.parts}`,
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

theorem expand_isLoopless (H : Hypergraph3 V E) : H.expand.IsLoopless := by
  rintro (e | ⟨e, v⟩)
  · simp only [expand]
    intro hd
    have hd' : (finsetPairSym2 (H.verts e.1) e.2).IsDiag := by
      revert hd
      generalize finsetPairSym2 (H.verts e.1) e.2 = p
      refine Sym2.ind (fun a b => ?_) p
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff, Sym2.mk_isDiag_iff]
      exact Sum.inl.inj
    exact finsetPairSym2_not_isDiag e.2 hd'
  · simp [expand]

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

/-- The empty quasigraph (uses no hyperedges). -/
def empty (H : Hypergraph3 V E) : Quasigraph H where
  rep _ := ∅
  rep_sub _ := Finset.empty_subset _
  rep_card _ := Or.inl rfl

/-- Whether hyperedge `e` is used by `π`. -/
def used (π : Quasigraph H) (e : E) : Prop :=
  (π.rep e).Nonempty

theorem used_iff_card_eq_two (π : Quasigraph H) (e : E) :
    π.used e ↔ (π.rep e).card = 2 :=
  ⟨fun h => (π.rep_card e).elim (fun h0 => absurd h0 h.ne_empty) id,
   fun h2 => Finset.card_pos.mp (h2.symm ▸ Nat.succ_pos 1)⟩

theorem not_used_iff_eq_empty (π : Quasigraph H) (e : E) :
    ¬ π.used e ↔ π.rep e = ∅ :=
  Finset.not_nonempty_iff_eq_empty

theorem card_rep_le_two (π : Quasigraph H) (e : E) : (π.rep e).card ≤ 2 :=
  (π.rep_card e).elim (fun h0 => h0.symm ▸ Finset.card_empty.symm ▸ Nat.zero_le 2)
    (fun h2 => h2.symm ▸ Nat.le_refl 2)

/-- Number of hyperedges used by `π`. -/
noncomputable def usedCount [Fintype E] (π : Quasigraph H) : ℕ :=
  by classical exact (Finset.univ.filter fun e : E => (π.rep e).Nonempty).card

/-- Delete `e₀` from `π`: set `(π - e₀)(e₀) = ∅` and keep all other hyperedges unchanged. -/
def deleteEdge [DecidableEq E] (π : Quasigraph H) (e₀ : E) : Quasigraph H where
  rep e := if e = e₀ then ∅ else π.rep e
  rep_sub e := by split_ifs; exact Finset.empty_subset _; exact π.rep_sub e
  rep_card e := by split_ifs; exact Or.inl rfl; exact π.rep_card e

@[simp]
theorem deleteEdge_rep_self [DecidableEq E] (π : Quasigraph H) (e₀ : E) :
    (π.deleteEdge e₀).rep e₀ = ∅ := by
  simp [deleteEdge]

@[simp]
theorem deleteEdge_rep_of_ne [DecidableEq E] (π : Quasigraph H) {e₀ e : E} (hne : e ≠ e₀) :
    (π.deleteEdge e₀).rep e = π.rep e := by
  simp [deleteEdge, hne]

/-- Add `(uv)_{e₀}` to `π`: set `rep e₀ = {u, v}` and keep all other hyperedges unchanged. -/
def addEdge [DecidableEq V] [DecidableEq E] (π : Quasigraph H) (e₀ : E) (u v : V)
    (hu : u ∈ H.verts e₀) (hv : v ∈ H.verts e₀) (huv : u ≠ v) : Quasigraph H where
  rep e := if e = e₀ then {u, v} else π.rep e
  rep_sub e := by
    split_ifs with h
    · subst h
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · exact π.rep_sub e
  rep_card e := by
    split_ifs
    · exact Or.inr (Finset.card_pair huv)
    · exact π.rep_card e

@[simp]
theorem addEdge_rep_self [DecidableEq V] [DecidableEq E] (π : Quasigraph H) (e₀ : E) (u v : V)
    (hu : u ∈ H.verts e₀) (hv : v ∈ H.verts e₀) (huv : u ≠ v) :
    (π.addEdge e₀ u v hu hv huv).rep e₀ = {u, v} := by
  simp [addEdge]

@[simp]
theorem addEdge_rep_of_ne [DecidableEq V] [DecidableEq E] (π : Quasigraph H) {e₀ e : E}
    (u v : V) (hu : u ∈ H.verts e₀) (hv : v ∈ H.verts e₀) (huv : u ≠ v) (hne : e ≠ e₀) :
    (π.addEdge e₀ u v hu hv huv).rep e = π.rep e := by
  simp [addEdge, hne]

/-- Restrict a quasigraph `π` in `H` to `H.deleteEdge e₀`. -/
def restrictDeleteEdge (π : Quasigraph H) (e₀ : E) : Quasigraph (H.deleteEdge e₀) where
  rep e := π.rep e.1
  rep_sub e := π.rep_sub e.1
  rep_card e := π.rep_card e.1

/-- Restrict a quasigraph `π` in `H` to `H.restrictEdges F`. -/
def restrictToEdges (π : Quasigraph H) (F : Finset E) : Quasigraph (H.restrictEdges F) where
  rep e := π.rep e.1
  rep_sub e := π.rep_sub e.1
  rep_card e := π.rep_card e.1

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

theorem toMultigraph_toSimpleGraph (π : Quasigraph H) :
    π.toMultigraph.toSimpleGraph π.toMultigraph_isLoopless = π.simpleGraph := by
  classical
  ext u v
  simp only [Multigraph.toSimpleGraph, toMultigraph, simpleGraph]
  constructor
  · rintro ⟨⟨e, he⟩, hpair⟩
    have h2 := (π.used_iff_card_eq_two e).mp he
    have huv : u ≠ v := by
      intro h; subst h
      exact finsetPairSym2_not_isDiag h2 (hpair ▸ Sym2.mk_isDiag_iff.mpr rfl)
    have hu : u ∈ π.rep e :=
      (mem_finsetPairSym2 h2 u).mp (hpair ▸ Sym2.mem_mk_left u v)
    have hv : v ∈ π.rep e :=
      (mem_finsetPairSym2 h2 v).mp (hpair ▸ Sym2.mem_mk_right u v)
    exact ⟨huv, e, hu, hv⟩
  · rintro ⟨huv, e, hu, hv⟩
    have he : π.used e := ⟨u, hu⟩
    have h2 := (π.used_iff_card_eq_two e).mp he
    refine ⟨⟨e, he⟩, ?_⟩
    apply Sym2.ext
    intro x
    rw [mem_finsetPairSym2 h2, Sym2.mem_iff]
    have hsub : ({u, v} : Finset V) ⊆ π.rep e := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hcard : ({u, v} : Finset V).card = (π.rep e).card := by
      rw [Finset.card_pair huv, h2]
    have heq : ({u, v} : Finset V) = π.rep e := Finset.eq_of_subset_of_card_le hsub hcard.ge
    rw [← heq, Finset.mem_insert, Finset.mem_singleton]

/-- `π` is **acyclic** (a quasiforest) if `π*` is a forest (no parallel edges and underlying
simple graph is acyclic). -/
def IsAcyclic (π : Quasigraph H) : Prop :=
  π.toMultigraph.IsAcyclic π.toMultigraph_isLoopless

/-- `π` is a **quasitree** if `π*` is a tree. -/
def IsQuasitree (π : Quasigraph H) : Prop :=
  π.toMultigraph.IsTree π.toMultigraph_isLoopless

/-- `π` is a **quasicycle** if `π*` consists of a single cycle (either two distinct hyperedges
sharing the same 2-element representation and no other used hyperedges, or injective
`toMultigraph.ends` whose used edges are precisely the edges of a simple cycle in
`π.simpleGraph`). -/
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

/-- Finiteness of `Quasigraph H` when `V` and `E` are finite. -/
noncomputable instance Quasigraph.fintype {V E : Type*} [Fintype V] [Fintype E]
    (H : Hypergraph3 V E) : Fintype (Quasigraph H) := by
  classical
  refine Fintype.ofEquiv
    {f : E → Finset V // (∀ e, f e ⊆ H.verts e) ∧ (∀ e, f e = ∅ ∨ (f e).card = 2)}
    { toFun := fun ⟨f, h1, h2⟩ => ⟨f, h1, h2⟩
      invFun := fun π => ⟨π.rep, π.rep_sub, π.rep_card⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

end KaiserVrana
