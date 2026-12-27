module

public import KaiserVrana.Defs
public import KaiserVrana.SpanningQuasitree
public import KaiserVrana.EvenJoin

@[expose] public section

/-!
# Dominating Eulerian Subgraphs and `X`-Joins in Essentially `5`-Edge-Connected Multigraphs
(Kaiser–Vrána 2012, Proposition 22 & Section 9)

This module proves:
1. **`kaiser_vrana_essential_X_join` (Proposition 22 + Section 9 unified):**
   Let `M` be a finite loopless essentially `5`-edge-connected multigraph with minimum edge weight
   at least `6`. For any set `D` of at most `2` edges and any even-cardinality subset `X` of
   `V_{\ge 4} = {v | 4 ≤ M.degree v}`, the edge-deleted multigraph `M - D` contains a connected
   `X`-join spanning `V_{\ge 4}` (i.e., `F ⊆ Dᶜ` with `M.IsConnectedXJoin X V_{\ge 4} S F`).
2. **`kaiser_vrana_dominating_eulerian` (Proposition 22):**
   The `D = ∅, X = ∅` specialization: `M` contains a connected Eulerian subgraph spanning
   `V_{\ge 4}`.
-/

namespace KaiserVrana

open scoped Classical

/-! ### Section 1: Basic Multigraph Weight, Parity, and Lifting Helpers -/

section BasicHelpers

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Parallel edges between `u` and `v` in `M`. -/
noncomputable def parEdges (M : Multigraph V E) (u v : V) : Finset E :=
  Finset.univ.filter fun e : E => M.ends e = s(u, v)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem mem_incEdges {M : Multigraph V E} {v : V} {e : E} :
    e ∈ M.incEdges v ↔ v ∈ M.ends e := by
  simp [Multigraph.incEdges]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem mem_cutEdges {M : Multigraph V E} {A : Finset V} {e : E} :
    e ∈ M.cutEdges A ↔ ∃ a b : V, M.ends e = s(a, b) ∧ a ∈ A ∧ b ∉ A := by
  simp [Multigraph.cutEdges]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem mem_inducedEdges {M : Multigraph V E} {A : Finset V} {e : E} :
    e ∈ M.inducedEdges A ↔ ∀ v ∈ M.ends e, v ∈ A := by
  simp [Multigraph.inducedEdges]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem mem_outsideEdges {M : Multigraph V E} {A : Finset V} {e : E} :
    e ∈ M.outsideEdges A ↔ ∀ v ∈ M.ends e, v ∉ A := by
  simp [Multigraph.outsideEdges]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem ends_eq_pair_of_mem {M : Multigraph V E} {e : E} {a b : V}
    (hab : a ≠ b) (ha : a ∈ M.ends e) (hb : b ∈ M.ends e) : M.ends e = s(a, b) := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, M.ends e = s(x, y) := by
    induction M.ends e using Sym2.ind with | _ x y => exact ⟨x, y, rfl⟩
  rw [hxy, Sym2.mem_iff] at ha hb
  rw [hxy]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hab

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem exists_other_end {M : Multigraph V E} (hL : M.IsLoopless) {e : E} {a : V}
    (ha : a ∈ M.ends e) : ∃ b : V, M.ends e = s(a, b) ∧ b ≠ a := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, M.ends e = s(x, y) := by
    induction M.ends e using Sym2.ind with | _ x y => exact ⟨x, y, rfl⟩
  have hne : x ≠ y := hL.ne_of_ends hxy
  rw [hxy, Sym2.mem_iff] at ha
  rcases ha with rfl | rfl
  · exact ⟨y, hxy, hne.symm⟩
  · exact ⟨x, hxy.trans Sym2.eq_swap, hne⟩

omit [Fintype V] [DecidableEq E] in
theorem mem_parEdges {M : Multigraph V E} {u v : V} {e : E} :
    e ∈ parEdges M u v ↔ M.ends e = s(u, v) := by
  simp [parEdges]

omit [Fintype V] [DecidableEq E] in
theorem parEdges_symm (M : Multigraph V E) (u v : V) :
    parEdges M u v = parEdges M v u := by
  ext e; simp [parEdges, Sym2.eq_swap]

theorem edgeWeight_eq_card {M : Multigraph V E} (e : E) :
    M.edgeWeight e = (Finset.univ.filter fun f : E => f ≠ e ∧ ∃ w, w ∈ M.ends e ∧ w ∈ M.ends f).card := by
  unfold Multigraph.edgeWeight; congr 1; ext f; simp

omit [Fintype V] in
theorem parEdges_eq_inter (M : Multigraph V E) {u v : V} (huv : u ≠ v) :
    parEdges M u v = M.incEdges u ∩ M.incEdges v := by
  ext e
  rw [mem_parEdges, Finset.mem_inter, mem_incEdges, mem_incEdges]
  constructor
  · intro h; rw [h]; exact ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  · rintro ⟨hu, hv⟩; exact ends_eq_pair_of_mem huv hu hv

omit [Fintype V] in
/-- Exact edge-weight formula for a loopless multigraph:
if `M.ends e = s(u, v)`, then `M.edgeWeight e + (parEdges M u v).card + 1 = M.degree u + M.degree v`. -/
theorem edgeWeight_add_par_add_one {M : Multigraph V E} (hL : M.IsLoopless) {e : E} {u v : V}
    (he : M.ends e = s(u, v)) :
    M.edgeWeight e + (parEdges M u v).card + 1 = M.degree u + M.degree v := by
  have huv : u ≠ v := hL.ne_of_ends he
  have hset : (Finset.univ.filter fun f : E => f ≠ e ∧ ∃ w, w ∈ M.ends e ∧ w ∈ M.ends f) =
      (M.incEdges u ∪ M.incEdges v).erase e := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_union,
      mem_incEdges, he, Sym2.mem_iff]
    constructor
    · rintro ⟨hne, w, rfl | rfl, hwf⟩
      · exact ⟨hne, Or.inl hwf⟩
      · exact ⟨hne, Or.inr hwf⟩
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, u, Or.inl rfl, h⟩
      · exact ⟨hne, v, Or.inr rfl, h⟩
  have he_in : e ∈ M.incEdges u ∪ M.incEdges v :=
    Finset.mem_union_left _ (mem_incEdges.mpr (by rw [he]; exact Sym2.mem_mk_left _ _))
  have hcard_er : ((M.incEdges u ∪ M.incEdges v).erase e).card + 1 =
      (M.incEdges u ∪ M.incEdges v).card := Finset.card_erase_add_one he_in
  have hcard_un := Finset.card_union_add_card_inter (M.incEdges u) (M.incEdges v)
  rw [← parEdges_eq_inter M huv, M.card_incEdges u, M.card_incEdges v] at hcard_un
  have hw : M.edgeWeight e = ((M.incEdges u ∪ M.incEdges v).erase e).card := by
    unfold Multigraph.edgeWeight
    congr 1; ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_union,
      mem_incEdges, he, Sym2.mem_iff]
    constructor
    · rintro ⟨hne, w, rfl | rfl, hwf⟩
      · exact ⟨hne, Or.inl hwf⟩
      · exact ⟨hne, Or.inr hwf⟩
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, u, Or.inl rfl, h⟩
      · exact ⟨hne, v, Or.inr rfl, h⟩
  omega

omit [Fintype V] in
/-- Under `MinEdgeWeightGe 6`, every edge `e = uv` satisfies `M.degree u + M.degree v ≥ 8`,
and `M.degree u + M.degree v ≥ 7 + (parEdges M u v).card`. -/
theorem degree_add_ge_of_weight6 {M : Multigraph V E} (hL : M.IsLoopless) (hW6 : M.MinEdgeWeightGe 6)
    {e : E} {u v : V} (he : M.ends e = s(u, v)) :
    7 + (parEdges M u v).card ≤ M.degree u + M.degree v ∧ 8 ≤ M.degree u + M.degree v := by
  have h1 := edgeWeight_add_par_add_one hL he
  have h2 := hW6 e
  have hp : 1 ≤ (parEdges M u v).card := Finset.card_pos.mpr ⟨e, mem_parEdges.mpr he⟩
  omega

omit [Fintype E] [DecidableEq E] in
/-- Handshaking parity deduction: if `Even X.card` and `Odd (M.subDegree F v) ↔ v ∈ X` for all
`v ≠ z`, then it automatically holds at `v = z` as well! -/
theorem odd_subDegree_at_last_of_handshaking {M : Multigraph V E} (hL : M.IsLoopless)
    (F : Finset E) (X : Finset V) (hEvenX : Even X.card) (z : V)
    (hother : ∀ v : V, v ≠ z → (Odd (M.subDegree F v) ↔ v ∈ X)) :
    Odd (M.subDegree F z) ↔ z ∈ X := by
  have hsum_even : Even (∑ v : V, M.subDegree F v) := by
    rw [M.sum_subDegree hL F]; exact ⟨F.card, by omega⟩
  -- For any `A : Finset V`, `Even (∑ v ∈ A, M.subDegree F v) ↔ Even (A.filter (fun v => Odd (M.subDegree F v))).card`.
  have hsum_mod : ∀ A : Finset V,
      Even (∑ v ∈ A, M.subDegree F v) ↔ Even (A.filter fun v => Odd (M.subDegree F v)).card := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert, Nat.even_add, ih]
      by_cases ho : Odd (M.subDegree F a)
      · simp only [ho, ↓reduceIte, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
        have hne : ¬ Even (M.subDegree F a) := Nat.not_even_iff_odd.mpr ho
        rw [Nat.even_add_one]
        tauto
      · simp only [ho, ↓reduceIte]
        have he : Even (M.subDegree F a) := Nat.not_odd_iff_even.mp ho
        simp [he]
  have hodd_even : Even (Finset.univ.filter fun v : V => Odd (M.subDegree F v)).card :=
    (hsum_mod Finset.univ).mp hsum_even
  set O := Finset.univ.filter fun v : V => Odd (M.subDegree F v)
  have her_eq : O.erase z = X.erase z := by
    ext v
    simp only [Finset.mem_erase, O, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvz, ho⟩; exact ⟨hvz, (hother v hvz).mp ho⟩
    · rintro ⟨hvz, hx⟩; exact ⟨hvz, (hother v hvz).mpr hx⟩
  by_cases hzO : z ∈ O <;> by_cases hzX : z ∈ X
  · simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hzO; simp [hzO, hzX]
  · exfalso
    have h1 : (O.erase z).card + 1 = O.card := Finset.card_erase_add_one hzO
    have h2 : (X.erase z).card = X.card := by rw [Finset.erase_eq_of_notMem hzX]
    rw [her_eq, h2] at h1
    obtain ⟨a, ha⟩ := hodd_even; obtain ⟨b, hb⟩ := hEvenX; omega
  · exfalso
    have h1 : (O.erase z).card = O.card := by rw [Finset.erase_eq_of_notMem hzO]
    have h2 : (X.erase z).card + 1 = X.card := Finset.card_erase_add_one hzX
    rw [her_eq] at h1
    obtain ⟨a, ha⟩ := hodd_even; obtain ⟨b, hb⟩ := hEvenX; omega
  · simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hzO; simp [hzO, hzX]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Helper: lifting a connected `X`-join along an embedding of multigraphs `(embV, embE)`. -/
theorem lift_join_embedding {V' E' : Type*} [DecidableEq V'] [DecidableEq E']
    {M' : Multigraph V' E'} {M : Multigraph V E}
    (embV : V' ↪ V) (embE : E' ↪ E)
    (hend : ∀ e : E', M.ends (embE e) = Sym2.map embV (M'.ends e))
    {X' W' S' : Finset V'} {F' : Finset E'}
    (hJoin : M'.IsConnectedXJoin X' W' S' F') :
    M.IsConnectedXJoin (X'.map embV) (W'.map embV) (S'.map embV) (F'.map embE) := by
  obtain ⟨hWS, hSne, hFsub, hConn, hDeg⟩ := hJoin
  refine ⟨Finset.map_subset_map.mpr hWS, hSne.map, ?_, ?_, ?_⟩
  · intro e he v hv
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    rw [hend e'] at hv
    obtain ⟨v', hv', rfl⟩ := Sym2.mem_map.mp hv
    exact Finset.mem_map.mpr ⟨v', hFsub e' he' v' hv', rfl⟩
  · intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    have hp := hConn u' hu' v' hv'
    clear hv hv'
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a' b' _ hs ih =>
      refine ih.tail ⟨Finset.mem_map.mpr ⟨a', hs.1, rfl⟩,
        Finset.mem_map.mpr ⟨b', hs.2.1, rfl⟩, ?_⟩
      obtain ⟨e', he', heq'⟩ := hs.2.2
      exact ⟨embE e', Finset.mem_map.mpr ⟨e', he', rfl⟩, by rw [hend e', heq', Sym2.map_mk]⟩
  · intro v
    by_cases hv : ∃ v' : V', embV v' = v
    · obtain ⟨v', rfl⟩ := hv
      have hdeg_eq : M.subDegree (F'.map embE) (embV v') = M'.subDegree F' v' := by
        rw [Multigraph.subDegree_eq_card_filter, Multigraph.subDegree_eq_card_filter]
        refine Finset.card_bij (fun e he => Classical.choose (Finset.mem_map.mp (Finset.mem_filter.mp he).1))
          (fun e he => ?_) (fun e₁ he₁ e₂ he₂ heq => ?_) (fun e' he' => ?_)
        · rw [Finset.mem_filter] at he
          have hspec := Classical.choose_spec (Finset.mem_map.mp he.1)
          rw [Finset.mem_filter]
          refine ⟨hspec.1, ?_⟩
          have hv_mem := he.2
          rw [← hspec.2, hend] at hv_mem
          obtain ⟨w', hw', hw_eq⟩ := Sym2.mem_map.mp hv_mem
          exact (embV.injective hw_eq) ▸ hw'
        · have h1 := (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_filter.mp he₁).1)).2
          have h2 := (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_filter.mp he₂).1)).2
          rw [← h1, ← h2, heq]
        · rw [Finset.mem_filter] at he'
          have hmem : embE e' ∈ (F'.map embE).filter (fun e => embV v' ∈ M.ends e) := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_map.mpr ⟨e', he'.1, rfl⟩, by
              rw [hend e']; exact Sym2.mem_map.mpr ⟨v', he'.2, rfl⟩⟩
          refine ⟨embE e', hmem, ?_⟩
          have hspec := (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_filter.mp hmem).1)).2
          exact embE.injective hspec
      rw [hdeg_eq, hDeg v']
      simp only [Finset.mem_map]
      exact ⟨fun hv' => ⟨v', hv', rfl⟩, fun ⟨w', hw', heq⟩ => embV.injective heq ▸ hw'⟩
    · have h0 : M.subDegree (F'.map embE) v = 0 := by
        rw [Multigraph.subDegree_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [Finset.mem_filter] at he
        obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he.1
        rw [hend e'] at he
        obtain ⟨v', _, rfl⟩ := Sym2.mem_map.mp he.2
        exact hv ⟨v', rfl⟩
      have hnin : v ∉ X'.map embV := by
        intro hm; obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hm; exact hv ⟨v', rfl⟩
      rw [h0]; simp [hnin]

omit [Fintype V] [Fintype E] in
/-- Helper: lifting a connected `X`-join when a reduced multigraph `M'` on `{u : V // u ≠ v}`
and `E_sub ⊕ PUnit` was obtained by deleting `v` and replacing a 2-edge path `w₁ —(e₁)— v —(e₂)— w₂`
by a single synthetic edge `e₀ = Sum.inr PUnit.unit` between `w₁` and `w₂`. -/
theorem lift_join_split_edge {E_sub : Type*} [Fintype E_sub] [DecidableEq E_sub]
    {M : Multigraph V E} {v w₁ w₂ : V} (hw1v : w₁ ≠ v) (hw2v : w₂ ≠ v) (hw12 : w₁ ≠ w₂)
    {e₁ e₂ : E} (he1 : M.ends e₁ = s(v, w₁)) (he2 : M.ends e₂ = s(v, w₂))
    {M' : Multigraph {u : V // u ≠ v} (E_sub ⊕ PUnit)}
    (embE : E_sub ↪ E)
    (hemb_v : ∀ e : E_sub, v ∉ M.ends (embE e))
    (hemb_ends : ∀ e : E_sub, M.ends (embE e) = Sym2.map Subtype.val (M'.ends (Sum.inl e)))
    (he0_ends : M'.ends (Sum.inr PUnit.unit) = s(⟨w₁, hw1v⟩, ⟨w₂, hw2v⟩))
    {X' W' S' : Finset {u : V // u ≠ v}} {F' : Finset (E_sub ⊕ PUnit)}
    (hJoin : M'.IsConnectedXJoin X' W' S' F')
    {D : Finset E}
    (hD_old : ∀ e : E_sub, Sum.inl e ∈ F' → embE e ∉ D)
    (hD_new : Sum.inr PUnit.unit ∈ F' → e₁ ∉ D ∧ e₂ ∉ D) :
    ∃ (S : Finset V) (F : Finset E),
      Disjoint F D ∧
      M.IsConnectedXJoin
        (X'.map ⟨Subtype.val, Subtype.val_injective⟩)
        (W'.map ⟨Subtype.val, Subtype.val_injective⟩)
        S F := by
  let embV : {u : V // u ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let e₀ : E_sub ⊕ PUnit := Sum.inr PUnit.unit
  let F_sub : Finset E_sub := Finset.univ.filter fun e => Sum.inl e ∈ F'
  let F_old : Finset E := F_sub.map embE
  have he12_ne : e₁ ≠ e₂ := fun h => by
    rw [h, he2] at he1
    rcases Sym2.eq_iff.mp he1 with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hw12 h'.symm
    · exact hw1v h'.symm
  have he1_nin : e₁ ∉ F_old := by
    intro h; obtain ⟨e, _, heq⟩ := Finset.mem_map.mp h
    exact hemb_v e (by rw [heq, he1]; exact Sym2.mem_mk_left _ _)
  have he2_nin : e₂ ∉ F_old := by
    intro h; obtain ⟨e, _, heq⟩ := Finset.mem_map.mp h
    exact hemb_v e (by rw [heq, he2]; exact Sym2.mem_mk_left _ _)
  obtain ⟨hWS, hSne, hFsub, hConn, hDeg⟩ := hJoin
  let S : Finset V := if e₀ ∈ F' then insert v (S'.map embV) else S'.map embV
  let F : Finset E := if e₀ ∈ F' then insert e₁ (insert e₂ F_old) else F_old
  have hS'_sub_S : S'.map embV ⊆ S := by
    dsimp only [S]; split_ifs
    · exact Finset.subset_insert _ _
    · exact le_rfl
  have hFold_sub_F : F_old ⊆ F := by
    dsimp only [F]; split_ifs
    · exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    · exact le_rfl
  refine ⟨S, F, ?_, (Finset.map_subset_map.mpr hWS).trans hS'_sub_S, ?_, ?_, ?_, ?_⟩
  · -- Disjoint F D
    rw [Finset.disjoint_left]; intro e he
    have hFold_D : ∀ f ∈ F_old, f ∉ D := fun f hf => by
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp hf
      exact hD_old e' (Finset.mem_filter.mp he').2
    dsimp only [F] at he; split_ifs at he with h0
    · simp only [Finset.mem_insert] at he
      rcases he with rfl | rfl | hf
      · exact (hD_new h0).1
      · exact (hD_new h0).2
      · exact hFold_D e hf
    · exact hFold_D e he
  · -- S.Nonempty
    obtain ⟨u', hu'⟩ := hSne
    exact ⟨u'.1, hS'_sub_S (Finset.mem_map.mpr ⟨u', hu', rfl⟩)⟩
  · -- Endpoints of F lie in S
    intro e he u hu
    have hFold_v : ∀ f ∈ F_old, ∀ x ∈ M.ends f, x ∈ S'.map embV := by
      intro f hf x hx
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp hf
      rw [hemb_ends e'] at hx
      obtain ⟨x', hx', rfl⟩ := Sym2.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨x', hFsub (Sum.inl e') (Finset.mem_filter.mp he').2 x' hx', rfl⟩
    dsimp only [F] at he; split_ifs at he with h0
    · simp only [Finset.mem_insert] at he
      rcases he with rfl | rfl | hf
      · rw [he1, Sym2.mem_iff] at hu
        rcases hu with rfl | h_eq
        · simp [S, h0]
        · rw [h_eq]
          exact hS'_sub_S (Finset.mem_map.mpr ⟨⟨w₁, hw1v⟩,
            hFsub e₀ h0 ⟨w₁, hw1v⟩ (by rw [he0_ends]; exact Sym2.mem_mk_left _ _), rfl⟩)
      · rw [he2, Sym2.mem_iff] at hu
        rcases hu with rfl | h_eq
        · simp [S, h0]
        · rw [h_eq]
          exact hS'_sub_S (Finset.mem_map.mpr ⟨⟨w₂, hw2v⟩,
            hFsub e₀ h0 ⟨w₂, hw2v⟩ (by rw [he0_ends]; exact Sym2.mem_mk_right _ _), rfl⟩)
      · exact hS'_sub_S (hFold_v e hf u hu)
    · exact hS'_sub_S (hFold_v e he u hu)
  · -- Connectivity of (S, F)
    have hstep_lift : ∀ a' b' : {u : V // u ≠ v},
        a' ∈ S' → b' ∈ S' → (∃ e' ∈ F', M'.ends e' = s(a', b')) →
        Relation.ReflTransGen (fun a b : V => a ∈ S ∧ b ∈ S ∧ ∃ e ∈ F, M.ends e = s(a, b)) a'.1 b'.1 := by
      intro a' b' ha' hb' ⟨e', he', hend'⟩
      have haS : a'.1 ∈ S := hS'_sub_S (Finset.mem_map.mpr ⟨a', ha', rfl⟩)
      have hbS : b'.1 ∈ S := hS'_sub_S (Finset.mem_map.mpr ⟨b', hb', rfl⟩)
      cases e' with
      | inl e_s =>
        refine Relation.ReflTransGen.single ⟨haS, hbS, embE e_s,
          hFold_sub_F (Finset.mem_map.mpr ⟨e_s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩, rfl⟩), ?_⟩
        rw [hemb_ends e_s, hend', Sym2.map_mk]
      | inr u_unit =>
        cases u_unit
        have h0 : e₀ ∈ F' := he'
        have hvS : v ∈ S := by simp [S, h0]
        have he1F : e₁ ∈ F := by simp [F, h0]
        have he2F : e₂ ∈ F := by simp [F, h0]
        have hpair : (a'.1 = w₁ ∧ b'.1 = w₂) ∨ (a'.1 = w₂ ∧ b'.1 = w₁) := by
          have := he0_ends.symm.trans hend'
          rcases Sym2.eq_iff.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(congrArg Subtype.val h1).symm, (congrArg Subtype.val h2).symm⟩
          · exact Or.inr ⟨(congrArg Subtype.val h2).symm, (congrArg Subtype.val h1).symm⟩
        rcases hpair with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
        · exact (Relation.ReflTransGen.single ⟨haS, hvS, e₁, he1F, by rw [ha1, he1, Sym2.eq_swap]⟩).trans
            (Relation.ReflTransGen.single ⟨hvS, hbS, e₂, he2F, by rw [hb2, he2]⟩)
        · exact (Relation.ReflTransGen.single ⟨haS, hvS, e₂, he2F, by rw [ha2, he2, Sym2.eq_swap]⟩).trans
            (Relation.ReflTransGen.single ⟨hvS, hbS, e₁, he1F, by rw [hb1, he1]⟩)
    have hreach_S' : ∀ u' ∈ S', ∀ v' ∈ S',
        Relation.ReflTransGen (fun a b : V => a ∈ S ∧ b ∈ S ∧ ∃ e ∈ F, M.ends e = s(a, b)) u'.1 v'.1 := by
      intro u' hu' v' hv'
      have hp := hConn u' hu' v' hv'
      clear hv'
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih => exact ih.trans (hstep_lift _ _ hs.1 hs.2.1 hs.2.2)
    -- Any `u ∈ S` reaches some `u' ∈ S'` and vice versa!
    have hsym : ∀ {a b : V},
        Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y)) a b →
        Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y)) b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        exact Relation.ReflTransGen.head ⟨hs.2.1, hs.1, by
          obtain ⟨e, he, hEq⟩ := hs.2.2; exact ⟨e, he, hEq.trans Sym2.eq_swap⟩⟩ ih
    have hex_S' : ∀ u ∈ S, ∃ u' ∈ S',
        Relation.ReflTransGen (fun a b : V => a ∈ S ∧ b ∈ S ∧ ∃ e ∈ F, M.ends e = s(a, b)) u u'.1 := by
      intro u hu
      dsimp only [S] at hu; split_ifs at hu with h0
      · rcases Finset.mem_insert.mp hu with rfl | hu'
        · have hw1_S' : ⟨w₁, hw1v⟩ ∈ S' := hFsub e₀ h0 ⟨w₁, hw1v⟩ (by rw [he0_ends]; exact Sym2.mem_mk_left _ _)
          refine ⟨⟨w₁, hw1v⟩, hw1_S', Relation.ReflTransGen.single ⟨by simp [S, h0],
            hS'_sub_S (Finset.mem_map.mpr ⟨⟨w₁, hw1v⟩, hw1_S', rfl⟩), e₁, by simp [F, h0], he1⟩⟩
        · obtain ⟨u', hu'', rfl⟩ := Finset.mem_map.mp hu'
          exact ⟨u', hu'', Relation.ReflTransGen.refl⟩
      · obtain ⟨u', hu'', rfl⟩ := Finset.mem_map.mp hu
        exact ⟨u', hu'', Relation.ReflTransGen.refl⟩
    intro u hu w hw
    obtain ⟨u', hu', h1⟩ := hex_S' u hu
    obtain ⟨w', hw', h2⟩ := hex_S' w hw
    exact h1.trans ((hreach_S' u' hu' w' hw').trans (hsym h2))
  · -- Subdegrees match!
    intro u
    by_cases huv : u = v
    · subst huv
      have hFold_v : F_old.filter (fun e => u ∈ M.ends e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro e he
        obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
        exact hemb_v e'
      have hnin : u ∉ X'.map embV := by
        intro h; obtain ⟨x', _, hx'⟩ := Finset.mem_map.mp h; exact x'.2 hx'
      rw [Multigraph.subDegree_eq_card_filter]
      have h1 : u ∈ M.ends e₁ := by rw [he1]; exact Sym2.mem_mk_left _ _
      have h2 : u ∈ M.ends e₂ := by rw [he2]; exact Sym2.mem_mk_left _ _
      dsimp only [F]; split_ifs
      · simp [Finset.filter_insert, h1, h2, hFold_v, Finset.card_pair he12_ne]
      · simp [hFold_v]
    · let u' : {x : V // x ≠ v} := ⟨u, huv⟩
      -- Count edges of `F_old` incident to `u` = count edges of `F'.erase e₀` incident to `u'`!
      have hFold_cnt : (F_old.filter (fun e => u ∈ M.ends e)).card =
          ((F'.erase e₀).filter (fun e' => u' ∈ M'.ends e')).card := by
        refine Finset.card_bij (fun e he => Sum.inl (Classical.choose (Finset.mem_map.mp (Finset.mem_filter.mp he).1)))
          (fun e he => ?_) (fun e₁' he₁' e₂' he₂' heq => ?_) (fun e' he' => ?_)
        · rw [Finset.mem_filter] at he ⊢
          have hsp := Classical.choose_spec (Finset.mem_map.mp he.1)
          refine ⟨Finset.mem_erase.mpr ⟨by simp [e₀], (Finset.mem_filter.mp hsp.1).2⟩, ?_⟩
          have hm := he.2; rw [← hsp.2, hemb_ends] at hm
          obtain ⟨x', hx', hxu⟩ := Sym2.mem_map.mp hm
          have : x' = u' := Subtype.ext hxu
          exact this ▸ hx'
        · have h1 := (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_filter.mp he₁').1)).2
          have h2 := (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_filter.mp he₂').1)).2
          have hinj : Classical.choose (Finset.mem_map.mp (Finset.mem_filter.mp he₁').1) =
              Classical.choose (Finset.mem_map.mp (Finset.mem_filter.mp he₂').1) :=
            Sum.inl.inj heq
          rw [← h1, ← h2, hinj]
        · rw [Finset.mem_filter] at he'
          obtain ⟨hne0, he'F⟩ := Finset.mem_erase.mp he'.1
          cases e' with
          | inr u_unit => cases u_unit; exact absurd rfl hne0
          | inl e_s =>
            have hmem : embE e_s ∈ F_old.filter (fun e => u ∈ M.ends e) := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_map.mpr ⟨e_s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'F⟩, rfl⟩, ?_⟩
              rw [hemb_ends e_s]; exact Sym2.mem_map.mpr ⟨u', he'.2, rfl⟩
            refine ⟨embE e_s, hmem, ?_⟩
            have hsp := (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_filter.mp hmem).1)).2
            exact congrArg Sum.inl (embE.injective hsp)
      have hdeg_eq : M.subDegree F u = M'.subDegree F' u' := by
        rw [Multigraph.subDegree_eq_card_filter, Multigraph.subDegree_eq_card_filter]
        dsimp only [F]; split_ifs with h0
        · rw [Finset.filter_insert, Finset.filter_insert]
          have h1 : (u ∈ M.ends e₁) ↔ u = w₁ := by rw [he1, Sym2.mem_iff]; simp [huv]
          have h2 : (u ∈ M.ends e₂) ↔ u = w₂ := by rw [he2, Sym2.mem_iff]; simp [huv]
          have h0m : (u' ∈ M'.ends e₀) ↔ (u = w₁ ∨ u = w₂) := by
            rw [he0_ends, Sym2.mem_iff]; simp [u', Subtype.ext_iff]
          have her_eq : F' = insert e₀ (F'.erase e₀) := (Finset.insert_erase h0).symm
          conv_rhs => rw [her_eq, Finset.filter_insert]
          have he1_nin_f : e₁ ∉ F_old.filter (fun e => u ∈ M.ends e) := fun h => he1_nin (Finset.mem_filter.mp h).1
          have he2_nin_f : e₂ ∉ F_old.filter (fun e => u ∈ M.ends e) := fun h => he2_nin (Finset.mem_filter.mp h).1
          have he0_nin_f : e₀ ∉ (F'.erase e₀).filter (fun e' => u' ∈ M'.ends e') :=
            fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
          by_cases hu1 : u = w₁
          · have hu2 : u ≠ w₂ := hu1 ▸ hw12
            simp only [h1.mpr hu1, h2.not.mpr hu2, h0m.mpr (Or.inl hu1), ↓reduceIte,
              Finset.card_insert_of_notMem he1_nin_f, Finset.card_insert_of_notMem he0_nin_f, hFold_cnt]
          · by_cases hu2 : u = w₂
            · simp only [h1.not.mpr hu1, h2.mpr hu2, h0m.mpr (Or.inr hu2), ↓reduceIte,
                Finset.card_insert_of_notMem he2_nin_f, Finset.card_insert_of_notMem he0_nin_f, hFold_cnt]
            · simp only [h1.not.mpr hu1, h2.not.mpr hu2, h0m.not.mpr (by tauto), ↓reduceIte, hFold_cnt]
        · rw [hFold_cnt, Finset.erase_eq_of_notMem h0]
      rw [hdeg_eq, hDeg u']
      simp only [Finset.mem_map]
      exact ⟨fun hu' => ⟨u', hu', rfl⟩, fun ⟨w', hw', heq⟩ => (Subtype.ext (show w'.1 = u'.1 from heq)) ▸ hw'⟩

end BasicHelpers

/-! ### Section 2: Direct Shortcuts (Small `V_{\ge 4}`, Single Hub, Two Hubs) -/

section DirectShortcuts

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- **Shortcut 1:** If `W.card ≤ 1` and `X ⊆ W` has even cardinality, `(S, ∅)` is a connected
`X`-join spanning `W` avoiding any `D`. -/
theorem shortcut_card_le_one [Nonempty V] (M : Multigraph V E) (W X : Finset V)
    (hXW : X ⊆ W) (hEvenX : Even X.card) (hW1 : W.card ≤ 1) (D : Finset E) :
    ∃ (S : Finset V) (F : Finset E), Disjoint F D ∧ M.IsConnectedXJoin X W S F := by
  have hXempty : X = ∅ := by
    have hle : X.card ≤ 1 := (Finset.card_le_card hXW).trans hW1
    obtain ⟨k, hk⟩ := hEvenX
    exact Finset.card_eq_zero.mp (by omega)
  subst hXempty
  by_cases hWe : W = ∅
  · subst hWe
    inhabit V
    refine ⟨{default}, ∅, Finset.disjoint_empty_left D, Finset.empty_subset _,
      Finset.singleton_nonempty _, by simp, ?_, fun v => by simp [Multigraph.subDegree_eq_card_filter]⟩
    intro u hu v hv
    rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact Relation.ReflTransGen.refl
  · obtain ⟨w, hw⟩ := Finset.ne_empty_iff_nonempty.mp hWe
    have hW_eq : W = {w} := Finset.card_le_one.mp hW1 |> fun h => by
      ext u; simp only [Finset.mem_singleton]
      exact ⟨fun hu => h u hu w hw, fun h => h ▸ hw⟩
    refine ⟨W, ∅, Finset.disjoint_empty_left D, le_rfl, ⟨w, hw⟩, by simp, ?_,
      fun v => by simp [Multigraph.subDegree_eq_card_filter]⟩
    intro u hu v hv
    rw [hW_eq, Finset.mem_singleton] at hu hv; subst hu; subst hv; exact Relation.ReflTransGen.refl

omit [Fintype V] in
/-- **Shortcut 2:** If `W ⊆ {w₁, w₂}` (`w₁ ≠ w₂`) and there are at least `2` parallel edges
between `w₁` and `w₂` outside `D`, then `M - D` contains a connected `X`-join spanning `W`
for any even `X ⊆ W`. -/
theorem shortcut_two_parallel (M : Multigraph V E) {w₁ w₂ : V} (hne : w₁ ≠ w₂)
    (W X : Finset V) (hWsub : W ⊆ {w₁, w₂}) (hXW : X ⊆ W) (hEvenX : Even X.card)
    (D : Finset E) (hpar : 2 ≤ (parEdges M w₁ w₂ \ D).card) :
    ∃ (S : Finset V) (F : Finset E), Disjoint F D ∧ M.IsConnectedXJoin X W S F := by
  by_cases hXe : X = ∅
  · subst hXe
    obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hpar
    refine ⟨{w₁, w₂}, F, ?_, hWsub, ⟨w₁, Finset.mem_insert_self _ _⟩, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro e he; exact (Finset.mem_sdiff.mp (hFsub he)).2
    · intro e he v hv
      have hpe := mem_parEdges.mp (Finset.mem_sdiff.mp (hFsub he)).1
      rw [hpe, Sym2.mem_iff] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv
    · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
      have he₀_ends : M.ends e₀ = s(w₁, w₂) := mem_parEdges.mp (Finset.mem_sdiff.mp (hFsub he₀)).1
      have h1in : w₁ ∈ ({w₁, w₂} : Finset V) := Finset.mem_insert_self _ _
      have h2in : w₂ ∈ ({w₁, w₂} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨h1in, h2in, e₀, he₀, he₀_ends⟩
      · exact Relation.ReflTransGen.single ⟨h2in, h1in, e₀, he₀, he₀_ends.trans Sym2.eq_swap⟩
      · exact Relation.ReflTransGen.refl
    · intro v
      rw [Multigraph.subDegree_eq_card_filter]
      by_cases hv : v = w₁ ∨ v = w₂
      · have hfilt : F.filter (fun e => v ∈ M.ends e) = F := by
          rw [Finset.filter_eq_self]
          intro e he
          rw [mem_parEdges.mp (Finset.mem_sdiff.mp (hFsub he)).1, Sym2.mem_iff]; exact hv
        rw [hfilt, hFcard]; simp
      · have hfilt : F.filter (fun e => v ∈ M.ends e) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he
          rw [mem_parEdges.mp (Finset.mem_sdiff.mp (hFsub he)).1, Sym2.mem_iff]; exact hv
        rw [hfilt]; simp
  · -- `X` nonempty, `Even X.card`, `X ⊆ {w₁, w₂}` → `X = {w₁, w₂}`!
    have hXsub : X ⊆ {w₁, w₂} := hXW.trans hWsub
    have hXcard : X.card = 2 := by
      have hpos : 0 < X.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hXe)
      have hle2 : X.card ≤ 2 := (Finset.card_le_card hXsub).trans (by rw [Finset.card_pair hne])
      obtain ⟨k, hk⟩ := hEvenX; omega
    have hXeq : X = {w₁, w₂} :=
      Finset.eq_of_subset_of_card_le hXsub (by rw [Finset.card_pair hne, hXcard])
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < (parEdges M w₁ w₂ \ D).card)
    have he₀_ends := mem_parEdges.mp (Finset.mem_sdiff.mp he₀).1
    have he₀_nD := (Finset.mem_sdiff.mp he₀).2
    have h1in : w₁ ∈ ({w₁, w₂} : Finset V) := Finset.mem_insert_self _ _
    have h2in : w₂ ∈ ({w₁, w₂} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    refine ⟨{w₁, w₂}, {e₀}, by simp [he₀_nD], hWsub, ⟨w₁, h1in⟩, ?_, ?_, ?_⟩
    · intro e he v hv
      rw [Finset.mem_singleton] at he; subst he
      rw [he₀_ends, Sym2.mem_iff] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv
    · intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨h1in, h2in, e₀, Finset.mem_singleton_self _, he₀_ends⟩
      · exact Relation.ReflTransGen.single ⟨h2in, h1in, e₀, Finset.mem_singleton_self _,
          he₀_ends.trans Sym2.eq_swap⟩
      · exact Relation.ReflTransGen.refl
    · intro v
      rw [Multigraph.subDegree_eq_card_filter, hXeq]
      by_cases hv : v = w₁ ∨ v = w₂
      · have hmem : v ∈ M.ends e₀ := by rw [he₀_ends, Sym2.mem_iff]; exact hv
        simp only [Finset.filter_singleton, hmem, ↓reduceIte, Finset.card_singleton,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun _ => hv, fun _ => ⟨0, rfl⟩⟩
      · have hmem : v ∉ M.ends e₀ := by rw [he₀_ends, Sym2.mem_iff]; exact hv
        simp only [Finset.filter_singleton, hmem, ↓reduceIte, Finset.card_empty,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h hv⟩

/-- **Shortcut 3 (Single Hub `z`):** If every `w ∈ W \ {z}` has at least `2` parallel edges to `z`
outside `D`, then `M - D` contains a connected `X`-join spanning `W` for any even `X ⊆ W`. -/
theorem shortcut_hub {M : Multigraph V E} (hL : M.IsLoopless) (z : V)
    (W X : Finset V) (hXW : X ⊆ W) (hEvenX : Even X.card) (D : Finset E)
    (hhub : ∀ w ∈ W, w ≠ z → 2 ≤ (parEdges M w z \ D).card) :
    ∃ (S : Finset V) (F : Finset E), Disjoint F D ∧ M.IsConnectedXJoin X W S F := by
  -- For each `w ∈ W.erase z`, choose a subset `Fw w ⊆ parEdges M w z \ D` of size `1` if `w ∈ X`, else `2`!
  have hpick : ∀ w ∈ W.erase z, ∃ Fw : Finset E,
      Fw ⊆ parEdges M w z \ D ∧ Fw.card = if w ∈ X then 1 else 2 := by
    intro w hw
    have hwW : w ∈ W := Finset.mem_of_mem_erase hw
    have hwz : w ≠ z := Finset.ne_of_mem_erase hw
    have h2 := hhub w hwW hwz
    exact Finset.exists_subset_card_eq (by split_ifs <;> omega)
  let Fw : V → Finset E := fun w =>
    if h : w ∈ W.erase z then Classical.choose (hpick w h) else ∅
  let F : Finset E := (W.erase z).biUnion Fw
  let S : Finset V := insert z W
  have hFw_sub : ∀ w ∈ W.erase z, Fw w ⊆ parEdges M w z \ D := by
    intro w hw; simp only [Fw, hw, ↓reduceDIte]; exact (Classical.choose_spec (hpick w hw)).1
  have hFw_card : ∀ w ∈ W.erase z, (Fw w).card = if w ∈ X then 1 else 2 := by
    intro w hw; simp only [Fw, hw, ↓reduceDIte]; exact (Classical.choose_spec (hpick w hw)).2
  refine ⟨S, F, ?_, Finset.subset_insert z W, ⟨z, Finset.mem_insert_self _ _⟩, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e he
    obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_sdiff.mp (hFw_sub w hw hew)).2
  · intro e he v hv
    obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
    have hpe : M.ends e = s(w, z) := mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub w hw hew)).1
    rw [hpe, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hw)
    · exact Finset.mem_insert_self _ _
  · -- Every `u ∈ S` connects to `z` in 0 or 1 step!
    have hto_z : ∀ u ∈ S,
        Relation.ReflTransGen (fun a b : V => a ∈ S ∧ b ∈ S ∧ ∃ e ∈ F, M.ends e = s(a, b)) u z := by
      intro u hu
      by_cases huz : u = z
      · subst huz; exact Relation.ReflTransGen.refl
      · have huW : u ∈ W := by
          simp only [S, Finset.mem_insert] at hu
          rcases hu with rfl | h; exact absurd rfl huz; exact h
        have hu_er : u ∈ W.erase z := Finset.mem_erase.mpr ⟨huz, huW⟩
        have hpos : 0 < (Fw u).card := by rw [hFw_card u hu_er]; split_ifs <;> omega
        obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
        have he_ends := mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub u hu_er he)).1
        exact Relation.ReflTransGen.single ⟨hu, Finset.mem_insert_self _ _, e,
          Finset.mem_biUnion.mpr ⟨u, hu_er, he⟩, he_ends⟩
    have hsym : ∀ {a b : V},
        Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y)) a b →
        Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y)) b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        exact Relation.ReflTransGen.head ⟨hs.2.1, hs.1, by
          obtain ⟨e, he, hEq⟩ := hs.2.2; exact ⟨e, he, hEq.trans Sym2.eq_swap⟩⟩ ih
    intro u hu v hv
    exact (hto_z u hu).trans (hsym (hto_z v hv))
  · -- Parity: check every `v ≠ z`, then deduce `v = z` by handshaking!
    have hother : ∀ v : V, v ≠ z → (Odd (M.subDegree F v) ↔ v ∈ X) := by
      intro v hvz
      rw [Multigraph.subDegree_eq_card_filter]
      by_cases hvW : v ∈ W
      · have hv_er : v ∈ W.erase z := Finset.mem_erase.mpr ⟨hvz, hvW⟩
        have hfilt : F.filter (fun e => v ∈ M.ends e) = Fw v := by
          ext e
          simp only [F, Finset.mem_filter, Finset.mem_biUnion]
          constructor
          · rintro ⟨⟨w, hw, hew⟩, hve⟩
            have hpe := mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub w hw hew)).1
            rw [hpe, Sym2.mem_iff] at hve
            rcases hve with rfl | rfl
            · exact hew
            · exact absurd rfl hvz
          · intro hev
            refine ⟨⟨v, hv_er, hev⟩, ?_⟩
            rw [mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub v hv_er hev)).1, Sym2.mem_iff]
            exact Or.inl rfl
        rw [hfilt, hFw_card v hv_er]
        by_cases hvX : v ∈ X <;> simp [hvX]
      · have hfilt : F.filter (fun e => v ∈ M.ends e) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he
          obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
          rw [mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub w hw hew)).1, Sym2.mem_iff, not_or]
          exact ⟨fun h => hvW (h ▸ Finset.mem_of_mem_erase hw), hvz⟩
        rw [hfilt]; simp; exact fun h => hvW (hXW h)
    intro v
    by_cases hvz : v = z
    · subst hvz; exact odd_subDegree_at_last_of_handshaking hL F X hEvenX v hother
    · exact hother v hvz

set_option maxHeartbeats 400000 in
/-- **Shortcut 4 (Two Hubs `z, x`):**
Suppose `z ≠ x` are two vertices with `2 ≤ (parEdges M z x).card`, `U` is a (possibly empty)
subset of `V` disjoint from `W ∪ {z, x}` whose vertices have NO edges to `R' := V \ (U ∪ {z, x})`,
`M.inducedEdges R' = ∅` (so every edge outside `U ∪ {z}` touches `{z, x}`),
`5 ≤ (M.cutEdges (U ∪ {z})).card` (or `U = ∅ ∧ 5 ≤ M.degree z`), `3 ≤ M.degree x`,
`∀ u ∈ R', 3 ≤ M.degree u`, `M.IsEssentiallyEdgeConnected 5`, and `D.card ≤ 2`.
Then `M - D` contains a connected `X`-join spanning `W` for any even `X ⊆ W`! -/
theorem shortcut_two_hubs {M : Multigraph V E} (hL : M.IsLoopless)
    (hEss5 : M.IsEssentiallyEdgeConnected 5)
    (z x : V) (hzx : z ≠ x) (U W X : Finset V)
    (hW_def : W = Finset.univ.filter fun v : V => 4 ≤ M.degree v)
    (hXW : X ⊆ W) (hEvenX : Even X.card)
    (hzU : z ∉ U) (hxU : x ∉ U) (hUW : Disjoint U W)
    (hU_only_z : ∀ u ∈ U, ∀ e : E, u ∈ M.ends e → z ∈ M.ends e)
    (hR'_ind : M.inducedEdges (Finset.univ \ (U ∪ {z, x})) = ∅)
    (hp2 : 2 ≤ (parEdges M z x).card)
    (hdeg_z_out : 5 ≤ (M.incEdges z \ M.inducedEdges (U ∪ {z})).card)
    (hdeg_x : 3 ≤ M.degree x)
    (hR'_deg3 : ∀ u ∈ Finset.univ \ (U ∪ {z, x}),
      (parEdges M u z).Nonempty → (parEdges M u x).Nonempty → 3 ≤ M.degree u)
    (D : Finset E) (hD : D.card ≤ 2) :
    ∃ (S : Finset V) (F : Finset E), Disjoint F D ∧ M.IsConnectedXJoin X W S F := by
  set R' := Finset.univ \ (U ∪ {z, x})
  have hmem_R' : ∀ u : V, u ∈ R' ↔ u ∉ U ∧ u ≠ z ∧ u ≠ x := by
    intro u; simp only [R', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, not_or]
  -- Every edge incident to `u ∈ R'` goes to `z` or `x`!
  have hR'_to_zx : ∀ u ∈ R', ∀ e : E, u ∈ M.ends e → M.ends e = s(u, z) ∨ M.ends e = s(u, x) := by
    intro u hu e hue
    obtain ⟨w, hwe, _⟩ := exists_other_end hL hue
    have hw_not_U : w ∉ U := by
      intro hwU
      have hz_in := hU_only_z w hwU e (by rw [hwe]; exact Sym2.mem_mk_right _ _)
      rw [hwe, Sym2.mem_iff] at hz_in
      rcases hz_in with h1 | h2
      · exact ((hmem_R' u).mp hu).2.1 h1.symm
      · exact hzU (h2 ▸ hwU)
    have hw_not_R' : w ∉ R' := by
      intro hwR'
      have hind : e ∈ M.inducedEdges R' := mem_inducedEdges.mpr fun t ht => by
        rw [hwe, Sym2.mem_iff] at ht; rcases ht with rfl | rfl; exact hu; exact hwR'
      rw [hR'_ind] at hind; exact Finset.notMem_empty _ hind
    rw [hmem_R'] at hw_not_R'
    push Not at hw_not_R'
    by_cases hwz : w = z
    · exact Or.inl (hwz ▸ hwe)
    · exact Or.inr ((hw_not_R' hw_not_U hwz) ▸ hwe)
  -- For any `u ∈ R'`, `M.incEdges u` is the disjoint union of `parEdges M u z` and `parEdges M u x`!
  have hinc_R' : ∀ u ∈ R',
      M.incEdges u = parEdges M u z ∪ parEdges M u x ∧ Disjoint (parEdges M u z) (parEdges M u x) := by
    intro u hu
    refine ⟨?_, ?_⟩
    · ext e
      simp only [Multigraph.incEdges, parEdges, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · exact hR'_to_zx u hu e
      · rintro (h | h) <;> rw [h] <;> exact Sym2.mem_mk_left _ _
    · rw [Finset.disjoint_left]
      intro e h1 h2
      rw [mem_parEdges] at h1 h2
      have hseq := h1.symm.trans h2
      rcases Sym2.eq_iff.mp hseq with ⟨_, hzx'⟩ | ⟨huz, _⟩
      · exact hzx hzx'
      · exact ((hmem_R' u).mp hu).2.2 huz
  -- Define remaining parallel edge sets outside `D`:
  let Az : V → Finset E := fun u => parEdges M u z \ D
  let Ax : V → Finset E := fun u => parEdges M u x \ D
  let Pzx : Finset E := parEdges M z x \ D
  -- For every `u ∈ W \ {z, x}`, `u ∈ R'` and `2 ≤ (Az u).card + (Ax u).card`!
  have hW_R' : ∀ w ∈ W, w ≠ z → w ≠ x → w ∈ R' := by
    intro w hw hwz hwx
    rw [hmem_R']
    exact ⟨fun hwU => Finset.disjoint_left.mp hUW hwU hw, hwz, hwx⟩
  have hdeg_rem_W : ∀ w ∈ W, w ≠ z → w ≠ x → 2 ≤ (Az w).card + (Ax w).card := by
    intro w hw hwz hwx
    have hwR' := hW_R' w hw hwz hwx
    have ⟨hun, hdisj⟩ := hinc_R' w hwR'
    have h4 : 4 ≤ M.degree w := by rw [hW_def] at hw; exact (Finset.mem_filter.mp hw).2
    have hdisj' : Disjoint (Az w) (Ax w) :=
      hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
    have hsum : (Az w).card + (Ax w).card = (M.incEdges w \ D).card := by
      rw [← Finset.card_union_of_disjoint hdisj', ← Finset.union_sdiff_distrib, ← hun]
    have hsd := Finset.card_sdiff_add_card_inter (M.incEdges w) D
    have hinter : (M.incEdges w ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
    rw [M.card_incEdges w] at hsd
    omega
  -- Helper: given a finset `B ⊆ R'` (already handled vertices) and `F_core` disjoint from `D` and from
  -- all `Az w ∪ Ax w` for `w ∈ W \ ({z, x} ∪ B)` such that `F_core` touches only `{z, x} ∪ B`,
  -- we can extend `F_core` to ALL `w ∈ W \ ({z, x} ∪ B)` by picking 1 edge (if `w ∈ X`) or 2 edges (if `w ∉ X`)!
  -- Wait: we need `F_core` to connect `z` and `x` AND adjust parity of `z` (and hence `x`) AFTER picking for the rest!
  -- So pick for the rest `W_rest := W \ ({z, x} ∪ B)` FIRST, and THEN finish with `F_core`!
  have hpick_rest : ∀ (B : Finset V),
      ∃ F_rest : Finset E,
        Disjoint F_rest D ∧
        (∀ e ∈ F_rest, ∃ w ∈ (W \ ({z, x} ∪ B)), e ∈ Az w ∪ Ax w) ∧
        (∀ w ∈ (W \ ({z, x} ∪ B)), (F_rest.filter fun e => w ∈ M.ends e).card = if w ∈ X then 1 else 2) ∧
        (∀ u ∈ R', u ∉ (W \ ({z, x} ∪ B)) → (F_rest.filter fun e => u ∈ M.ends e) = ∅) ∧
        (∀ u ∈ U, (F_rest.filter fun e => u ∈ M.ends e) = ∅) := by
    intro B
    let W_rest := W \ ({z, x} ∪ B)
    have hch : ∀ w ∈ W_rest, ∃ Fw : Finset E,
        Fw ⊆ Az w ∪ Ax w ∧ Fw.card = if w ∈ X then 1 else 2 := by
      intro w hw
      have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).1
      have hwn : w ∉ ({z, x} : Finset V) ∪ B := (Finset.mem_sdiff.mp hw).2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
      have hwR' := hW_R' w hwW hwn.1.1 hwn.1.2
      have hdisj' : Disjoint (Az w) (Ax w) :=
        (hinc_R' w hwR').2.mono Finset.sdiff_subset Finset.sdiff_subset
      have hcard_un : (Az w ∪ Ax w).card = (Az w).card + (Ax w).card :=
        Finset.card_union_of_disjoint hdisj'
      have h2 := hdeg_rem_W w hwW hwn.1.1 hwn.1.2
      exact Finset.exists_subset_card_eq (by rw [hcard_un]; split_ifs <;> omega)
    let Fw : V → Finset E := fun w => if h : w ∈ W_rest then Classical.choose (hch w h) else ∅
    let F_rest := W_rest.biUnion Fw
    have hFw_sub : ∀ w ∈ W_rest, Fw w ⊆ Az w ∪ Ax w := fun w hw => by
      simp only [Fw, hw, ↓reduceDIte]; exact (Classical.choose_spec (hch w hw)).1
    have hFw_card : ∀ w ∈ W_rest, (Fw w).card = if w ∈ X then 1 else 2 := fun w hw => by
      simp only [Fw, hw, ↓reduceDIte]; exact (Classical.choose_spec (hch w hw)).2
    have hend_Fw : ∀ w ∈ W_rest, ∀ e ∈ Fw w, M.ends e = s(w, z) ∨ M.ends e = s(w, x) := by
      intro w hw e he
      rcases Finset.mem_union.mp (hFw_sub w hw he) with h | h
      · exact Or.inl (mem_parEdges.mp (Finset.mem_sdiff.mp h).1)
      · exact Or.inr (mem_parEdges.mp (Finset.mem_sdiff.mp h).1)
    refine ⟨F_rest, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro e he
      obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
      rcases Finset.mem_union.mp (hFw_sub w hw hew) with h | h <;> exact (Finset.mem_sdiff.mp h).2
    · intro e he
      obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
      exact ⟨w, hw, hFw_sub w hw hew⟩
    · intro w hw
      have hfilt : F_rest.filter (fun e => w ∈ M.ends e) = Fw w := by
        ext e; simp only [F_rest, Finset.mem_filter, Finset.mem_biUnion]
        have hwn := (Finset.mem_sdiff.mp hw).2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
        constructor
        · rintro ⟨⟨w', hw', hew'⟩, hwe⟩
          rcases hend_Fw w' hw' e hew' with h | h <;> rw [h, Sym2.mem_iff] at hwe
          · rcases hwe with rfl | rfl; exact hew'; exact absurd rfl hwn.1.1
          · rcases hwe with rfl | rfl; exact hew'; exact absurd rfl hwn.1.2
        · intro hew
          refine ⟨⟨w, hw, hew⟩, ?_⟩
          rcases hend_Fw w hw e hew with h | h <;> rw [h, Sym2.mem_iff] <;> exact Or.inl rfl
      rw [hfilt, hFw_card w hw]
    · intro u hu hun
      rw [Finset.filter_eq_empty_iff]; intro e he
      obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
      have huR := (hmem_R' u).mp hu
      rcases hend_Fw w hw e hew with h | h <;> rw [h, Sym2.mem_iff, not_or]
      · exact ⟨fun h => hun (h ▸ hw), huR.2.1⟩
      · exact ⟨fun h => hun (h ▸ hw), huR.2.2⟩
    · intro u hu
      rw [Finset.filter_eq_empty_iff]; intro e he
      obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
      have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).1
      have huw : u ≠ w := fun h => Finset.disjoint_left.mp hUW (h ▸ hu) hwW
      rcases hend_Fw w hw e hew with h | h <;> rw [h, Sym2.mem_iff, not_or]
      · exact ⟨huw, fun h => hzU (h ▸ hu)⟩
      · exact ⟨huw, fun h => hxU (h ▸ hu)⟩
  -- Now split into Case A (`x ∉ W`, i.e., `M.degree x = 3`) vs Case B (`x ∈ W`, i.e., `4 ≤ M.degree x`)!
  by_cases hxW : x ∈ W
  · -- **CASE B: `4 ≤ M.degree x` (both `z` and `x` are hubs in `W`!)**
    -- Prove the min-cut bound `2 ≤ Pzx.card + ∑ u ∈ R', min (Az u).card (Ax u).card`!
    have hmin_cut : 2 ≤ Pzx.card + ∑ u ∈ R', min (Az u).card (Ax u).card := by
      let A : Finset V := U ∪ {z} ∪ R'.filter (fun u => (Ax u).card < (Az u).card)
      have hcut_rem : (M.cutEdges A \ D).card = Pzx.card + ∑ u ∈ R', min (Az u).card (Ax u).card := by
        -- Every edge in `M.cutEdges A \ D` is EITHER in `Pzx`, OR in `Ax u` (if `u ∈ A ∩ R'`), OR in `Az u` (if `u ∈ R' \ A`)!
        let fU : V → Finset E := fun u => if (Ax u).card < (Az u).card then Ax u else Az u
        have hfU_card : ∀ u ∈ R', (fU u).card = min (Az u).card (Ax u).card := by
          intro u _; simp only [fU]; split_ifs with h <;> omega
        have hcut_eq : M.cutEdges A \ D = Pzx ∪ R'.biUnion fU := by
          ext e
          simp only [Finset.mem_sdiff, Multigraph.cutEdges, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_union, Finset.mem_biUnion]
          constructor
          · rintro ⟨⟨a, b, hab, haA, hbA⟩, heD⟩
            have ha_notU : a ∉ U := by
              intro haU
              have hz_in := hU_only_z a haU e (by rw [hab]; exact Sym2.mem_mk_left _ _)
              rw [hab, Sym2.mem_iff] at hz_in
              rcases hz_in with rfl | rfl
              · exact hzU haU
              · exact hbA (by simp [A])
            have hb_notU : b ∉ U := fun hbU => hbA (by simp [A, hbU])
            have hax : a ≠ x := fun h => by
              subst h; simp only [A, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at haA
              rcases haA with (h1 | h2) | ⟨h3, _⟩
              · exact hxU h1
              · exact hzx h2.symm
              · exact ((hmem_R' a).mp h3).2.2 rfl
            have hbz : b ≠ z := fun h => hbA (by simp [A, h])
            by_cases haz : a = z
            · subst haz
              by_cases hbx : b = x
              · subst hbx; left; exact Finset.mem_sdiff.mpr ⟨mem_parEdges.mpr hab, heD⟩
              · right
                have hbR' : b ∈ R' := (hmem_R' b).mpr ⟨hb_notU, hbz, hbx⟩
                have hnotlt : ¬ (Ax b).card < (Az b).card := fun hlt =>
                  hbA (by simp [A, hbR', hlt])
                refine ⟨b, hbR', ?_⟩
                simp only [fU, hnotlt, ↓reduceIte]
                exact Finset.mem_sdiff.mpr ⟨mem_parEdges.mpr (hab.trans Sym2.eq_swap), heD⟩
            · have haR' : a ∈ R' := (hmem_R' a).mpr ⟨ha_notU, haz, hax⟩
              have halt : (Ax a).card < (Az a).card := by
                simp only [A, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at haA
                rcases haA with (h1 | h2) | ⟨_, h3⟩
                · exact absurd h1 ha_notU
                · exact absurd h2 haz
                · exact h3
              rcases hR'_to_zx a haR' e (by rw [hab]; exact Sym2.mem_mk_left _ _) with h1 | h2
              · exfalso
                have hbz' : b = z := by
                  have := hab.symm.trans h1
                  rcases Sym2.eq_iff.mp this with ⟨_, rfl⟩ | ⟨h', _⟩
                  · rfl
                  · exact absurd h' haz
                exact hbz hbz'
              · right; refine ⟨a, haR', ?_⟩
                simp only [fU, halt, ↓reduceIte]
                exact Finset.mem_sdiff.mpr ⟨mem_parEdges.mpr h2, heD⟩
          · rintro (hp | ⟨u, huR', heu⟩)
            · obtain ⟨hpe, heD⟩ := Finset.mem_sdiff.mp hp
              refine ⟨⟨z, x, mem_parEdges.mp hpe, by simp [A], ?_⟩, heD⟩
              simp only [A, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, not_or]
              exact ⟨⟨hxU, hzx.symm⟩, fun h => ((hmem_R' x).mp h.1).2.2 rfl⟩
            · simp only [fU] at heu
              split_ifs at heu with hlt
              · obtain ⟨hpe, heD⟩ := Finset.mem_sdiff.mp heu
                refine ⟨⟨u, x, mem_parEdges.mp hpe, by simp [A, huR', hlt], ?_⟩, heD⟩
                simp only [A, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, not_or]
                exact ⟨⟨hxU, hzx.symm⟩, fun h => ((hmem_R' x).mp h.1).2.2 rfl⟩
              · obtain ⟨hpe, heD⟩ := Finset.mem_sdiff.mp heu
                refine ⟨⟨z, u, (mem_parEdges.mp hpe).trans Sym2.eq_swap, by simp [A], ?_⟩, heD⟩
                simp only [A, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, not_or]
                have hu := (hmem_R' u).mp huR'
                exact ⟨⟨hu.1, hu.2.1⟩, fun h => hlt h.2⟩
        -- All pieces `Pzx` and `fU u` (`u ∈ R'`) are pairwise disjoint!
        have hdisj_P : Disjoint Pzx (R'.biUnion fU) := by
          rw [Finset.disjoint_left]; intro e he1 he2
          obtain ⟨u, huR', heu⟩ := Finset.mem_biUnion.mp he2
          have hzx_e := mem_parEdges.mp (Finset.mem_sdiff.mp he1).1
          have hu := (hmem_R' u).mp huR'
          have hmem_u : u ∈ M.ends e := by
            simp only [fU] at heu; split_ifs at heu <;>
            · rw [mem_parEdges.mp (Finset.mem_sdiff.mp heu).1]; exact Sym2.mem_mk_left _ _
          rw [hzx_e, Sym2.mem_iff] at hmem_u
          rcases hmem_u with rfl | rfl; exact hu.2.1 rfl; exact hu.2.2 rfl
        have hpw_fU : Set.PairwiseDisjoint (R' : Set V) fU := by
          intro u₁ hu₁ u₂ hu₂ hne
          rw [Function.onFun, Finset.disjoint_left]; intro e he1 he2
          have h1 : u₁ ∈ M.ends e := by
            simp only [fU] at he1; split_ifs at he1 <;>
            · rw [mem_parEdges.mp (Finset.mem_sdiff.mp he1).1]; exact Sym2.mem_mk_left _ _
          have h2 : M.ends e = s(u₂, x) ∨ M.ends e = s(u₂, z) := by
            simp only [fU] at he2; split_ifs at he2
            · exact Or.inl (mem_parEdges.mp (Finset.mem_sdiff.mp he2).1)
            · exact Or.inr (mem_parEdges.mp (Finset.mem_sdiff.mp he2).1)
          have hu1 := (hmem_R' u₁).mp hu₁
          rcases h2 with h2 | h2 <;> rw [h2, Sym2.mem_iff] at h1
          · rcases h1 with rfl | rfl; exact hne rfl; exact hu1.2.2 rfl
          · rcases h1 with rfl | rfl; exact hne rfl; exact hu1.2.1 rfl
        rw [hcut_eq, Finset.card_union_of_disjoint hdisj_P, Finset.card_biUnion hpw_fU]
        congr 1; exact Finset.sum_congr rfl hfU_card
      -- Now prove `4 ≤ (M.cutEdges A).card`!
      have hcut4 : 4 ≤ (M.cutEdges A).card := by
        by_cases hind : (M.inducedEdges A).Nonempty
        · by_cases hout : (M.outsideEdges A).Nonempty
          · exact le_trans (by omega) (hEss5.2 A hind hout)
          · -- `outsideEdges A = ∅`: every edge incident to `x` (`x ∉ A`) MUST cross `A`!
            have hx_nA : x ∉ A := by
              simp only [A, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, not_or]
              exact ⟨⟨hxU, hzx.symm⟩, fun h => ((hmem_R' x).mp h.1).2.2 rfl⟩
            have hsub : M.incEdges x ⊆ M.cutEdges A := by
              intro e he
              simp only [Multigraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
              induction h : M.ends e using Sym2.ind with
              | _ a b =>
                have hex_w : ∃ w, M.ends e = s(w, x) := by
                  rw [h, Sym2.mem_iff] at he
                  rcases he with rfl | rfl
                  · exact ⟨b, h.trans Sym2.eq_swap⟩
                  · exact ⟨a, h⟩
                obtain ⟨w, hwe⟩ := hex_w
                have hwA : w ∈ A := by
                  by_contra hwnA
                  apply Finset.not_nonempty_iff_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hout)
                  refine ⟨e, ?_⟩
                  simp only [Multigraph.outsideEdges, Finset.mem_filter, Finset.mem_univ, true_and,
                    hwe, Sym2.mem_iff]
                  rintro t (rfl | rfl); exact hwnA; exact hx_nA
                simp only [Multigraph.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨w, x, hwe, hwA, hx_nA⟩
            have h4x : 4 ≤ M.degree x := by rw [hW_def] at hxW; exact (Finset.mem_filter.mp hxW).2
            rw [← M.card_incEdges x] at h4x
            exact h4x.trans (Finset.card_le_card hsub)
        · -- `inducedEdges A = ∅`: every edge in `M.incEdges z \ M.inducedEdges (U ∪ {z})` crosses `A`!
          have hzA : z ∈ A := by simp [A]
          have hsub : M.incEdges z \ M.inducedEdges (U ∪ {z}) ⊆ M.cutEdges A := by
            intro e he
            have hz_in : z ∈ M.ends e := mem_incEdges.mp (Finset.mem_sdiff.mp he).1
            obtain ⟨w, hwe, _⟩ := exists_other_end hL hz_in
            have hwnA : w ∉ A := by
              intro hwA
              apply hind
              exact ⟨e, mem_inducedEdges.mpr fun t ht => by
                rw [hwe, Sym2.mem_iff] at ht; rcases ht with rfl | rfl; exact hzA; exact hwA⟩
            exact mem_cutEdges.mpr ⟨z, w, hwe, hzA, hwnA⟩
          exact le_trans (by omega) (hdeg_z_out.trans (Finset.card_le_card hsub))
      have hsd := Finset.card_sdiff_add_card_inter (M.cutEdges A) D
      have hinter : (M.cutEdges A ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
      omega
    -- **Helper to finish Case B once we have `B ⊆ R'` and a core edge set `F_core` with:**
    -- 1. `F_core` disjoint from `D`, touching only `{z, x} ∪ B`,
    -- 2. `F_core` connects `z` and `x` and every `u ∈ B` touched by `F_core` (plus all `u ∈ B ∩ W`),
    -- 3. `F_core` can be chosen in TWO variants `F_core₀, F_core₁` with OPPOSITE parity at `z`
    --    while having the EXACT required parity on every `u ∈ B`!
    have hfinish_B : ∀ (B : Finset V) (hBR' : B ⊆ R'),
        (∀ targetOdd : Prop, ∃ F_core : Finset E,
          Disjoint F_core D ∧
          (∀ e ∈ F_core, ∀ v ∈ M.ends e, v = z ∨ v = x ∨ v ∈ B) ∧
          (∀ e ∈ F_core, ∀ w ∈ W \ ({z, x} ∪ B), w ∉ M.ends e) ∧
          (∀ u ∈ B, (Odd (M.subDegree F_core u) ↔ u ∈ X)) ∧
          (Odd (M.subDegree F_core z) ↔ targetOdd) ∧
          (∀ u ∈ ({z, x} ∪ B.filter (fun u => u ∈ W ∨ ∃ e ∈ F_core, u ∈ M.ends e)),
           ∀ v ∈ ({z, x} ∪ B.filter (fun u => u ∈ W ∨ ∃ e ∈ F_core, u ∈ M.ends e)),
             Relation.ReflTransGen
               (fun a b : V => a ∈ ({z, x} ∪ B.filter (fun u => u ∈ W ∨ ∃ e ∈ F_core, u ∈ M.ends e)) ∧
                 b ∈ ({z, x} ∪ B.filter (fun u => u ∈ W ∨ ∃ e ∈ F_core, u ∈ M.ends e)) ∧
                 ∃ e ∈ F_core, M.ends e = s(a, b)) u v)) →
        ∃ (S : Finset V) (F : Finset E), Disjoint F D ∧ M.IsConnectedXJoin X W S F := by
      intro B hBR' hcore
      obtain ⟨F_rest, hFr_D, hFr_sub, hFr_deg, hFr_R', hFr_U⟩ := hpick_rest B
      -- Pick `F_core` with `targetOdd := (z ∈ X ↔ ¬ Odd (M.subDegree F_rest z))`!
      obtain ⟨F_core, hFc_D, hFc_verts, hFc_not_rest, hFc_B, hFc_z, hFc_conn⟩ :=
        hcore (z ∈ X ↔ ¬ Odd (M.subDegree F_rest z))
      have hdisj_cr : Disjoint F_core F_rest := by
        rw [Finset.disjoint_left]; intro e hec her
        obtain ⟨w, hw, hew⟩ := hFr_sub e her
        have hwm : w ∈ M.ends e := by
          rcases Finset.mem_union.mp hew with h | h <;>
          · rw [mem_parEdges.mp (Finset.mem_sdiff.mp h).1]; exact Sym2.mem_mk_left _ _
        exact hFc_not_rest e hec w hw hwm
      let F := F_core ∪ F_rest
      let Sc := {z, x} ∪ B.filter (fun u => u ∈ W ∨ ∃ e ∈ F_core, u ∈ M.ends e)
      let S := Sc ∪ (W \ ({z, x} ∪ B))
      refine ⟨S, F, Finset.disjoint_union_left.mpr ⟨hFc_D, hFr_D⟩, ?_,
        ⟨z, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))⟩, ?_, ?_, ?_⟩
      · intro w hw
        by_cases h1 : w = z ∨ w = x
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h1]))
        · push Not at h1
          by_cases h2 : w ∈ B
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, Or.inl hw⟩))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, by simp [h1.1, h1.2, h2]⟩)
      · intro e he v hv
        rcases Finset.mem_union.mp he with hec | her
        · rcases hFc_verts e hec v hv with rfl | rfl | hvB
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvB, Or.inr ⟨e, hec, hv⟩⟩))
        · obtain ⟨w, hw, hew⟩ := hFr_sub e her
          have hpe : M.ends e = s(w, z) ∨ M.ends e = s(w, x) := by
            rcases Finset.mem_union.mp hew with h | h
            · exact Or.inl (mem_parEdges.mp (Finset.mem_sdiff.mp h).1)
            · exact Or.inr (mem_parEdges.mp (Finset.mem_sdiff.mp h).1)
          rcases hpe with h | h <;> rw [h, Sym2.mem_iff] at hv
          · rcases hv with rfl | rfl
            · exact Finset.mem_union_right _ hw
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          · rcases hv with rfl | rfl
            · exact Finset.mem_union_right _ hw
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · -- Connectivity of `(S, F)`: every `u ∈ S` reaches `z`!
        have hSc_S : Sc ⊆ S := Finset.subset_union_left
        have hF_c : F_core ⊆ F := Finset.subset_union_left
        have hSc_reach : ∀ u ∈ Sc, ∀ v ∈ Sc,
            Relation.ReflTransGen (fun a b : V => a ∈ S ∧ b ∈ S ∧ ∃ e ∈ F, M.ends e = s(a, b)) u v := by
          intro u hu v hv
          have hp := hFc_conn u hu v hv
          clear hv
          induction hp with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hs ih =>
            obtain ⟨e, hec, hEq⟩ := hs.2.2
            exact ih.tail ⟨hSc_S hs.1, hSc_S hs.2.1, e, hF_c hec, hEq⟩
        have hzSc : z ∈ Sc := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        have hxSc : x ∈ Sc := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hto_z : ∀ u ∈ S,
            Relation.ReflTransGen (fun a b : V => a ∈ S ∧ b ∈ S ∧ ∃ e ∈ F, M.ends e = s(a, b)) u z := by
          intro u hu
          rcases Finset.mem_union.mp hu with huSc | huR
          · exact hSc_reach u huSc z hzSc
          · have hpos : 0 < (F_rest.filter fun e => u ∈ M.ends e).card := by
              rw [hFr_deg u huR]; split_ifs <;> omega
            obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
            obtain ⟨her, hue⟩ := Finset.mem_filter.mp he
            obtain ⟨w, hw, hew⟩ := hFr_sub e her
            have hpe : M.ends e = s(w, z) ∨ M.ends e = s(w, x) := by
              rcases Finset.mem_union.mp hew with h | h
              · exact Or.inl (mem_parEdges.mp (Finset.mem_sdiff.mp h).1)
              · exact Or.inr (mem_parEdges.mp (Finset.mem_sdiff.mp h).1)
            have hu_nzx : u ≠ z ∧ u ≠ x := by
              have h := (Finset.mem_sdiff.mp huR).2
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
              exact h.1
            rcases hpe with h | h
            · have huw : u = w := by
                rw [h, Sym2.mem_iff] at hue
                rcases hue with rfl | rfl; rfl; exact absurd rfl hu_nzx.1
              subst huw
              exact Relation.ReflTransGen.single ⟨hu, hSc_S hzSc, e, Finset.mem_union_right _ her, h⟩
            · have huw : u = w := by
                rw [h, Sym2.mem_iff] at hue
                rcases hue with rfl | rfl; rfl; exact absurd rfl hu_nzx.2
              subst huw
              exact (Relation.ReflTransGen.single ⟨hu, hSc_S hxSc, e, Finset.mem_union_right _ her, h⟩).trans
                (hSc_reach x hxSc z hzSc)
        have hsym : ∀ {a b : V},
            Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y)) a b →
            Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y)) b a := by
          intro a b h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hs ih =>
            exact Relation.ReflTransGen.head ⟨hs.2.1, hs.1, by
              obtain ⟨e, he, hEq⟩ := hs.2.2; exact ⟨e, he, hEq.trans Sym2.eq_swap⟩⟩ ih
        intro u hu v hv
        exact (hto_z u hu).trans (hsym (hto_z v hv))
      · -- Parity: check every `v ≠ x`, then deduce `v = x` by handshaking!
        have hdeg_split : ∀ v : V, M.subDegree F v = M.subDegree F_core v + M.subDegree F_rest v := by
          intro v
          simp only [Multigraph.subDegree_eq_card_filter, F, Finset.filter_union]
          exact Finset.card_union_of_disjoint (hdisj_cr.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hother : ∀ v : V, v ≠ x → (Odd (M.subDegree F v) ↔ v ∈ X) := by
          intro v hvx
          rw [hdeg_split v, Nat.odd_add]
          by_cases hvz : v = z
          · subst hvz
            rw [hFc_z, ← Nat.not_odd_iff_even]
            tauto
          · by_cases hvU : v ∈ U
            · have h1 : M.subDegree F_core v = 0 := by
                rw [Multigraph.subDegree_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro e he; obtain ⟨hec, hve⟩ := Finset.mem_filter.mp he
                rcases hFc_verts e hec v hve with rfl | rfl | hvB
                · exact hzU hvU
                · exact hxU hvU
                · exact ((hmem_R' v).mp (hBR' hvB)).1 hvU
              have h2 : M.subDegree F_rest v = 0 := by
                rw [Multigraph.subDegree_eq_card_filter, hFr_U v hvU]; rfl
              have hnin : v ∉ X := fun h => Finset.disjoint_left.mp hUW hvU (hXW h)
              rw [h1, h2]; simp [hnin]
            · have hvR' : v ∈ R' := (hmem_R' v).mpr ⟨hvU, hvz, hvx⟩
              by_cases hvB : v ∈ B
              · have h2 : M.subDegree F_rest v = 0 := by
                  rw [Multigraph.subDegree_eq_card_filter, hFr_R' v hvR' (by simp [hvB])]; rfl
                rw [h2, hFc_B v hvB]; simp
              · have h1 : M.subDegree F_core v = 0 := by
                  rw [Multigraph.subDegree_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro e he; obtain ⟨hec, hve⟩ := Finset.mem_filter.mp he
                  rcases hFc_verts e hec v hve with rfl | rfl | hvB'
                  · exact hvz rfl
                  · exact hvx rfl
                  · exact hvB hvB'
                rw [h1]
                by_cases hvW : v ∈ W
                · have hv_rest : v ∈ W \ ({z, x} ∪ B) :=
                    Finset.mem_sdiff.mpr ⟨hvW, by simp [hvz, hvx, hvB]⟩
                  rw [Multigraph.subDegree_eq_card_filter, hFr_deg v hv_rest]
                  by_cases hvX : v ∈ X <;> simp [hvX]
                · have h2 : M.subDegree F_rest v = 0 := by
                    rw [Multigraph.subDegree_eq_card_filter, hFr_R' v hvR' (by simp [hvW])]; rfl
                  rw [h2]; simp; exact fun h => hvW (hXW h)
        intro v
        by_cases hvx : v = x
        · subst hvx; exact odd_subDegree_at_last_of_handshaking hL F X hEvenX v hother
        · exact hother v hvx
    -- Now dispatch Subcases B1 (`2 ≤ Pzx.card`), B2 (`Pzx.card = 1`), B3a (`∃ u₀, 2 ≤ min`), B3b (`∃ u₁ ≠ u₂, 1 ≤ min`)!
    -- Helper: picking `k` edges from a finset `P ⊆ parEdges M a b \ D` gives exact subDegree `k` at `a, b` and `0` elsewhere!
    have hpar_subDeg : ∀ {a b : V} (hab : a ≠ b) {F0 : Finset E},
        (∀ e ∈ F0, M.ends e = s(a, b)) →
        (∀ v : V, M.subDegree F0 v = if v = a ∨ v = b then F0.card else 0) := by
      intro a b hab F0 hF0 v
      rw [Multigraph.subDegree_eq_card_filter]
      split_ifs with hv
      · rw [Finset.filter_eq_self.mpr (fun e he => by rw [hF0 e he, Sym2.mem_iff]; exact hv)]
      · rw [Finset.filter_eq_empty_iff.mpr (fun e he => by rw [hF0 e he, Sym2.mem_iff]; exact hv)]; rfl
    by_cases hB1 : 2 ≤ Pzx.card
    · -- **Subcase B1:** `2 ≤ Pzx.card`, `B = ∅`! Pick 1 `zx`-edge (if `targetOdd`) or 2 `zx`-edges (if `¬ targetOdd`)!
      refine hfinish_B ∅ (Finset.empty_subset _) fun targetOdd => ?_
      obtain ⟨Fc, hFc_sub, hFc_card⟩ :=
        Finset.exists_subset_card_eq (s := Pzx) (n := if targetOdd then 1 else 2) (by split_ifs <;> omega)
      have hFc_ends : ∀ e ∈ Fc, M.ends e = s(z, x) := fun e he => mem_parEdges.mp (Finset.mem_sdiff.mp (hFc_sub he)).1
      refine ⟨Fc, ?_, ?_, ?_, by simp, ?_, ?_⟩
      · rw [Finset.disjoint_left]; intro e he; exact (Finset.mem_sdiff.mp (hFc_sub he)).2
      · intro e he v hv; rw [hFc_ends e he, Sym2.mem_iff] at hv; tauto
      · intro e he w hw hwm
        have hwn := (Finset.mem_sdiff.mp hw).2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
        rw [hFc_ends e he, Sym2.mem_iff] at hwm
        rcases hwm with rfl | rfl; exact hwn.1.1 rfl; exact hwn.1.2 rfl
      · rw [hpar_subDeg hzx hFc_ends z]; simp only [true_or, ↓reduceIte, hFc_card]
        by_cases ht : targetOdd <;> simp [ht]
      · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by rw [hFc_card]; split_ifs <;> omega : 0 < Fc.card)
        intro u hu v hv
        simp only [Finset.filter_empty, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton] at hu hv
        have hzS : z ∈ ({z, x} : Finset V) ∪ ∅ := by simp
        have hxS : x ∈ ({z, x} : Finset V) ∪ ∅ := by simp
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨by simp, by simp, e₀, he₀, hFc_ends e₀ he₀⟩
        · exact Relation.ReflTransGen.single ⟨by simp, by simp, e₀, he₀,
            (hFc_ends e₀ he₀).trans Sym2.eq_swap⟩
        · exact Relation.ReflTransGen.refl
    · -- `Pzx.card ≤ 1`!
      by_cases hB2 : Pzx.card = 1
      · -- **Subcase B2:** `Pzx.card = 1`, so `∃ u₀ ∈ R'` with `1 ≤ min (Az u₀).card (Ax u₀).card`!
        have hsum_pos : 1 ≤ ∑ u ∈ R', min (Az u).card (Ax u).card := by omega
        have hex_u0 : ∃ u₀ ∈ R', 1 ≤ (Az u₀).card ∧ 1 ≤ (Ax u₀).card := by
          by_contra hall
          push Not at hall
          have h0 : ∑ u ∈ R', min (Az u).card (Ax u).card = 0 :=
            Finset.sum_eq_zero fun u hu => by
              by_cases ha : 1 ≤ (Az u).card
              · have := hall u hu ha; omega
              · omega
          omega
        obtain ⟨u₀, hu0R', ha0, hb0⟩ := hex_u0
        have hu0 := (hmem_R' u₀).mp hu0R'
        obtain ⟨ezx, hezx⟩ := Finset.card_pos.mp (by omega : 0 < Pzx.card)
        obtain ⟨euz, heuz⟩ := Finset.card_pos.mp (by omega : 0 < (Az u₀).card)
        obtain ⟨eux, heux⟩ := Finset.card_pos.mp (by omega : 0 < (Ax u₀).card)
        have hezx_e := mem_parEdges.mp (Finset.mem_sdiff.mp hezx).1
        have heuz_e := mem_parEdges.mp (Finset.mem_sdiff.mp heuz).1
        have heux_e := mem_parEdges.mp (Finset.mem_sdiff.mp heux).1
        have hne_z_uz : ezx ≠ euz := fun h => by
          rw [h, heuz_e] at hezx_e
          rcases Sym2.eq_iff.mp hezx_e with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu0.2.1 h1
          · exact hu0.2.2 h1
        have hne_z_ux : ezx ≠ eux := fun h => by
          rw [h, heux_e] at hezx_e
          rcases Sym2.eq_iff.mp hezx_e with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu0.2.1 h1
          · exact hu0.2.2 h1
        have hne_uz_ux : euz ≠ eux := fun h => by
          rw [h, heux_e] at heuz_e
          rcases Sym2.eq_iff.mp heuz_e with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hzx h2.symm
          · exact hu0.2.2 h2.symm
        -- Build `F_core` with `B = {u₀}`!
        refine hfinish_B {u₀} (Finset.singleton_subset_iff.mpr hu0R') fun targetOdd => ?_
        -- Helper: for any subset `Fc ⊆ {ezx, euz, eux}` or `Fc = {ezx, euz, euz'}` / `{ezx, eux, eux'}`:
        -- Actually check the 3 cases on `u₀`:
        -- (i) `u₀ ∈ X`: choose `{ezx, euz}` (deg_z = 2 even, deg_u0 = 1 odd) vs `{ezx, eux}` (deg_z = 1 odd, deg_u0 = 1 odd)!
        -- (ii) `u₀ ∉ X`: choose `{euz, eux}` (deg_z = 1 odd, deg_u0 = 2 even, connects z-u0-x!)
        --                vs `{ezx, euz, eux}` (deg_z = 2 even, deg_u0 = 2 even, connects z-u0-x!)!
        -- WAIT A SECOND!! LOOK HOW INSANELY SIMPLE (ii) IS: `{euz, eux}` vs `{ezx, euz, eux}` WORKS
        -- REGARDLESS OF WHETHER `u₀ ∈ W` OR `u₀ ∉ W`, AND NEEDS ONLY `a(u₀) ≥ 1, b(u₀) ≥ 1, p' ≥ 1`!!
        by_cases hu0X : u₀ ∈ X
        · -- Choose `{ezx, eux}` if `targetOdd`, else `{ezx, euz}`!
          let Fc : Finset E := if targetOdd then {ezx, eux} else {ezx, euz}
          have hFc_D : Disjoint Fc D := by
            rw [Finset.disjoint_left]; intro e he
            dsimp only [Fc] at he; split_ifs at he <;>
            · simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · exact (Finset.mem_sdiff.mp hezx).2
              · first | exact (Finset.mem_sdiff.mp heux).2 | exact (Finset.mem_sdiff.mp heuz).2
          have hFc_v : ∀ e ∈ Fc, ∀ v ∈ M.ends e, v = z ∨ v = x ∨ v ∈ ({u₀} : Finset V) := by
            intro e he v hv
            dsimp only [Fc] at he; split_ifs at he <;>
            · simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · rw [hezx_e, Sym2.mem_iff] at hv; tauto
              · first
                | (rw [heux_e, Sym2.mem_iff] at hv; simp only [Finset.mem_singleton]; tauto)
                | (rw [heuz_e, Sym2.mem_iff] at hv; simp only [Finset.mem_singleton]; tauto)
          refine ⟨Fc, hFc_D, hFc_v, ?_, ?_, ?_, ?_⟩
          · intro e he w hw hwm
            have hwn := (Finset.mem_sdiff.mp hw).2
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
            rcases hFc_v e he w hwm with rfl | rfl | hw0
            · exact hwn.1.1 rfl
            · exact hwn.1.2 rfl
            · rw [Finset.mem_singleton] at hw0; exact hwn.2 hw0
          · intro u hu; rw [Finset.mem_singleton] at hu; rw [hu]
            rw [Multigraph.subDegree_eq_card_filter]
            have h1 : u₀ ∉ M.ends ezx := by rw [hezx_e, Sym2.mem_iff, not_or]; exact ⟨hu0.2.1, hu0.2.2⟩
            have h2 : u₀ ∈ M.ends eux := by rw [heux_e]; exact Sym2.mem_mk_left _ _
            have h3 : u₀ ∈ M.ends euz := by rw [heuz_e]; exact Sym2.mem_mk_left _ _
            dsimp only [Fc]; split_ifs
            · simp only [Finset.filter_insert, Finset.filter_singleton, h1, h2, ↓reduceIte,
                Finset.card_singleton, hu0X, iff_true]; exact ⟨0, rfl⟩
            · simp only [Finset.filter_insert, Finset.filter_singleton, h1, h3, ↓reduceIte,
                Finset.card_singleton, hu0X, iff_true]; exact ⟨0, rfl⟩
          · rw [Multigraph.subDegree_eq_card_filter]
            have h1 : z ∈ M.ends ezx := by rw [hezx_e]; exact Sym2.mem_mk_left _ _
            have h2 : z ∉ M.ends eux := by rw [heux_e, Sym2.mem_iff, not_or]; exact ⟨hu0.2.1.symm, hzx⟩
            have h3 : z ∈ M.ends euz := by rw [heuz_e]; exact Sym2.mem_mk_right _ _
            dsimp only [Fc]; by_cases ht : targetOdd
            · simp only [ht, ↓reduceIte, Finset.filter_insert, Finset.filter_singleton, h1, h2,
                iff_true]; exact ⟨0, rfl⟩
            · simp only [ht, ↓reduceIte, Finset.filter_insert, Finset.filter_singleton, h1, h3,
                Finset.card_pair hne_z_uz, iff_false]; decide
          · -- Connectivity of `{z, x, u₀}` via `{ezx, eux}` or `{ezx, euz}`:
            intro u hu v hv
            set Sc := ({z, x} : Finset V) ∪ ({u₀} : Finset V).filter (fun u => u ∈ W ∨ ∃ e ∈ Fc, u ∈ M.ends e)
            have hzSc : z ∈ Sc := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            have hxSc : x ∈ Sc := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hu0Sc : u₀ ∈ Sc :=
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, Or.inl (hXW hu0X)⟩)
            have hezx_Fc : ezx ∈ Fc := by
              dsimp only [Fc]; split_ifs <;> exact Finset.mem_insert_self _ _
            have hstep_zx : Relation.ReflTransGen
                (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) z x :=
              Relation.ReflTransGen.single ⟨hzSc, hxSc, ezx, hezx_Fc, hezx_e⟩
            have hstep_xz : Relation.ReflTransGen
                (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) x z :=
              Relation.ReflTransGen.single ⟨hxSc, hzSc, ezx, hezx_Fc, hezx_e.trans Sym2.eq_swap⟩
            have hu0_to_z : Relation.ReflTransGen
                (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) u₀ z := by
              by_cases ht : targetOdd
              · have heux_Fc : eux ∈ Fc := by
                  simp only [Fc, ht, ↓reduceIte]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                exact (Relation.ReflTransGen.single ⟨hu0Sc, hxSc, eux, heux_Fc, heux_e⟩).trans hstep_xz
              · have heuz_Fc : euz ∈ Fc := by
                  simp only [Fc, ht, ↓reduceIte]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                exact Relation.ReflTransGen.single ⟨hu0Sc, hzSc, euz, heuz_Fc, heuz_e⟩
            have hz_to_u0 : Relation.ReflTransGen
                (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) z u₀ := by
              by_cases ht : targetOdd
              · have heux_Fc : eux ∈ Fc := by
                  simp only [Fc, ht, ↓reduceIte]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                exact hstep_zx.trans (Relation.ReflTransGen.single ⟨hxSc, hu0Sc, eux, heux_Fc, heux_e.trans Sym2.eq_swap⟩)
              · have heuz_Fc : euz ∈ Fc := by
                  simp only [Fc, ht, ↓reduceIte]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                exact Relation.ReflTransGen.single ⟨hzSc, hu0Sc, euz, heuz_Fc, heuz_e.trans Sym2.eq_swap⟩
            have hu' : u = z ∨ u = x ∨ u = u₀ := by
              simp only [Sc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hu
              rcases hu with (h | h) | ⟨h, _⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            have hv' : v = z ∨ v = x ∨ v = u₀ := by
              simp only [Sc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hv
              rcases hv with (h | h) | ⟨h, _⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            have hu_z : Relation.ReflTransGen (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) u z := by
              rcases hu' with rfl | rfl | rfl
              · exact Relation.ReflTransGen.refl
              · exact hstep_xz
              · exact hu0_to_z
            have hz_v : Relation.ReflTransGen (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) z v := by
              rcases hv' with rfl | rfl | rfl
              · exact Relation.ReflTransGen.refl
              · exact hstep_zx
              · exact hz_to_u0
            exact hu_z.trans hz_v
        · -- `u₀ ∉ X`: choose `{euz, eux}` if `targetOdd`, else `{ezx, euz, eux}`!
          let Fc : Finset E := if targetOdd then {euz, eux} else {ezx, euz, eux}
          have hFc_D : Disjoint Fc D := by
            rw [Finset.disjoint_left]; intro e he
            dsimp only [Fc] at he; split_ifs at he
            · simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · exact (Finset.mem_sdiff.mp heuz).2
              · exact (Finset.mem_sdiff.mp heux).2
            · simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl
              · exact (Finset.mem_sdiff.mp hezx).2
              · exact (Finset.mem_sdiff.mp heuz).2
              · exact (Finset.mem_sdiff.mp heux).2
          have hFc_v : ∀ e ∈ Fc, ∀ v ∈ M.ends e, v = z ∨ v = x ∨ v ∈ ({u₀} : Finset V) := by
            intro e he v hv
            dsimp only [Fc] at he; split_ifs at he
            · simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl
              · rw [heuz_e, Sym2.mem_iff] at hv; simp only [Finset.mem_singleton]; tauto
              · rw [heux_e, Sym2.mem_iff] at hv; simp only [Finset.mem_singleton]; tauto
            · simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl
              · rw [hezx_e, Sym2.mem_iff] at hv; tauto
              · rw [heuz_e, Sym2.mem_iff] at hv; simp only [Finset.mem_singleton]; tauto
              · rw [heux_e, Sym2.mem_iff] at hv; simp only [Finset.mem_singleton]; tauto
          refine ⟨Fc, hFc_D, hFc_v, ?_, ?_, ?_, ?_⟩
          · intro e he w hw hwm
            have hwn := (Finset.mem_sdiff.mp hw).2
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
            rcases hFc_v e he w hwm with rfl | rfl | hw0
            · exact hwn.1.1 rfl
            · exact hwn.1.2 rfl
            · rw [Finset.mem_singleton] at hw0; exact hwn.2 hw0
          · intro u hu; rw [Finset.mem_singleton] at hu; rw [hu]
            rw [Multigraph.subDegree_eq_card_filter]
            have h1 : u₀ ∉ M.ends ezx := by rw [hezx_e, Sym2.mem_iff, not_or]; exact ⟨hu0.2.1, hu0.2.2⟩
            have h2 : u₀ ∈ M.ends eux := by rw [heux_e]; exact Sym2.mem_mk_left _ _
            have h3 : u₀ ∈ M.ends euz := by rw [heuz_e]; exact Sym2.mem_mk_left _ _
            dsimp only [Fc]; split_ifs
            · simp only [Finset.filter_insert, Finset.filter_singleton, h2, h3, ↓reduceIte,
                Finset.card_pair hne_uz_ux, hu0X, iff_false]; decide
            · simp only [Finset.filter_insert, Finset.filter_singleton, h1, h2, h3, ↓reduceIte,
                Finset.card_pair hne_uz_ux, hu0X, iff_false]; decide
          · rw [Multigraph.subDegree_eq_card_filter]
            have h1 : z ∈ M.ends ezx := by rw [hezx_e]; exact Sym2.mem_mk_left _ _
            have h2 : z ∉ M.ends eux := by rw [heux_e, Sym2.mem_iff, not_or]; exact ⟨hu0.2.1.symm, hzx⟩
            have h3 : z ∈ M.ends euz := by rw [heuz_e]; exact Sym2.mem_mk_right _ _
            dsimp only [Fc]; by_cases ht : targetOdd
            · simp only [ht, ↓reduceIte, Finset.filter_insert, Finset.filter_singleton, h2, h3,
                iff_true]; exact ⟨0, rfl⟩
            · simp only [ht, ↓reduceIte, Finset.filter_insert, Finset.filter_singleton, h1, h2, h3,
                iff_false]
              rw [Finset.card_insert_of_notMem (by simp [hne_z_uz]),
                show (insert euz ∅ : Finset E).card = 1 from Finset.card_singleton euz]; decide
          · -- Connectivity: `euz` and `eux` are ALWAYS in `Fc`, connecting `z — u₀ — x`!
            intro u hu v hv
            set Sc := ({z, x} : Finset V) ∪ ({u₀} : Finset V).filter (fun u => u ∈ W ∨ ∃ e ∈ Fc, u ∈ M.ends e)
            have heuz_in : euz ∈ Fc := by
              dsimp only [Fc]; split_ifs
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have heux_in : eux ∈ Fc := by
              dsimp only [Fc]; split_ifs
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hzSc : z ∈ Sc := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            have hxSc : x ∈ Sc := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hu0Sc : u₀ ∈ Sc :=
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,
                Or.inr ⟨euz, heuz_in, by rw [heuz_e]; exact Sym2.mem_mk_left _ _⟩⟩)
            have h_u0_z := Relation.ReflTransGen.single (r := fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b))
              ⟨hu0Sc, hzSc, euz, heuz_in, heuz_e⟩
            have h_z_u0 := Relation.ReflTransGen.single (r := fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b))
              ⟨hzSc, hu0Sc, euz, heuz_in, heuz_e.trans Sym2.eq_swap⟩
            have h_u0_x := Relation.ReflTransGen.single (r := fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b))
              ⟨hu0Sc, hxSc, eux, heux_in, heux_e⟩
            have h_x_u0 := Relation.ReflTransGen.single (r := fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b))
              ⟨hxSc, hu0Sc, eux, heux_in, heux_e.trans Sym2.eq_swap⟩
            have hu' : u = z ∨ u = x ∨ u = u₀ := by
              simp only [Sc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hu
              rcases hu with (h | h) | ⟨h, _⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            have hv' : v = z ∨ v = x ∨ v = u₀ := by
              simp only [Sc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hv
              rcases hv with (h | h) | ⟨h, _⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            have hu_u0 : Relation.ReflTransGen (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) u u₀ := by
              rcases hu' with rfl | rfl | rfl
              · exact h_z_u0
              · exact h_x_u0
              · exact Relation.ReflTransGen.refl
            have hu0_v : Relation.ReflTransGen (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) u₀ v := by
              rcases hv' with rfl | rfl | rfl
              · exact h_u0_z
              · exact h_u0_x
              · exact Relation.ReflTransGen.refl
            exact hu_u0.trans hu0_v
      · -- **Subcase B3:** `Pzx.card = 0`!
        -- Notice `2 ≤ (parEdges M z x).card` AND `Pzx = parEdges M z x \ D = ∅` AND `D.card ≤ 2`
        -- IMPLIES **`D ⊆ parEdges M z x`!!**
        -- WHOA!! STOP AND ADMIRE THAT!!
        -- If `Pzx.card = 0`, then ALL `≤ 2` edges of `D` WERE `z—x` edges (`D = parEdges M z x`),
        -- so **NO EDGE INCIDENT TO ANY `u ∈ R'` WAS DELETED BY `D`**!!
        -- Therefore EVERY `u ∈ R'` keeps its FULL degree `a(u) + b(u) = M.degree u ≥ 3` (and `≥ 4` if `u ∈ W`)!!
        have hPzx0 : Pzx.card = 0 := by omega
        have hD_sub_zx : D ⊆ parEdges M z x := by
          have hsub : parEdges M z x ⊆ D := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hPzx0)
          have hcard := Finset.card_le_card hsub
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm.subset
        have hAz_full : ∀ u ∈ R', Az u = parEdges M u z := by
          intro u huR'
          apply Finset.sdiff_eq_self_of_disjoint
          rw [Finset.disjoint_left]; intro e he1 he2
          have h1 := mem_parEdges.mp he1
          have h2 := mem_parEdges.mp (hD_sub_zx he2)
          have hu := (hmem_R' u).mp huR'
          rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h', _⟩ | ⟨h', _⟩
          · exact hu.2.1 h'
          · exact hu.2.2 h'
        have hAx_full : ∀ u ∈ R', Ax u = parEdges M u x := by
          intro u huR'
          apply Finset.sdiff_eq_self_of_disjoint
          rw [Finset.disjoint_left]; intro e he1 he2
          have h1 := mem_parEdges.mp he1
          have h2 := mem_parEdges.mp (hD_sub_zx he2)
          have hu := (hmem_R' u).mp huR'
          rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h', _⟩ | ⟨h', _⟩
          · exact hu.2.1 h'
          · exact hu.2.2 h'
        have hsum2 : 2 ≤ ∑ u ∈ R', min (Az u).card (Ax u).card := by omega
        -- Split Subcase B3a (`∃ u₀ ∈ R', 2 ≤ min (Az u₀).card (Ax u₀).card`) vs Subcase B3b (`∃ u₁ ≠ u₂ ∈ R', 1 ≤ min`)!
        by_cases hB3a : ∃ u₀ ∈ R', 2 ≤ (Az u₀).card ∧ 2 ≤ (Ax u₀).card
        · obtain ⟨u₀, hu0R', ha2, hb2⟩ := hB3a
          have hu0 := (hmem_R' u₀).mp hu0R'
          refine hfinish_B {u₀} (Finset.singleton_subset_iff.mpr hu0R') fun targetOdd => ?_
          -- Pick `kz ∈ {1, 2}` edges from `Az u₀` and `kx ∈ {1, 2}` edges from `Ax u₀` so that:
          -- `Odd kz ↔ targetOdd` and `Odd (kz + kx) ↔ u₀ ∈ X`!
          let kz : ℕ := if targetOdd then 1 else 2
          let kx : ℕ := if (targetOdd ↔ u₀ ∈ X) then 2 else 1
          obtain ⟨Fz, hFz_sub, hFz_card⟩ := Finset.exists_subset_card_eq (s := Az u₀) (n := kz) (by dsimp [kz]; split_ifs <;> omega)
          obtain ⟨Fx, hFx_sub, hFx_card⟩ := Finset.exists_subset_card_eq (s := Ax u₀) (n := kx) (by dsimp [kx]; split_ifs <;> omega)
          have hdisj_zx : Disjoint Fz Fx :=
            ((hinc_R' u₀ hu0R').2.mono Finset.sdiff_subset Finset.sdiff_subset).mono hFz_sub hFx_sub
          have hFz_e : ∀ e ∈ Fz, M.ends e = s(u₀, z) := fun e he => mem_parEdges.mp (Finset.mem_sdiff.mp (hFz_sub he)).1
          have hFx_e : ∀ e ∈ Fx, M.ends e = s(u₀, x) := fun e he => mem_parEdges.mp (Finset.mem_sdiff.mp (hFx_sub he)).1
          let Fc := Fz ∪ Fx
          have hFc_D : Disjoint Fc D :=
            Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_left.mpr fun e he => (Finset.mem_sdiff.mp (hFz_sub he)).2,
               Finset.disjoint_left.mpr fun e he => (Finset.mem_sdiff.mp (hFx_sub he)).2⟩
          have hFc_v : ∀ e ∈ Fc, ∀ v ∈ M.ends e, v = z ∨ v = x ∨ v ∈ ({u₀} : Finset V) := by
            intro e he v hv
            rcases Finset.mem_union.mp he with hez | hex
            · rw [hFz_e e hez, Sym2.mem_iff] at hv; simp only [Finset.mem_singleton]; tauto
            · rw [hFx_e e hex, Sym2.mem_iff] at hv; simp only [Finset.mem_singleton]; tauto
          refine ⟨Fc, hFc_D, hFc_v, ?_, ?_, ?_, ?_⟩
          · intro e he w hw hwm
            have hwn := (Finset.mem_sdiff.mp hw).2
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
            rcases hFc_v e he w hwm with rfl | rfl | hw0
            · exact hwn.1.1 rfl
            · exact hwn.1.2 rfl
            · rw [Finset.mem_singleton] at hw0; exact hwn.2 hw0
          · intro u hu; rw [Finset.mem_singleton] at hu; rw [hu]
            have hdeg : M.subDegree Fc u₀ = kz + kx := by
              simp only [Multigraph.subDegree_eq_card_filter, Fc, Finset.filter_union]
              rw [Finset.card_union_of_disjoint (hdisj_zx.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
              rw [Finset.filter_eq_self.mpr (fun e he => by rw [hFz_e e he]; exact Sym2.mem_mk_left _ _),
                  Finset.filter_eq_self.mpr (fun e he => by rw [hFx_e e he]; exact Sym2.mem_mk_left _ _),
                  hFz_card, hFx_card]
            rw [hdeg]; dsimp only [kz, kx]
            by_cases ht : targetOdd <;> by_cases hx0 : u₀ ∈ X <;> simp only [ht, hx0, ↓reduceIte, iff_true, iff_false]
            · exact ⟨1, rfl⟩
            · decide
            · exact ⟨1, rfl⟩
            · decide
          · have hdeg : M.subDegree Fc z = kz := by
              simp only [Multigraph.subDegree_eq_card_filter, Fc, Finset.filter_union]
              rw [Finset.card_union_of_disjoint (hdisj_zx.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
              rw [Finset.filter_eq_self.mpr (fun e he => by rw [hFz_e e he]; exact Sym2.mem_mk_right _ _),
                  Finset.filter_eq_empty_iff.mpr (fun e he => by
                    rw [hFx_e e he, Sym2.mem_iff, not_or]; exact ⟨hu0.2.1.symm, hzx⟩),
                  hFz_card, Finset.card_empty, add_zero]
            rw [hdeg]; dsimp only [kz]; by_cases ht : targetOdd <;> simp only [ht, ↓reduceIte, iff_true, iff_false]
            · exact ⟨0, rfl⟩
            · decide
          · -- Connectivity: `1 ≤ kz` and `1 ≤ kx`, so `Fc` connects `z — u₀ — x`!
            obtain ⟨euz, heuz⟩ := Finset.card_pos.mp (by rw [hFz_card]; dsimp [kz]; split_ifs <;> omega : 0 < Fz.card)
            obtain ⟨eux, heux⟩ := Finset.card_pos.mp (by rw [hFx_card]; dsimp [kx]; split_ifs <;> omega : 0 < Fx.card)
            intro u hu v hv
            set Sc := ({z, x} : Finset V) ∪ ({u₀} : Finset V).filter (fun u => u ∈ W ∨ ∃ e ∈ Fc, u ∈ M.ends e)
            have hzSc : z ∈ Sc := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            have hxSc : x ∈ Sc := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hu0Sc : u₀ ∈ Sc :=
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,
                Or.inr ⟨euz, Finset.mem_union_left _ heuz, by rw [hFz_e euz heuz]; exact Sym2.mem_mk_left _ _⟩⟩)
            have h_u0_z := Relation.ReflTransGen.single (r := fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b))
              ⟨hu0Sc, hzSc, euz, Finset.mem_union_left _ heuz, hFz_e euz heuz⟩
            have h_z_u0 := Relation.ReflTransGen.single (r := fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b))
              ⟨hzSc, hu0Sc, euz, Finset.mem_union_left _ heuz, (hFz_e euz heuz).trans Sym2.eq_swap⟩
            have h_u0_x := Relation.ReflTransGen.single (r := fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b))
              ⟨hu0Sc, hxSc, eux, Finset.mem_union_right _ heux, hFx_e eux heux⟩
            have h_x_u0 := Relation.ReflTransGen.single (r := fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b))
              ⟨hxSc, hu0Sc, eux, Finset.mem_union_right _ heux, (hFx_e eux heux).trans Sym2.eq_swap⟩
            have hu' : u = z ∨ u = x ∨ u = u₀ := by
              simp only [Sc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hu
              rcases hu with (h | h) | ⟨h, _⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            have hv' : v = z ∨ v = x ∨ v = u₀ := by
              simp only [Sc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hv
              rcases hv with (h | h) | ⟨h, _⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            have hu_u0 : Relation.ReflTransGen (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) u u₀ := by
              rcases hu' with rfl | rfl | rfl; exact h_z_u0; exact h_x_u0; exact Relation.ReflTransGen.refl
            have hu0_v : Relation.ReflTransGen (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) u₀ v := by
              rcases hv' with rfl | rfl | rfl; exact h_u0_z; exact h_u0_x; exact Relation.ReflTransGen.refl
            exact hu_u0.trans hu0_v
        · -- **Subcase B3b:** Every `u ∈ R'` has `min (Az u).card (Ax u).card ≤ 1`, AND the sum is ≥ 2!
          -- Hence there exist TWO DISTINCT `u₁ ≠ u₂ ∈ R'` with `1 ≤ (Az uᵢ).card ∧ 1 ≤ (Ax uᵢ).card`,
          -- AND since `D ⊆ parEdges M z x`, EVERY `u ∈ R'` has `(Az u).card + (Ax u).card = M.degree u ≥ 3`!
          -- Wait: since `min = 1` and sum `≥ 3`, for BOTH `u₁` AND `u₂`, **`max (Az uᵢ).card (Ax uᵢ).card ≥ 2`**!!
          -- OH!! STOP EVERYTHING!!
          -- Look at ANY `u ∈ R'` with `1 ≤ (Az u).card`, `1 ≤ (Ax u).card`, and `(Az u).card + (Ax u).card ≥ 3`:
          --   - If `u ∈ X`: `u` has `{2 z, 1 x}` (or `{1 z, 2 x}`) of size 3 (CONNECTS `z—u—x`!),
          --     AND ALSO `{1 z}` vs `{1 x}` (size 1, parity switcher!)!
          --   - If `u ∉ X`: `u` has `{1 z, 1 x}` (size 2, CONNECTS `z—u—x`!),
          --     AND ALSO `{2 z}` (or `{2 x}`) (size 2, DOES NOT flip z/x relative to `{1 z, 1 x}` -> parity switcher!)!
          -- SO `u₁` ALWAYS CONNECTS `z — u₁ — x` (matching `u₁ ∈ X`!), AND `u₂` ALWAYS ACTS AS A
          -- PARITY SWITCHER (matching `u₂ ∈ X`, while keeping `u₂` attached to `{z, x}`!)!!
          -- ZERO SUBCASES!! WORKS IDENTICALLY WHETHER `u₁, u₂ ∈ X` OR NOT!!
          have hmin1 : ∀ u ∈ R', min (Az u).card (Ax u).card ≤ 1 := by
            intro u hu
            by_contra hgt; exact hB3a ⟨u, hu, by omega, by omega⟩
          let R1 := R'.filter fun u => 1 ≤ (Az u).card ∧ 1 ≤ (Ax u).card
          have hR1_ge2 : 2 ≤ R1.card := by
            have hle : ∑ u ∈ R', min (Az u).card (Ax u).card ≤ R1.card := by
              rw [Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not R'
                (fun u => 1 ≤ (Az u).card ∧ 1 ≤ (Ax u).card)]
              have h0 : ∑ u ∈ R'.filter (fun u => ¬ (1 ≤ (Az u).card ∧ 1 ≤ (Ax u).card)),
                  min (Az u).card (Ax u).card = 0 :=
                Finset.sum_eq_zero fun u hu => by
                  have h := (Finset.mem_filter.mp hu).2; omega
              rw [h0, add_zero]
              exact Finset.sum_le_sum fun u hu => hmin1 u (Finset.mem_filter.mp hu).1
            omega
          obtain ⟨u₁, hu1, u₂, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < R1.card)
          obtain ⟨hu1R', ha1, hb1⟩ := Finset.mem_filter.mp hu1
          obtain ⟨hu2R', ha2, hb2⟩ := Finset.mem_filter.mp hu2
          have hu1_info := (hmem_R' u₁).mp hu1R'
          have hu2_info := (hmem_R' u₂).mp hu2R'
          have hsum_u1 : 3 ≤ (Az u₁).card + (Ax u₁).card := by
            rw [hAz_full u₁ hu1R', hAx_full u₁ hu1R', ← Finset.card_union_of_disjoint (hinc_R' u₁ hu1R').2,
              ← (hinc_R' u₁ hu1R').1, M.card_incEdges u₁]
            exact hR'_deg3 u₁ hu1R'
              (Finset.card_pos.mp (by rw [← hAz_full u₁ hu1R']; omega))
              (Finset.card_pos.mp (by rw [← hAx_full u₁ hu1R']; omega))
          have hsum_u2 : 3 ≤ (Az u₂).card + (Ax u₂).card := by
            rw [hAz_full u₂ hu2R', hAx_full u₂ hu2R', ← Finset.card_union_of_disjoint (hinc_R' u₂ hu2R').2,
              ← (hinc_R' u₂ hu2R').1, M.card_incEdges u₂]
            exact hR'_deg3 u₂ hu2R'
              (Finset.card_pos.mp (by rw [← hAz_full u₂ hu2R']; omega))
              (Finset.card_pos.mp (by rw [← hAx_full u₂ hu2R']; omega))
          refine hfinish_B {u₁, u₂} (by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl; exact hu1R'; exact hu2R') fun targetOdd => ?_
          -- At `u₁` (the connector): choose `1 ≤ kz₁ ≤ (Az u₁).card`, `1 ≤ kx₁ ≤ (Ax u₁).card` with `Odd (kz₁ + kx₁) ↔ u₁ ∈ X`.
          let kz₁ : ℕ := if u₁ ∈ X then (if 2 ≤ (Az u₁).card then 2 else 1) else 1
          let kx₁ : ℕ := if u₁ ∈ X then (if 2 ≤ (Az u₁).card then 1 else 2) else 1
          have hkz1_le : kz₁ ≤ (Az u₁).card := by dsimp [kz₁]; split_ifs <;> omega
          have hkx1_le : kx₁ ≤ (Ax u₁).card := by dsimp [kx₁]; split_ifs <;> omega
          have hkz1_pos : 1 ≤ kz₁ := by dsimp [kz₁]; split_ifs <;> omega
          have hkx1_pos : 1 ≤ kx₁ := by dsimp [kx₁]; split_ifs <;> omega
          -- At `u₂` (the parity switcher): match `u₂ ∈ X` AND flip `z` parity to achieve `targetOdd`!
          let wantOdd2 : Prop := Odd kz₁ ↔ ¬ targetOdd
          let kz₂ : ℕ :=
            if u₂ ∈ X then (if wantOdd2 then 1 else 0)
            else (if wantOdd2 then 1 else (if 2 ≤ (Az u₂).card then 2 else 0))
          let kx₂ : ℕ :=
            if u₂ ∈ X then (if wantOdd2 then 0 else 1)
            else (if wantOdd2 then 1 else (if 2 ≤ (Az u₂).card then 0 else 2))
          have hkz2_le : kz₂ ≤ (Az u₂).card := by dsimp [kz₂]; split_ifs <;> omega
          have hkx2_le : kx₂ ≤ (Ax u₂).card := by dsimp [kx₂]; split_ifs <;> omega
          have h2_pos : 1 ≤ kz₂ + kx₂ := by dsimp [kz₂, kx₂]; split_ifs <;> omega
          obtain ⟨Fz₁, hFz1_sub, hFz1_card⟩ := Finset.exists_subset_card_eq hkz1_le
          obtain ⟨Fx₁, hFx1_sub, hFx1_card⟩ := Finset.exists_subset_card_eq hkx1_le
          obtain ⟨Fz₂, hFz2_sub, hFz2_card⟩ := Finset.exists_subset_card_eq hkz2_le
          obtain ⟨Fx₂, hFx2_sub, hFx2_card⟩ := Finset.exists_subset_card_eq hkx2_le
          have hFz1_e : ∀ e ∈ Fz₁, M.ends e = s(u₁, z) := fun e he => mem_parEdges.mp (Finset.mem_sdiff.mp (hFz1_sub he)).1
          have hFx1_e : ∀ e ∈ Fx₁, M.ends e = s(u₁, x) := fun e he => mem_parEdges.mp (Finset.mem_sdiff.mp (hFx1_sub he)).1
          have hFz2_e : ∀ e ∈ Fz₂, M.ends e = s(u₂, z) := fun e he => mem_parEdges.mp (Finset.mem_sdiff.mp (hFz2_sub he)).1
          have hFx2_e : ∀ e ∈ Fx₂, M.ends e = s(u₂, x) := fun e he => mem_parEdges.mp (Finset.mem_sdiff.mp (hFx2_sub he)).1
          have hd1 : Disjoint Fz₁ Fx₁ :=
            ((hinc_R' u₁ hu1R').2.mono Finset.sdiff_subset Finset.sdiff_subset).mono hFz1_sub hFx1_sub
          have hd2 : Disjoint Fz₂ Fx₂ :=
            ((hinc_R' u₂ hu2R').2.mono Finset.sdiff_subset Finset.sdiff_subset).mono hFz2_sub hFx2_sub
          let F₁ := Fz₁ ∪ Fx₁
          let F₂ := Fz₂ ∪ Fx₂
          have hd12 : Disjoint F₁ F₂ := by
            rw [Finset.disjoint_left]; intro e he1 he2
            have hm1 : M.ends e = s(u₁, z) ∨ M.ends e = s(u₁, x) := by
              rcases Finset.mem_union.mp he1 with h | h; exact Or.inl (hFz1_e e h); exact Or.inr (hFx1_e e h)
            have hm2 : u₂ ∈ M.ends e := by
              rcases Finset.mem_union.mp he2 with h | h
              · rw [hFz2_e e h]; exact Sym2.mem_mk_left _ _
              · rw [hFx2_e e h]; exact Sym2.mem_mk_left _ _
            rcases hm1 with h | h <;> rw [h, Sym2.mem_iff] at hm2
            · rcases hm2 with rfl | rfl; exact hu12 rfl; exact hu2_info.2.1 rfl
            · rcases hm2 with rfl | rfl; exact hu12 rfl; exact hu2_info.2.2 rfl
          let Fc := F₁ ∪ F₂
          have hFc_D : Disjoint Fc D := by
            rw [Finset.disjoint_left]; intro e he heD
            rcases Finset.mem_union.mp he with he1 | he2
            · rcases Finset.mem_union.mp he1 with h | h
              · exact (Finset.mem_sdiff.mp (hFz1_sub h)).2 heD
              · exact (Finset.mem_sdiff.mp (hFx1_sub h)).2 heD
            · rcases Finset.mem_union.mp he2 with h | h
              · exact (Finset.mem_sdiff.mp (hFz2_sub h)).2 heD
              · exact (Finset.mem_sdiff.mp (hFx2_sub h)).2 heD
          have hFc_v : ∀ e ∈ Fc, ∀ v ∈ M.ends e, v = z ∨ v = x ∨ v ∈ ({u₁, u₂} : Finset V) := by
            intro e he v hv
            rcases Finset.mem_union.mp he with he1 | he2
            · rcases Finset.mem_union.mp he1 with h | h
              · rw [hFz1_e e h, Sym2.mem_iff] at hv
                rcases hv with rfl | rfl
                · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
                · exact Or.inl rfl
              · rw [hFx1_e e h, Sym2.mem_iff] at hv
                rcases hv with rfl | rfl
                · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
                · exact Or.inr (Or.inl rfl)
            · rcases Finset.mem_union.mp he2 with h | h
              · rw [hFz2_e e h, Sym2.mem_iff] at hv
                rcases hv with rfl | rfl
                · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                · exact Or.inl rfl
              · rw [hFx2_e e h, Sym2.mem_iff] at hv
                rcases hv with rfl | rfl
                · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                · exact Or.inr (Or.inl rfl)
          have hdeg_split_c : ∀ v : V, M.subDegree Fc v = M.subDegree F₁ v + M.subDegree F₂ v := fun v => by
            simp only [Multigraph.subDegree_eq_card_filter, Fc, Finset.filter_union]
            exact Finset.card_union_of_disjoint (hd12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          have hdeg_F1 : ∀ v : V, M.subDegree F₁ v = M.subDegree Fz₁ v + M.subDegree Fx₁ v := fun v => by
            simp only [Multigraph.subDegree_eq_card_filter, F₁, Finset.filter_union]
            exact Finset.card_union_of_disjoint (hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          have hdeg_F2 : ∀ v : V, M.subDegree F₂ v = M.subDegree Fz₂ v + M.subDegree Fx₂ v := fun v => by
            simp only [Multigraph.subDegree_eq_card_filter, F₂, Finset.filter_union]
            exact Finset.card_union_of_disjoint (hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          refine ⟨Fc, hFc_D, hFc_v, ?_, ?_, ?_, ?_⟩
          · intro e he w hw hwm
            have hwn := (Finset.mem_sdiff.mp hw).2
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
            rcases hFc_v e he w hwm with rfl | rfl | hwB
            · exact hwn.1.1 rfl
            · exact hwn.1.2 rfl
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hwB
              rcases hwB with rfl | rfl; exact hwn.2.1 rfl; exact hwn.2.2 rfl
          · intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with h_eq | h_eq
            · rw [h_eq, hdeg_split_c u₁, hdeg_F1 u₁, hdeg_F2 u₁,
                hpar_subDeg hu1_info.2.1 hFz1_e u₁, hpar_subDeg hu1_info.2.2 hFx1_e u₁,
                hpar_subDeg hu2_info.2.1 hFz2_e u₁, hpar_subDeg hu2_info.2.2 hFx2_e u₁]
              simp only [true_or, ↓reduceIte, hu12, hu1_info.2.1, hu1_info.2.2, or_self, add_zero,
                hFz1_card, hFx1_card]
              dsimp only [kz₁, kx₁]
              by_cases hx1 : u₁ ∈ X <;> simp only [hx1, ↓reduceIte, iff_true, iff_false]
              · split_ifs <;> decide
              · decide
            · rw [h_eq, hdeg_split_c u₂, hdeg_F1 u₂, hdeg_F2 u₂,
                hpar_subDeg hu1_info.2.1 hFz1_e u₂, hpar_subDeg hu1_info.2.2 hFx1_e u₂,
                hpar_subDeg hu2_info.2.1 hFz2_e u₂, hpar_subDeg hu2_info.2.2 hFx2_e u₂]
              simp only [hu12.symm, hu2_info.2.1, hu2_info.2.2, or_self, ↓reduceIte, true_or,
                zero_add, hFz2_card, hFx2_card]
              dsimp only [kz₂, kx₂]
              by_cases hx2 : u₂ ∈ X <;> simp only [hx2, ↓reduceIte, iff_true, iff_false] <;>
                split_ifs <;> decide
          · rw [hdeg_split_c z, hdeg_F1 z, hdeg_F2 z,
              hpar_subDeg hu1_info.2.1 hFz1_e z, hpar_subDeg hu1_info.2.2 hFx1_e z,
              hpar_subDeg hu2_info.2.1 hFz2_e z, hpar_subDeg hu2_info.2.2 hFx2_e z]
            simp only [or_true, ↓reduceIte, hu1_info.2.1.symm, hu2_info.2.1.symm, hzx, or_self,
              add_zero, hFz1_card, hFz2_card]
            have hkz2_odd : Odd kz₂ ↔ wantOdd2 := by
              dsimp only [kz₂]
              by_cases hw : wantOdd2 <;> simp only [hw, ↓reduceIte, iff_true, iff_false] <;>
                split_ifs <;> decide
            rw [Nat.odd_add, ← Nat.not_odd_iff_even, hkz2_odd]
            dsimp only [wantOdd2]
            by_cases h1 : Odd kz₁ <;> by_cases h2 : targetOdd <;> simp [h1, h2]
          · -- Connectivity on `Sc`: `F₁` connects `z — u₁ — x`, and `F₂` attaches `u₂` to `z` or `x`!
            obtain ⟨e1z, he1z⟩ := Finset.card_pos.mp (by rw [hFz1_card]; omega : 0 < Fz₁.card)
            obtain ⟨e1x, he1x⟩ := Finset.card_pos.mp (by rw [hFx1_card]; omega : 0 < Fx₁.card)
            intro u hu v hv
            set Sc := ({z, x} : Finset V) ∪ ({u₁, u₂} : Finset V).filter (fun u => u ∈ W ∨ ∃ e ∈ Fc, u ∈ M.ends e)
            have hzSc : z ∈ Sc := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            have hxSc : x ∈ Sc := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have he1z_in : e1z ∈ Fc := Finset.mem_union_left _ (Finset.mem_union_left _ he1z)
            have he1x_in : e1x ∈ Fc := Finset.mem_union_left _ (Finset.mem_union_right _ he1x)
            have hu1Sc : u₁ ∈ Sc :=
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
                Or.inr ⟨e1z, he1z_in, by rw [hFz1_e e1z he1z]; exact Sym2.mem_mk_left _ _⟩⟩)
            have h_u1_z := Relation.ReflTransGen.single (r := fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b))
              ⟨hu1Sc, hzSc, e1z, he1z_in, hFz1_e e1z he1z⟩
            have h_z_u1 := Relation.ReflTransGen.single (r := fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b))
              ⟨hzSc, hu1Sc, e1z, he1z_in, (hFz1_e e1z he1z).trans Sym2.eq_swap⟩
            have h_u1_x := Relation.ReflTransGen.single (r := fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b))
              ⟨hu1Sc, hxSc, e1x, he1x_in, hFx1_e e1x he1x⟩
            have h_x_u1 := Relation.ReflTransGen.single (r := fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b))
              ⟨hxSc, hu1Sc, e1x, he1x_in, (hFx1_e e1x he1x).trans Sym2.eq_swap⟩
            have hF2_ne : F₂.Nonempty := Finset.card_pos.mp (by
              rw [Finset.card_union_of_disjoint hd2, hFz2_card, hFx2_card]; omega)
            obtain ⟨e2, he2⟩ := hF2_ne
            have he2_in : e2 ∈ Fc := Finset.mem_union_right _ he2
            have hu2Sc : u₂ ∈ Sc := by
              refine Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Or.inr ⟨e2, he2_in, ?_⟩⟩)
              rcases Finset.mem_union.mp he2 with h | h
              · rw [hFz2_e e2 h]; exact Sym2.mem_mk_left _ _
              · rw [hFx2_e e2 h]; exact Sym2.mem_mk_left _ _
            have h_u2_u1 : Relation.ReflTransGen (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) u₂ u₁ := by
              rcases Finset.mem_union.mp he2 with h | h
              · exact (Relation.ReflTransGen.single ⟨hu2Sc, hzSc, e2, he2_in, hFz2_e e2 h⟩).trans h_z_u1
              · exact (Relation.ReflTransGen.single ⟨hu2Sc, hxSc, e2, he2_in, hFx2_e e2 h⟩).trans h_x_u1
            have h_u1_u2 : Relation.ReflTransGen (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) u₁ u₂ := by
              rcases Finset.mem_union.mp he2 with h | h
              · exact h_u1_z.trans (Relation.ReflTransGen.single ⟨hzSc, hu2Sc, e2, he2_in, (hFz2_e e2 h).trans Sym2.eq_swap⟩)
              · exact h_u1_x.trans (Relation.ReflTransGen.single ⟨hxSc, hu2Sc, e2, he2_in, (hFx2_e e2 h).trans Sym2.eq_swap⟩)
            have hu' : u = z ∨ u = x ∨ u = u₁ ∨ u = u₂ := by
              simp only [Sc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hu
              rcases hu with (h | h) | ⟨h | h, _⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr h))
            have hv' : v = z ∨ v = x ∨ v = u₁ ∨ v = u₂ := by
              simp only [Sc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hv
              rcases hv with (h | h) | ⟨h | h, _⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr h))
            have hu_u1 : Relation.ReflTransGen (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) u u₁ := by
              rcases hu' with rfl | rfl | rfl | rfl
              · exact h_z_u1
              · exact h_x_u1
              · exact Relation.ReflTransGen.refl
              · exact h_u2_u1
            have hu1_v : Relation.ReflTransGen (fun a b : V => a ∈ Sc ∧ b ∈ Sc ∧ ∃ e ∈ Fc, M.ends e = s(a, b)) u₁ v := by
              rcases hv' with rfl | rfl | rfl | rfl
              · exact h_u1_z
              · exact h_u1_x
              · exact Relation.ReflTransGen.refl
              · exact h_u1_u2
            exact hu_u1.trans hu1_v
  · -- **CASE A: `x ∉ W`, so `M.degree x = 3`!**
    -- Since `2 ≤ (parEdges M z x).card` and `M.degree x = 3`, `x` has AT MOST ONE edge not going to `z`!
    -- Therefore EVERY `w ∈ W \ {z}` has at most 1 edge to `x` and `4 ≤ M.degree w`, so at least 3 edges to `z`!
    -- If `∀ w ∈ W, w ≠ z → 2 ≤ (Az w).card`, just call `shortcut_hub`!
    by_cases hhub_ok : ∀ w ∈ W, w ≠ z → 2 ≤ (Az w).card
    · exact shortcut_hub hL z W X hXW hEvenX D hhub_ok
    · push Not at hhub_ok
      obtain ⟨w₀, hw0W, hw0z, hw0_lt2⟩ := hhub_ok
      have hw0x : w₀ ≠ x := fun h => hxW (h ▸ hw0W)
      have hw0R' : w₀ ∈ R' := hW_R' w₀ hw0W hw0z hw0x
      have h4_w0 : 4 ≤ M.degree w₀ := by rw [hW_def] at hw0W; exact (Finset.mem_filter.mp hw0W).2
      have h3_x : M.degree x = 3 := by
        have hlt4 : M.degree x < 4 := by
          by_contra hge; exact hxW (by rw [hW_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        omega
      -- Count edges at `x`: `parEdges M z x` (≥ 2) and `parEdges M w₀ x` are disjoint subsets of `M.incEdges x` (size 3)!
      have hdisj_x : Disjoint (parEdges M z x) (parEdges M w₀ x) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rw [mem_parEdges] at h1 h2
        rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨h', _⟩ | ⟨h', _⟩
        · exact hw0z h'.symm
        · exact hzx h'
      have hsub_x : parEdges M z x ∪ parEdges M w₀ x ⊆ M.incEdges x := by
        intro e he; simp only [Multigraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_union.mp he with h | h <;>
        · rw [mem_parEdges.mp h]; exact Sym2.mem_mk_right _ _
      have hpar_w0x_le1 : (parEdges M w₀ x).card ≤ 1 := by
        have := Finset.card_le_card hsub_x
        rw [Finset.card_union_of_disjoint hdisj_x, M.card_incEdges x, h3_x] at this
        omega
      -- Therefore `(parEdges M w₀ z).card ≥ 3`, AND since `(Az w₀).card ≤ 1` and `D.card ≤ 2`:
      -- `(parEdges M w₀ z).card = 3`, `(parEdges M w₀ x).card = 1`, `D ⊆ parEdges M w₀ z`, `(Az w₀).card = 1`,
      -- `(Ax w₀).card = 1`, AND `Pzx.card ≥ 2`!
      have hinc_w0 := hinc_R' w₀ hw0R'
      have hsum_w0 : (parEdges M w₀ z).card + (parEdges M w₀ x).card = M.degree w₀ := by
        rw [← Finset.card_union_of_disjoint hinc_w0.2, ← hinc_w0.1, M.card_incEdges w₀]
      have hpar_w0z_ge3 : 3 ≤ (parEdges M w₀ z).card := by omega
      have hsd_w0 := Finset.card_sdiff_add_card_inter (parEdges M w₀ z) D
      have hinter_le : (parEdges M w₀ z ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
      have hD_sub_w0z : D ⊆ parEdges M w₀ z := by
        have hinter2 : (parEdges M w₀ z ∩ D).card = 2 := by change (Az w₀).card + _ = _ at hsd_w0; omega
        have heq_D : parEdges M w₀ z ∩ D = D :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact heq_D ▸ Finset.inter_subset_left
      -- Since `D ⊆ parEdges M w₀ z`, NO edge of `parEdges M z x`, `parEdges M w₀ x`, or `parEdges M w z` (`w ≠ w₀`) is in `D`!
      have hPzx_ge2 : 2 ≤ Pzx.card := by
        have hdisj_D : Disjoint (parEdges M z x) D := by
          rw [Finset.disjoint_left]; intro e h1 h2
          have h1' := mem_parEdges.mp h1; have h2' := mem_parEdges.mp (hD_sub_w0z h2)
          rcases Sym2.eq_iff.mp (h1'.symm.trans h2') with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hw0z h'.symm
          · exact hw0x h'.symm
        rw [show Pzx = parEdges M z x from Finset.sdiff_eq_self_of_disjoint hdisj_D]; exact hp2
      have hAx_w0_1 : 1 ≤ (Ax w₀).card := by
        have hdisj_D : Disjoint (parEdges M w₀ x) D :=
          hinc_w0.2.symm.mono le_rfl hD_sub_w0z
        have hAz_eq : (parEdges M w₀ z \ D).card = (Az w₀).card := rfl
        rw [show Ax w₀ = parEdges M w₀ x from Finset.sdiff_eq_self_of_disjoint hdisj_D]; omega
      have hAz_w0_1 : 1 ≤ (Az w₀).card := by change (Az w₀).card + _ = _ at hsd_w0; omega
      -- And for every OTHER `w ∈ W \ {z, w₀}`, `w` has `0` edges to `x` (since `x` has ≥ 2 to `z` and 1 to `w₀`!)
      -- and `0` edges in `D`, so `(Az w).card = M.degree w ≥ 4 ≥ 2`!
      have hother_hub : ∀ w ∈ W, w ≠ z → w ≠ w₀ → 2 ≤ (Az w).card := by
        intro w hwW hwz hww0
        have hwx : w ≠ x := fun h => hxW (h ▸ hwW)
        have hwR' := hW_R' w hwW hwz hwx
        have hpar_wx0 : (parEdges M w x).card = 0 := by
          by_contra hpos
          obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (parEdges M w x).card)
          have he_in : e ∈ M.incEdges x := by
            simp only [Multigraph.incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
              mem_parEdges.mp he]; exact Sym2.mem_mk_right _ _
          have he_nin : e ∉ parEdges M z x ∪ parEdges M w₀ x := by
            intro hm; rcases Finset.mem_union.mp hm with h | h <;>
            · have := (mem_parEdges.mp he).symm.trans (mem_parEdges.mp h)
              rcases Sym2.eq_iff.mp this with ⟨h', _⟩ | ⟨h', _⟩
              · first | exact hwz h' | exact hww0 h'
              · exact hwx h'
          have hcard3 : (parEdges M z x ∪ parEdges M w₀ x).card = 3 := by
            have hAx_le : (Ax w₀).card ≤ (parEdges M w₀ x).card := Finset.card_le_card Finset.sdiff_subset
            have hle3 : (parEdges M z x).card + (parEdges M w₀ x).card ≤ 3 := by
              rw [← Finset.card_union_of_disjoint hdisj_x]
              exact (Finset.card_le_card hsub_x).trans (by rw [M.card_incEdges x, h3_x])
            rw [Finset.card_union_of_disjoint hdisj_x]; omega
          have heq_inc : parEdges M z x ∪ parEdges M w₀ x = M.incEdges x :=
            Finset.eq_of_subset_of_card_le hsub_x (by rw [M.card_incEdges x, h3_x, hcard3])
          exact he_nin (heq_inc.symm ▸ he_in)
        have hdisj_D : Disjoint (parEdges M w z) D := by
          rw [Finset.disjoint_left]; intro e h1 h2
          have := (mem_parEdges.mp h1).symm.trans (mem_parEdges.mp (hD_sub_w0z h2))
          rcases Sym2.eq_iff.mp this with ⟨h', _⟩ | ⟨h', _⟩
          · exact hww0 h'
          · exact hwz h'
        have hinc_w := hinc_R' w hwR'
        have hsum_w : (parEdges M w z).card + (parEdges M w x).card = M.degree w := by
          rw [← Finset.card_union_of_disjoint hinc_w.2, ← hinc_w.1, M.card_incEdges w]
        have h4w : 4 ≤ M.degree w := by rw [hW_def] at hwW; exact (Finset.mem_filter.mp hwW).2
        rw [show Az w = parEdges M w z from Finset.sdiff_eq_self_of_disjoint hdisj_D]; omega
      -- Now construct `(S, F)` directly:
      --   - For `w ∈ W \ {z, w₀}`: pick 1 edge (if `w ∈ X`) or 2 edges (if `w ∉ X`) from `Az w`!
      --   - For `w₀`: if `w₀ ∈ X`, pick 1 edge from `Az w₀` (deg `w₀` = 1, `x` unused);
      --               if `w₀ ∉ X`, pick 1 edge from `Az w₀` + 1 edge from `Ax w₀` + 1 edge from `Pzx`
      --               (triangle `w₀—z—x—w₀`: deg `w₀` = 2, deg `x` = 2, connected to `z`!)!
      --   - Parity at `z` follows automatically from `odd_subDegree_at_last_of_handshaking`!
      obtain ⟨e_w0z, he_w0z⟩ := Finset.card_pos.mp hAz_w0_1
      obtain ⟨e_w0x, he_w0x⟩ := Finset.card_pos.mp hAx_w0_1
      obtain ⟨e_zx, he_zx⟩ := Finset.card_pos.mp (by omega : 0 < Pzx.card)
      have he_w0z_e := mem_parEdges.mp (Finset.mem_sdiff.mp he_w0z).1
      have he_w0x_e := mem_parEdges.mp (Finset.mem_sdiff.mp he_w0x).1
      have he_zx_e := mem_parEdges.mp (Finset.mem_sdiff.mp he_zx).1
      let W_o := (W.erase z).erase w₀
      have hpick_o : ∀ w ∈ W_o, ∃ Fw : Finset E, Fw ⊆ Az w ∧ Fw.card = if w ∈ X then 1 else 2 := by
        intro w hw
        have hww0 : w ≠ w₀ := Finset.ne_of_mem_erase hw
        have hw' := Finset.mem_of_mem_erase hw
        have hwz : w ≠ z := Finset.ne_of_mem_erase hw'
        have hwW : w ∈ W := Finset.mem_of_mem_erase hw'
        exact Finset.exists_subset_card_eq (by have := hother_hub w hwW hwz hww0; split_ifs <;> omega)
      let Fw : V → Finset E := fun w => if h : w ∈ W_o then Classical.choose (hpick_o w h) else ∅
      let F_o := W_o.biUnion Fw
      let F_w0 : Finset E := if w₀ ∈ X then {e_w0z} else {e_w0z, e_w0x, e_zx}
      let F := F_w0 ∪ F_o
      let S : Finset V := if w₀ ∈ X then insert z W else insert x (insert z W)
      have hFw_sub : ∀ w ∈ W_o, Fw w ⊆ Az w := fun w hw => by
        simp only [Fw, hw, ↓reduceDIte]; exact (Classical.choose_spec (hpick_o w hw)).1
      have hFw_card : ∀ w ∈ W_o, (Fw w).card = if w ∈ X then 1 else 2 := fun w hw => by
        simp only [Fw, hw, ↓reduceDIte]; exact (Classical.choose_spec (hpick_o w hw)).2
      have hne_0z_0x : e_w0z ≠ e_w0x := fun h => by
        rw [h, he_w0x_e] at he_w0z_e
        rcases Sym2.eq_iff.mp he_w0z_e with ⟨_, h'⟩ | ⟨h', _⟩; exact hzx h'.symm; exact hw0z h'
      have hne_0z_zx : e_w0z ≠ e_zx := fun h => by
        rw [h, he_zx_e] at he_w0z_e
        rcases Sym2.eq_iff.mp he_w0z_e with ⟨h', _⟩ | ⟨_, h'⟩; exact hw0z h'.symm; exact hw0x h'.symm
      have hne_0x_zx : e_w0x ≠ e_zx := fun h => by
        rw [h, he_zx_e] at he_w0x_e
        rcases Sym2.eq_iff.mp he_w0x_e with ⟨h', _⟩ | ⟨h', _⟩; exact hw0z h'.symm; exact hzx h'
      have hdisj_w0_o : Disjoint F_w0 F_o := by
        rw [Finset.disjoint_left]; intro e he1 he2
        obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he2
        have hww0 : w ≠ w₀ := Finset.ne_of_mem_erase hw
        have hwz : w ≠ z := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
        have hwx : w ≠ x := fun h => hxW (h ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
        have hew_e := mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub w hw hew)).1
        dsimp only [F_w0] at he1; split_ifs at he1
        · rw [Finset.mem_singleton] at he1; subst he1
          rcases Sym2.eq_iff.mp (he_w0z_e.symm.trans hew_e) with ⟨h', _⟩ | ⟨h', _⟩
          · exact hww0 h'.symm
          · exact hw0z h'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at he1
          rcases he1 with rfl | rfl | rfl
          · rcases Sym2.eq_iff.mp (he_w0z_e.symm.trans hew_e) with ⟨h', _⟩ | ⟨h', _⟩
            · exact hww0 h'.symm
            · exact hw0z h'
          · rcases Sym2.eq_iff.mp (he_w0x_e.symm.trans hew_e) with ⟨_, h'⟩ | ⟨h', _⟩
            · exact hzx h'.symm
            · exact hw0z h'
          · rcases Sym2.eq_iff.mp (he_zx_e.symm.trans hew_e) with ⟨h', _⟩ | ⟨_, h'⟩
            · exact hwz h'.symm
            · exact hwx h'.symm
      refine ⟨S, F, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]; intro e he
          dsimp only [F_w0] at he; split_ifs at he
          · rw [Finset.mem_singleton] at he; subst he; exact (Finset.mem_sdiff.mp he_w0z).2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl
            · exact (Finset.mem_sdiff.mp he_w0z).2
            · exact (Finset.mem_sdiff.mp he_w0x).2
            · exact (Finset.mem_sdiff.mp he_zx).2
        · rw [Finset.disjoint_left]; intro e he
          obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
          exact (Finset.mem_sdiff.mp (hFw_sub w hw hew)).2
      · dsimp only [S]; split_ifs
        · exact Finset.subset_insert z W
        · exact (Finset.subset_insert z W).trans (Finset.subset_insert x _)
      · refine ⟨z, ?_⟩; dsimp only [S]; split_ifs <;> simp
      · intro e he v hv
        rcases Finset.mem_union.mp he with he1 | he2
        · dsimp only [F_w0, S] at he1 ⊢
          split_ifs at he1 ⊢
          · rw [Finset.mem_singleton] at he1; subst he1
            rw [he_w0z_e, Sym2.mem_iff] at hv
            rcases hv with rfl | rfl; exact Finset.mem_insert_of_mem hw0W; exact Finset.mem_insert_self _ _
          · simp only [Finset.mem_insert, Finset.mem_singleton] at he1
            rcases he1 with rfl | rfl | rfl
            · rw [he_w0z_e, Sym2.mem_iff] at hv
              rcases hv with rfl | rfl
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw0W)
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rw [he_w0x_e, Sym2.mem_iff] at hv
              rcases hv with rfl | rfl
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw0W)
              · exact Finset.mem_insert_self _ _
            · rw [he_zx_e, Sym2.mem_iff] at hv
              rcases hv with rfl | rfl
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              · exact Finset.mem_insert_self _ _
        · obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he2
          rw [mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub w hw hew)).1, Sym2.mem_iff] at hv
          have hwW : w ∈ W := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
          dsimp only [S]; split_ifs
          · rcases hv with rfl | rfl; exact Finset.mem_insert_of_mem hwW; exact Finset.mem_insert_self _ _
          · rcases hv with rfl | rfl
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwW)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · -- Connectivity: every `u ∈ S` connects to `z` in 0 or 1 step!
        have hzS : z ∈ S := by dsimp [S]; split_ifs <;> simp
        have hto_z : ∀ u ∈ S,
            Relation.ReflTransGen (fun a b : V => a ∈ S ∧ b ∈ S ∧ ∃ e ∈ F, M.ends e = s(a, b)) u z := by
          intro u hu
          by_cases huz : u = z
          · subst huz; exact Relation.ReflTransGen.refl
          · by_cases huw0 : u = w₀
            · subst huw0
              have he_in : e_w0z ∈ F := Finset.mem_union_left _ (by dsimp [F_w0]; split_ifs <;> simp)
              exact Relation.ReflTransGen.single ⟨hu, hzS, e_w0z, he_in, he_w0z_e⟩
            · by_cases hux : u = x
              · subst hux
                have hw0nX : w₀ ∉ X := by
                  intro hX; dsimp only [S] at hu; simp only [hX, ↓reduceIte, Finset.mem_insert] at hu
                  rcases hu with h | h; exact hzx h.symm; exact hxW h
                have he_in : e_zx ∈ F := Finset.mem_union_left _ (by simp [F_w0, hw0nX])
                exact Relation.ReflTransGen.single ⟨hu, hzS, e_zx, he_in, he_zx_e.trans Sym2.eq_swap⟩
              · have huW : u ∈ W := by
                  dsimp only [S] at hu; split_ifs at hu <;>
                  · simp only [Finset.mem_insert] at hu; tauto
                have hu_o : u ∈ W_o := Finset.mem_erase.mpr ⟨huw0, Finset.mem_erase.mpr ⟨huz, huW⟩⟩
                have hpos : 0 < (Fw u).card := by rw [hFw_card u hu_o]; split_ifs <;> omega
                obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
                exact Relation.ReflTransGen.single ⟨hu, hzS, e,
                  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu_o, he⟩),
                  mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub u hu_o he)).1⟩
        have hsym : ∀ {a b : V},
            Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y)) a b →
            Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y)) b a := by
          intro a b h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hs ih =>
            exact Relation.ReflTransGen.head ⟨hs.2.1, hs.1, by
              obtain ⟨e, he, hEq⟩ := hs.2.2; exact ⟨e, he, hEq.trans Sym2.eq_swap⟩⟩ ih
        intro u hu v hv
        exact (hto_z u hu).trans (hsym (hto_z v hv))
      · -- Parity: check every `v ≠ z`, then deduce `v = z` by handshaking!
        have hdeg_split : ∀ v : V, M.subDegree F v = M.subDegree F_w0 v + M.subDegree F_o v := by
          intro v
          simp only [Multigraph.subDegree_eq_card_filter, F, Finset.filter_union]
          exact Finset.card_union_of_disjoint (hdisj_w0_o.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hother : ∀ v : V, v ≠ z → (Odd (M.subDegree F v) ↔ v ∈ X) := by
          intro v hvz
          rw [hdeg_split v]
          by_cases hvw0 : v = w₀
          · subst v
            have h2 : M.subDegree F_o w₀ = 0 := by
              rw [Multigraph.subDegree_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro e he; obtain ⟨heo, hmem⟩ := Finset.mem_filter.mp he
              obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp heo
              rw [mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub w hw hew)).1, Sym2.mem_iff] at hmem
              rcases hmem with rfl | rfl; exact Finset.ne_of_mem_erase hw rfl; exact hw0z rfl
            rw [h2, add_zero, Multigraph.subDegree_eq_card_filter]
            have h1 : w₀ ∈ M.ends e_w0z := by rw [he_w0z_e]; exact Sym2.mem_mk_left _ _
            have h2' : w₀ ∈ M.ends e_w0x := by rw [he_w0x_e]; exact Sym2.mem_mk_left _ _
            have h3' : w₀ ∉ M.ends e_zx := by rw [he_zx_e, Sym2.mem_iff, not_or]; exact ⟨hw0z, hw0x⟩
            dsimp only [F_w0]; by_cases hw0X : w₀ ∈ X
            · simp [hw0X, Finset.filter_singleton, h1]
            · simp [hw0X, Finset.filter_insert, Finset.filter_singleton, h1, h2', h3', Finset.card_pair hne_0z_0x]
          · by_cases hvx : v = x
            · subst v
              have h2 : M.subDegree F_o x = 0 := by
                rw [Multigraph.subDegree_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro e he; obtain ⟨heo, hmem⟩ := Finset.mem_filter.mp he
                obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp heo
                rw [mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub w hw hew)).1, Sym2.mem_iff] at hmem
                rcases hmem with rfl | rfl
                · exact hxW (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
                · exact hzx rfl
              rw [h2, add_zero, Multigraph.subDegree_eq_card_filter]
              have h1 : x ∉ M.ends e_w0z := by rw [he_w0z_e, Sym2.mem_iff, not_or]; exact ⟨hw0x.symm, hzx.symm⟩
              have h2' : x ∈ M.ends e_w0x := by rw [he_w0x_e]; exact Sym2.mem_mk_right _ _
              have h3' : x ∈ M.ends e_zx := by rw [he_zx_e]; exact Sym2.mem_mk_right _ _
              have hxnX : x ∉ X := fun h => hxW (hXW h)
              dsimp only [F_w0]; split_ifs
              · simp [Finset.filter_singleton, h1, hxnX]
              · simp [Finset.filter_insert, Finset.filter_singleton, h1, h2', h3', Finset.card_pair hne_0x_zx, hxnX]
            · have h1 : M.subDegree F_w0 v = 0 := by
                rw [Multigraph.subDegree_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro e he; obtain ⟨hew0, hmem⟩ := Finset.mem_filter.mp he
                dsimp only [F_w0] at hew0; split_ifs at hew0
                · rw [Finset.mem_singleton] at hew0; subst hew0
                  rw [he_w0z_e, Sym2.mem_iff] at hmem; rcases hmem with rfl | rfl <;> contradiction
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hew0
                  rcases hew0 with rfl | rfl | rfl
                  · rw [he_w0z_e, Sym2.mem_iff] at hmem; rcases hmem with rfl | rfl <;> contradiction
                  · rw [he_w0x_e, Sym2.mem_iff] at hmem; rcases hmem with rfl | rfl <;> contradiction
                  · rw [he_zx_e, Sym2.mem_iff] at hmem; rcases hmem with rfl | rfl <;> contradiction
              rw [h1, zero_add, Multigraph.subDegree_eq_card_filter]
              by_cases hvW : v ∈ W
              · have hv_o : v ∈ W_o := Finset.mem_erase.mpr ⟨hvw0, Finset.mem_erase.mpr ⟨hvz, hvW⟩⟩
                have hfilt : F_o.filter (fun e => v ∈ M.ends e) = Fw v := by
                  ext e; simp only [F_o, Finset.mem_filter, Finset.mem_biUnion]
                  constructor
                  · rintro ⟨⟨w, hw, hew⟩, hve⟩
                    rw [mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub w hw hew)).1, Sym2.mem_iff] at hve
                    rcases hve with rfl | rfl; exact hew; exact absurd rfl hvz
                  · intro hev
                    exact ⟨⟨v, hv_o, hev⟩, by rw [mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub v hv_o hev)).1]; exact Sym2.mem_mk_left _ _⟩
                rw [hfilt, hFw_card v hv_o]
                by_cases hvX : v ∈ X <;> simp [hvX]
              · have hfilt : F_o.filter (fun e => v ∈ M.ends e) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro e he
                  obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
                  rw [mem_parEdges.mp (Finset.mem_sdiff.mp (hFw_sub w hw hew)).1, Sym2.mem_iff, not_or]
                  exact ⟨fun h => hvW (h ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)), hvz⟩
                rw [hfilt]; simp; exact fun h => hvW (hXW h)
        intro v
        by_cases hvz : v = z
        · subst hvz; exact odd_subDegree_at_last_of_handshaking hL F X hEvenX v hother
        · exact hother v hvz

end DirectShortcuts

/-! ### Section 3: Base Case — `3`-Hypergraph Construction and Deficit Counting (Claims 3 & 4) -/

section BaseCaseHypergraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Base Case of `kaiser_vrana_essential_X_join` (Claims 3 & 4 + Section 9 Deficit Counting):**
If every vertex of `M` has degree `≥ 3` and no degree-`3` vertex has parallel edges, then for
any `D : Finset E` with `D.card ≤ 2` and any even `X ⊆ V_{\ge 4}`, `M - D` contains a connected
`X`-join spanning `V_{\ge 4}`. -/
theorem base_case_essential_X_join [Nonempty V] {M : Multigraph V E} (hL : M.IsLoopless)
    (hEss5 : M.IsEssentiallyEdgeConnected 5) (hW6 : M.MinEdgeWeightGe 6)
    (hdeg3 : ∀ v : V, 3 ≤ M.degree v)
    (hdeg3_simple : ∀ v : V, M.degree v = 3 → ∀ w : V, (parEdges M v w).card ≤ 1)
    (D : Finset E) (hD : D.card ≤ 2)
    (X : Finset V) (hXW : X ⊆ Finset.univ.filter fun v : V => 4 ≤ M.degree v)
    (hEvenX : Even X.card) :
    ∃ (S : Finset V) (F : Finset E),
      Disjoint F D ∧ M.IsConnectedXJoin X (Finset.univ.filter fun v : V => 4 ≤ M.degree v) S F := by
  set W := Finset.univ.filter fun v : V => 4 ≤ M.degree v
  by_cases hW1 : W.card ≤ 1
  · exact shortcut_card_le_one M W X hXW hEvenX hW1 D
  have hW2 : 2 ≤ W.card := by omega
  -- Let `V₄ := {v : V // 4 ≤ M.degree v}`!
  let V₄ := {v : V // 4 ≤ M.degree v}
  have hV4_ne : Nonempty V₄ := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    exact ⟨⟨w, (Finset.mem_filter.mp hw).2⟩⟩
  -- **Claim 3:** Every neighbor of a degree-3 vertex has degree `≥ 5` (hence `∈ V₄`),
  -- and every edge incident to a degree-3 vertex `v` is uniquely determined by its other endpoint!
  have hdeg3_nbr5 : ∀ {v w : V} {e : E}, M.degree v = 3 → M.ends e = s(v, w) → 5 ≤ M.degree w := by
    intro v w e hv3 he
    have := (degree_add_ge_of_weight6 hL hW6 he).2
    omega
  have hedge_unique_of_deg3 : ∀ {v w : V} {e₁ e₂ : E}, M.degree v = 3 →
      M.ends e₁ = s(v, w) → M.ends e₂ = s(v, w) → e₁ = e₂ := by
    intro v w e₁ e₂ hv3 h1 h2
    exact Finset.card_le_one.mp (hdeg3_simple v hv3 w) e₁ (mem_parEdges.mpr h1) e₂ (mem_parEdges.mpr h2)
  -- For a degree-3 vertex `v`, its neighbor set in `V₄` via edges outside a subset `D0` has card `(M.incEdges v \ D0).card`!
  have hnbr_card : ∀ (v : V) (hv3 : M.degree v = 3) (D0 : Finset E),
      (Finset.univ.filter fun u : V₄ => ∃ e : E, e ∉ D0 ∧ M.ends e = s(v, u.1)).card =
      (M.incEdges v \ D0).card := by
    intro v hv3 D0
    refine Finset.card_bij
      (fun u hu => Classical.choose (Finset.mem_filter.mp hu).2)
      (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ heq => ?_) (fun e he => ?_)
    · have hsp := Classical.choose_spec (Finset.mem_filter.mp hu).2
      exact Finset.mem_sdiff.mpr ⟨mem_incEdges.mpr (by rw [hsp.2]; exact Sym2.mem_mk_left _ _), hsp.1⟩
    · have h1 := (Classical.choose_spec (Finset.mem_filter.mp hu₁).2).2
      have h2 := (Classical.choose_spec (Finset.mem_filter.mp hu₂).2).2
      rw [heq] at h1
      have hv_ne2 : v ≠ u₂.1 := hL.ne_of_ends h2
      rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨_, h'⟩ | ⟨h', _⟩
      · exact Subtype.ext h'
      · exact absurd h' hv_ne2
    · rw [Finset.mem_sdiff] at he
      have hve : v ∈ M.ends e := mem_incEdges.mp he.1
      obtain ⟨w, hwe, _⟩ := exists_other_end hL hve
      have hw4 : 4 ≤ M.degree w := by have := hdeg3_nbr5 hv3 hwe; omega
      have hmem : (⟨w, hw4⟩ : V₄) ∈ Finset.univ.filter fun u : V₄ => ∃ f : E, f ∉ D0 ∧ M.ends f = s(v, u.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he.2, hwe⟩
      refine ⟨⟨w, hw4⟩, hmem, ?_⟩
      exact hedge_unique_of_deg3 hv3 (Classical.choose_spec (Finset.mem_filter.mp hmem).2).2 hwe
  -- For any `e : E` with both endpoints in `V₄`, the endpoints in `V₄` have card `2`!
  have h2edge_card : ∀ (e : E) (_he4 : ∀ u ∈ M.ends e, 4 ≤ M.degree u),
      (Finset.univ.filter fun u : V₄ => u.1 ∈ M.ends e).card = 2 := by
    intro e he4
    obtain ⟨a, b, h⟩ : ∃ a b, M.ends e = s(a, b) := by
      induction M.ends e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
    have hab : a ≠ b := hL.ne_of_ends h
    have ha4 : 4 ≤ M.degree a := he4 a (by rw [h]; exact Sym2.mem_mk_left _ _)
    have hb4 : 4 ≤ M.degree b := he4 b (by rw [h]; exact Sym2.mem_mk_right _ _)
    have hset : (Finset.univ.filter fun u : V₄ => u.1 ∈ M.ends e) = {⟨a, ha4⟩, ⟨b, hb4⟩} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, Sym2.mem_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (hu | hu)
        · exact Or.inl (Subtype.ext hu)
        · exact Or.inr (Subtype.ext hu)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    rw [hset, Finset.card_pair (fun heq => hab (congrArg Subtype.val heq))]
  -- Define `H : Hypergraph3 V₄ E_H`!
  let E_H := {e : E // ∀ u ∈ M.ends e, 4 ≤ M.degree u} ⊕ {v : V // M.degree v = 3}
  let H : Hypergraph3 V₄ E_H :=
    { verts := fun ed => match ed with
        | Sum.inl e => Finset.univ.filter fun u : V₄ => u.1 ∈ M.ends e.1
        | Sum.inr v => Finset.univ.filter fun u : V₄ => ∃ e : E, M.ends e = s(v.1, u.1)
      card_verts := fun ed => match ed with
        | Sum.inl e => Or.inl (h2edge_card e.1 e.2)
        | Sum.inr v => Or.inr (by
            have := hnbr_card v.1 v.2 ∅
            simpa [M.card_incEdges v.1, v.2] using this) }
  -- **Claim 4:** `H.IsKEdgeConnected 4` AND `H.NoThreeEdgeInCutOfSize 4`!
  -- First prove exact cut bijection: for every `A : Finset V₄`, extending `A` to `A_M` gives `(H.cutEdges A).card = (M.cutEdges A_M).card`!
  have hcut_claim4 : H.IsKEdgeConnected 4 ∧ H.NoThreeEdgeInCutOfSize 4 := by
    have hcore : ∀ (A : Finset V₄), A.Nonempty → A ≠ Finset.univ →
        4 ≤ (H.cutEdges A).card ∧
        ((H.cutEdges A).card = 4 → ∀ ed ∈ H.cutEdges A, (H.verts ed).card ≠ 3) := by
      intro A hAne hAnu
      let emb4 : V₄ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      let A_M : Finset V := A.map emb4 ∪
        Finset.univ.filter (fun v : V => ∃ hv3 : M.degree v = 3,
          2 ≤ (H.verts (Sum.inr ⟨v, hv3⟩) ∩ A).card)
      have hmem_AM_4 : ∀ u : V₄, u.1 ∈ A_M ↔ u ∈ A := by
        intro u
        simp only [A_M, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, emb4, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨u', hu', heq⟩ | ⟨hv3, _⟩)
          · exact Subtype.ext heq ▸ hu'
          · have := u.2; omega
        · intro hu; exact Or.inl ⟨u, hu, rfl⟩
      have hmem_AM_3 : ∀ (v : V) (hv3 : M.degree v = 3),
          v ∈ A_M ↔ 2 ≤ (H.verts (Sum.inr ⟨v, hv3⟩) ∩ A).card := by
        intro v hv3
        simp only [A_M, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, emb4, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨u', _, heq⟩ | ⟨_, h2⟩)
          · have := u'.2; rw [heq] at this; omega
          · exact h2
        · intro h2; exact Or.inr ⟨hv3, h2⟩
      -- Map each edge `ed ∈ H.cutEdges A` bijectively to its cut edge in `M.cutEdges A_M`!
      have hcut_3_ex : ∀ (v : {v : V // M.degree v = 3}), Sum.inr v ∈ H.cutEdges A →
          ∃! e : E, e ∈ M.cutEdges A_M ∧ v.1 ∈ M.ends e := by
        rintro ⟨v, hv3⟩ hv_cut
        have hcard3 : (H.verts (Sum.inr ⟨v, hv3⟩)).card = 3 := by
          have := hnbr_card v hv3 ∅; simpa [H, M.card_incEdges v, hv3] using this
        simp only [Hypergraph3.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hv_cut
        obtain ⟨⟨u₁, hu₁v, hu₁A⟩, ⟨u₂, hu₂v, hu₂nA⟩⟩ := hv_cut
        have hk_pos : 1 ≤ (H.verts (Sum.inr ⟨v, hv3⟩) ∩ A).card :=
          Finset.card_pos.mpr ⟨u₁, Finset.mem_inter.mpr ⟨hu₁v, hu₁A⟩⟩
        have hk_lt3 : (H.verts (Sum.inr ⟨v, hv3⟩) ∩ A).card < 3 :=
          lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, fun h => hu₂nA (Finset.mem_inter.mp (h ▸ hu₂v)).2⟩))
            (le_of_eq hcard3)
        by_cases hk1 : (H.verts (Sum.inr ⟨v, hv3⟩) ∩ A).card = 1
        · have hv_nAM : v ∉ A_M := by rw [hmem_AM_3 v hv3]; omega
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hk1
          have hu_in : u ∈ H.verts (Sum.inr ⟨v, hv3⟩) ∩ A := by rw [hu_eq]; exact Finset.mem_singleton_self u
          obtain ⟨huv, huA⟩ := Finset.mem_inter.mp hu_in
          obtain ⟨e, he⟩ := (Finset.mem_filter.mp huv).2
          refine ⟨e, ⟨?_, by rw [he]; exact Sym2.mem_mk_left _ _⟩, ?_⟩
          · exact mem_cutEdges.mpr ⟨u.1, v, he.trans Sym2.eq_swap, (hmem_AM_4 u).mpr huA, hv_nAM⟩
          · intro f ⟨hf_cut, hvf⟩
            obtain ⟨a, b, hab, haAM, hbAM⟩ := mem_cutEdges.mp hf_cut
            have hw : ∃ w, M.ends f = s(v, w) ∧ w ∈ A_M := by
              rw [hab, Sym2.mem_iff] at hvf
              rcases hvf with rfl | rfl
              · exact absurd haAM hv_nAM
              · exact ⟨a, hab.trans Sym2.eq_swap, haAM⟩
            obtain ⟨w, hfw, hwAM⟩ := hw
            have hw4 : 4 ≤ M.degree w := by have := hdeg3_nbr5 hv3 hfw; omega
            have hwA : (⟨w, hw4⟩ : V₄) ∈ A := (hmem_AM_4 ⟨w, hw4⟩).mp hwAM
            have hwu : (⟨w, hw4⟩ : V₄) = u := by
              have hm : (⟨w, hw4⟩ : V₄) ∈ H.verts (Sum.inr ⟨v, hv3⟩) ∩ A :=
                Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hfw⟩, hwA⟩
              rw [hu_eq, Finset.mem_singleton] at hm; exact hm
            have hwu_val : w = u.1 := congrArg Subtype.val hwu
            exact hedge_unique_of_deg3 hv3 (by rw [hfw, hwu_val]) he
        · have hk2 : (H.verts (Sum.inr ⟨v, hv3⟩) ∩ A).card = 2 := by omega
          have hv_AM : v ∈ A_M := (hmem_AM_3 v hv3).mpr (by omega)
          have hsdiff1 : (H.verts (Sum.inr ⟨v, hv3⟩) \ A).card = 1 := by
            have := Finset.card_sdiff_add_card_inter (H.verts (Sum.inr ⟨v, hv3⟩)) A; omega
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsdiff1
          have hu_in : u ∈ H.verts (Sum.inr ⟨v, hv3⟩) \ A := by rw [hu_eq]; exact Finset.mem_singleton_self u
          obtain ⟨huv, hunA⟩ := Finset.mem_sdiff.mp hu_in
          obtain ⟨e, he⟩ := (Finset.mem_filter.mp huv).2
          refine ⟨e, ⟨?_, by rw [he]; exact Sym2.mem_mk_left _ _⟩, ?_⟩
          · exact mem_cutEdges.mpr ⟨v, u.1, he, hv_AM, fun h => hunA ((hmem_AM_4 u).mp h)⟩
          · intro f ⟨hf_cut, hvf⟩
            obtain ⟨a, b, hab, haAM, hbAM⟩ := mem_cutEdges.mp hf_cut
            have hw : ∃ w, M.ends f = s(v, w) ∧ w ∉ A_M := by
              rw [hab, Sym2.mem_iff] at hvf
              rcases hvf with rfl | rfl
              · exact ⟨b, hab, hbAM⟩
              · exact absurd hv_AM hbAM
            obtain ⟨w, hfw, hwnAM⟩ := hw
            have hw4 : 4 ≤ M.degree w := by have := hdeg3_nbr5 hv3 hfw; omega
            have hwnA : (⟨w, hw4⟩ : V₄) ∉ A := fun h => hwnAM ((hmem_AM_4 ⟨w, hw4⟩).mpr h)
            have hwu : (⟨w, hw4⟩ : V₄) = u := by
              have hm : (⟨w, hw4⟩ : V₄) ∈ H.verts (Sum.inr ⟨v, hv3⟩) \ A :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hfw⟩, hwnA⟩
              rw [hu_eq, Finset.mem_singleton] at hm; exact hm
            have hwu_val : w = u.1 := congrArg Subtype.val hwu
            exact hedge_unique_of_deg3 hv3 (by rw [hfw, hwu_val]) he
      -- Bijection `(H.cutEdges A).card = (M.cutEdges A_M).card`!
      have hcut_eq : (H.cutEdges A).card = (M.cutEdges A_M).card := by
        refine Finset.card_bij
          (fun ed hed => match ed with
            | Sum.inl e => e.1
            | Sum.inr v => Classical.choose (hcut_3_ex v hed))
          (fun ed hed => ?_) (fun ed₁ hed₁ ed₂ hed₂ heq => ?_) (fun e he => ?_)
        · rcases ed with ⟨e, he4⟩ | v
          · simp only [Hypergraph3.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, H] at hed
            obtain ⟨⟨u₁, hu₁e, hu₁A⟩, ⟨u₂, hu₂e, hu₂nA⟩⟩ := hed
            have hu12 : u₁.1 ≠ u₂.1 := fun h => hu₂nA (Subtype.ext h ▸ hu₁A)
            have hend : M.ends e = s(u₁.1, u₂.1) := ends_eq_pair_of_mem hu12 hu₁e hu₂e
            exact mem_cutEdges.mpr ⟨u₁.1, u₂.1, hend,
              (hmem_AM_4 u₁).mpr hu₁A, fun h => hu₂nA ((hmem_AM_4 u₂).mp h)⟩
          · exact (Classical.choose_spec (hcut_3_ex v hed)).1.1
        · rcases ed₁ with ⟨e₁, he₁4⟩ | v₁ <;> rcases ed₂ with ⟨e₂, he₂4⟩ | v₂
          · dsimp only at heq; exact congrArg Sum.inl (Subtype.ext heq)
          · exfalso; dsimp only at heq
            have hv2m := (Classical.choose_spec (hcut_3_ex v₂ hed₂)).1.2
            rw [← heq] at hv2m
            have := he₁4 v₂.1 hv2m; have := v₂.2; omega
          · exfalso; dsimp only at heq
            have hv1m := (Classical.choose_spec (hcut_3_ex v₁ hed₁)).1.2
            rw [heq] at hv1m
            have := he₂4 v₁.1 hv1m; have := v₁.2; omega
          · dsimp only at heq
            have h1 := (Classical.choose_spec (hcut_3_ex v₁ hed₁)).1.2
            have h2 := (Classical.choose_spec (hcut_3_ex v₂ hed₂)).1.2
            rw [heq] at h1
            by_cases h12 : v₁.1 = v₂.1
            · exact congrArg Sum.inr (Subtype.ext h12)
            · exfalso
              have hend0 : M.ends (Classical.choose (hcut_3_ex v₂ hed₂)) = s(v₁.1, v₂.1) :=
                ends_eq_pair_of_mem h12 h1 h2
              have := hdeg3_nbr5 v₁.2 hend0; have := v₂.2; omega
        · obtain ⟨a, b, hab, haAM, hbAM⟩ := mem_cutEdges.mp he
          by_cases ha4 : 4 ≤ M.degree a
          · by_cases hb4 : 4 ≤ M.degree b
            · have he4 : ∀ u ∈ M.ends e, 4 ≤ M.degree u := by
                intro u hu; rw [hab, Sym2.mem_iff] at hu; rcases hu with rfl | rfl; exact ha4; exact hb4
              have hmem : Sum.inl ⟨e, he4⟩ ∈ H.cutEdges A := by
                simp only [Hypergraph3.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, H]
                exact ⟨⟨⟨a, ha4⟩, by rw [hab]; exact Sym2.mem_mk_left _ _, (hmem_AM_4 ⟨a, ha4⟩).mp haAM⟩,
                  ⟨⟨b, hb4⟩, by rw [hab]; exact Sym2.mem_mk_right _ _, fun h => hbAM ((hmem_AM_4 ⟨b, hb4⟩).mpr h)⟩⟩
              exact ⟨Sum.inl ⟨e, he4⟩, hmem, rfl⟩
            · have hb3 : M.degree b = 3 := by have := hdeg3 b; omega
              have hmem : Sum.inr ⟨b, hb3⟩ ∈ H.cutEdges A := by
                have hk_lt2 : (H.verts (Sum.inr ⟨b, hb3⟩) ∩ A).card < 2 := by
                  by_contra hge; exact hbAM ((hmem_AM_3 b hb3).mpr (by omega))
                have ha_in : (⟨a, ha4⟩ : V₄) ∈ H.verts (Sum.inr ⟨b, hb3⟩) ∩ A :=
                  Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hab.trans Sym2.eq_swap⟩,
                    (hmem_AM_4 ⟨a, ha4⟩).mp haAM⟩
                have hcard3 : (H.verts (Sum.inr ⟨b, hb3⟩)).card = 3 := by
                  have := hnbr_card b hb3 ∅; simpa [H, M.card_incEdges b, hb3] using this
                have hex_out : (H.verts (Sum.inr ⟨b, hb3⟩) \ A).Nonempty :=
                  Finset.card_pos.mp (by have := Finset.card_sdiff_add_card_inter (H.verts (Sum.inr ⟨b, hb3⟩)) A; omega)
                obtain ⟨u₂, hu₂⟩ := hex_out
                simp only [Hypergraph3.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨⟨⟨a, ha4⟩, (Finset.mem_inter.mp ha_in).1, (Finset.mem_inter.mp ha_in).2⟩,
                  ⟨u₂, (Finset.mem_sdiff.mp hu₂).1, (Finset.mem_sdiff.mp hu₂).2⟩⟩
              refine ⟨Sum.inr ⟨b, hb3⟩, hmem, ?_⟩
              exact ((Classical.choose_spec (hcut_3_ex ⟨b, hb3⟩ hmem)).2 e
                ⟨he, by rw [hab]; exact Sym2.mem_mk_right _ _⟩).symm
          · have ha3 : M.degree a = 3 := by have := hdeg3 a; omega
            have hb4 : 4 ≤ M.degree b := by have := hdeg3_nbr5 ha3 hab; omega
            have hmem : Sum.inr ⟨a, ha3⟩ ∈ H.cutEdges A := by
              have hk_ge2 : 2 ≤ (H.verts (Sum.inr ⟨a, ha3⟩) ∩ A).card := (hmem_AM_3 a ha3).mp haAM
              obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (H.verts (Sum.inr ⟨a, ha3⟩) ∩ A).card)
              simp only [Hypergraph3.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨⟨u₁, (Finset.mem_inter.mp hu₁).1, (Finset.mem_inter.mp hu₁).2⟩,
                ⟨⟨b, hb4⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hab⟩,
                  fun h => hbAM ((hmem_AM_4 ⟨b, hb4⟩).mpr h)⟩⟩
            refine ⟨Sum.inr ⟨a, ha3⟩, hmem, ?_⟩
            exact ((Classical.choose_spec (hcut_3_ex ⟨a, ha3⟩ hmem)).2 e
              ⟨he, by rw [hab]; exact Sym2.mem_mk_left _ _⟩).symm
      -- Now prove `4 ≤ (M.cutEdges A_M).card` and no `3`-edge if `= 4`!
      rw [hcut_eq]
      obtain ⟨a₀, ha₀⟩ := hAne
      have hex_b0 : ∃ b₀ : V₄, b₀ ∉ A := by
        by_contra hall; push Not at hall
        exact hAnu (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨b₀, hb₀⟩ := hex_b0
      by_cases hind : (M.inducedEdges A_M).Nonempty
      · by_cases hout : (M.outsideEdges A_M).Nonempty
        · have h5 := hEss5.2 A_M hind hout
          exact ⟨by omega, fun h4 => by omega⟩
        · -- `outsideEdges A_M = ∅`: every edge incident to `b₀.1` crosses `A_M`!
          have hb0_nAM : b₀.1 ∉ A_M := fun h => hb₀ ((hmem_AM_4 b₀).mp h)
          have hsub : M.incEdges b₀.1 ⊆ M.cutEdges A_M := by
            intro e he
            have hb_in : b₀.1 ∈ M.ends e := mem_incEdges.mp he
            obtain ⟨w, hwe, _⟩ := exists_other_end hL hb_in
            have hwAM : w ∈ A_M := by
              by_contra hwnAM
              apply hout
              exact ⟨e, mem_outsideEdges.mpr fun t ht => by
                rw [hwe, Sym2.mem_iff] at ht; rcases ht with rfl | rfl; exact hb0_nAM; exact hwnAM⟩
            exact mem_cutEdges.mpr ⟨w, b₀.1, hwe.trans Sym2.eq_swap, hwAM, hb0_nAM⟩
          have h4_le : 4 ≤ (M.cutEdges A_M).card :=
            b₀.2.trans (by rw [← M.card_incEdges b₀.1]; exact Finset.card_le_card hsub)
          refine ⟨h4_le, fun h4 ed hed h3 => ?_⟩
          rcases ed with ⟨e, he4⟩ | v
          · have := h2edge_card e he4; change (Finset.univ.filter fun u : V₄ => u.1 ∈ M.ends e).card = 3 at h3; omega
          · have hdeg_b0 : M.degree b₀.1 = 4 := by
              have := Finset.card_le_card hsub; rw [M.card_incEdges b₀.1] at this; have := b₀.2; omega
            have heq_inc : M.incEdges b₀.1 = M.cutEdges A_M :=
              Finset.eq_of_subset_of_card_le hsub (by rw [M.card_incEdges b₀.1, hdeg_b0, h4])
            set ev := Classical.choose (hcut_3_ex v hed)
            have hev_cut : ev ∈ M.cutEdges A_M := (Classical.choose_spec (hcut_3_ex v hed)).1.1
            have hev_v : v.1 ∈ M.ends ev := (Classical.choose_spec (hcut_3_ex v hed)).1.2
            have hev_b : b₀.1 ∈ M.ends ev := mem_incEdges.mp (heq_inc.symm ▸ hev_cut)
            have hvb : v.1 ≠ b₀.1 := fun h => by have := v.2; rw [h] at this; omega
            have hend_ev : M.ends ev = s(v.1, b₀.1) := ends_eq_pair_of_mem hvb hev_v hev_b
            have := hdeg3_nbr5 v.2 hend_ev; omega
      · -- `inducedEdges A_M = ∅`: every edge incident to `a₀.1` crosses `A_M`!
        have ha0_AM : a₀.1 ∈ A_M := (hmem_AM_4 a₀).mpr ha₀
        have hsub : M.incEdges a₀.1 ⊆ M.cutEdges A_M := by
          intro e he
          have ha_in : a₀.1 ∈ M.ends e := mem_incEdges.mp he
          obtain ⟨w, hwe, _⟩ := exists_other_end hL ha_in
          have hwnAM : w ∉ A_M := by
            intro hwAM
            apply hind
            exact ⟨e, mem_inducedEdges.mpr fun t ht => by
              rw [hwe, Sym2.mem_iff] at ht; rcases ht with rfl | rfl; exact ha0_AM; exact hwAM⟩
          exact mem_cutEdges.mpr ⟨a₀.1, w, hwe, ha0_AM, hwnAM⟩
        have h4_le : 4 ≤ (M.cutEdges A_M).card :=
          a₀.2.trans (by rw [← M.card_incEdges a₀.1]; exact Finset.card_le_card hsub)
        refine ⟨h4_le, fun h4 ed hed h3 => ?_⟩
        rcases ed with ⟨e, he4⟩ | v
        · have := h2edge_card e he4; change (Finset.univ.filter fun u : V₄ => u.1 ∈ M.ends e).card = 3 at h3; omega
        · have hdeg_a0 : M.degree a₀.1 = 4 := by
            have := Finset.card_le_card hsub; rw [M.card_incEdges a₀.1] at this; have := a₀.2; omega
          have heq_inc : M.incEdges a₀.1 = M.cutEdges A_M :=
            Finset.eq_of_subset_of_card_le hsub (by rw [M.card_incEdges a₀.1, hdeg_a0, h4])
          set ev := Classical.choose (hcut_3_ex v hed)
          have hev_cut : ev ∈ M.cutEdges A_M := (Classical.choose_spec (hcut_3_ex v hed)).1.1
          have hev_v : v.1 ∈ M.ends ev := (Classical.choose_spec (hcut_3_ex v hed)).1.2
          have hev_a : a₀.1 ∈ M.ends ev := mem_incEdges.mp (heq_inc.symm ▸ hev_cut)
          have hva : v.1 ≠ a₀.1 := fun h => by have := v.2; rw [h] at this; omega
          have hend_ev : M.ends ev = s(v.1, a₀.1) := ends_eq_pair_of_mem hva hev_v hev_a
          have := hdeg3_nbr5 v.2 hend_ev; omega
    exact ⟨fun A h1 h2 => (hcore A h1 h2).1, fun A h1 h2 h4 ed hed h3 => (hcore A h1 h2).2 h4 ed hed h3⟩
  -- Define `H' : Hypergraph3 V₄ E_H'` (deleting `D` from `M`)!
  let E_H' := {e : E // (∀ u ∈ M.ends e, 4 ≤ M.degree u) ∧ e ∉ D} ⊕
    {v : V // M.degree v = 3 ∧ (M.incEdges v ∩ D).card ≤ 1}
  let H' : Hypergraph3 V₄ E_H' :=
    { verts := fun ed => match ed with
        | Sum.inl e => Finset.univ.filter fun u : V₄ => u.1 ∈ M.ends e.1
        | Sum.inr v => Finset.univ.filter fun u : V₄ => ∃ e : E, e ∉ D ∧ M.ends e = s(v.1, u.1)
      card_verts := fun ed => match ed with
        | Sum.inl e => Or.inl (h2edge_card e.1 e.2.1)
        | Sum.inr v => by
            have hc := hnbr_card v.1 v.2.1 D
            have hsd := Finset.card_sdiff_add_card_inter (M.incEdges v.1) D
            rw [M.card_incEdges v.1, v.2.1] at hsd
            have hle1 := v.2.2
            change (Finset.univ.filter fun u : V₄ => ∃ e : E, e ∉ D ∧ M.ends e = s(v.1, u.1)).card = 2 ∨
              (Finset.univ.filter fun u : V₄ => ∃ e : E, e ∉ D ∧ M.ends e = s(v.1, u.1)).card = 3
            omega }
  -- Apply `exists_anticonnected_quasitree_of_deficit H H' hcut_claim4.1 4 (by omega)`!
  have hEx_qt : ∃ π : Quasigraph H', π.IsQuasitree ∧ AnticonnectedOn H' π Finset.univ := by
    refine exists_anticonnected_quasitree_of_deficit H H' hcut_claim4.1 4 (by omega) ?_ ?_
    · -- Deficit ≤ 4 on any nontrivial partition `P : VPart V₄`:
      intro P _
      rw [(H.contract P).sum_degree, (H'.contract P).sum_degree]
      -- Rewrite contracted sums as sums over `E_H` and `E_H'` with `if Crosses P (verts ed) then ... else 0`:
      let cH : E_H → ℕ := fun ed => if Crosses P (H.verts ed) then (imageParts P (H.verts ed)).card else 0
      let cH' : E_H' → ℕ := fun ed => if Crosses P (H'.verts ed) then (imageParts P (H'.verts ed)).card else 0
      have hsum_H : (∑ ed : {e : E_H // Crosses P (H.verts e)}, ((H.contract P).verts ed).card) = ∑ ed : E_H, cH ed := by
        rw [← Finset.sum_filter (p := fun ed : E_H => Crosses P (H.verts ed))]
        exact (Finset.sum_subtype (Finset.univ.filter fun ed : E_H => Crosses P (H.verts ed))
          (fun _ => by simp) (fun ed => (imageParts P (H.verts ed)).card)).symm
      have hsum_H' : (∑ ed : {e : E_H' // Crosses P (H'.verts e)}, ((H'.contract P).verts ed).card) = ∑ ed : E_H', cH' ed := by
        rw [← Finset.sum_filter (p := fun ed : E_H' => Crosses P (H'.verts ed))]
        exact (Finset.sum_subtype (Finset.univ.filter fun ed : E_H' => Crosses P (H'.verts ed))
          (fun _ => by simp) (fun ed => (imageParts P (H'.verts ed)).card)).symm
      rw [hsum_H, hsum_H']
      -- Embed `E_H'` into `E_H` via `forget`:
      let forget : E_H' → E_H := fun ed => match ed with
        | Sum.inl ⟨e, he4, _⟩ => Sum.inl ⟨e, he4⟩
        | Sum.inr ⟨v, hv3, _⟩ => Sum.inr ⟨v, hv3⟩
      have hforget_inj : Function.Injective forget := by
        intro a b hab
        rcases a with ⟨e₁, _, _⟩ | ⟨v₁, _, _⟩ <;> rcases b with ⟨e₂, _, _⟩ | ⟨v₂, _, _⟩ <;>
          simp only [forget] at hab
        · cases hab; rfl
        · cases hab
        · cases hab
        · cases hab; rfl
      -- Define `c_ret : E_H → ℕ` (value of `cH'` if in range of `forget`, else `0`), and `d_cnt : E_H → ℕ` (edges of `D` owned by `ed`):
      let c_ret : E_H → ℕ := fun ed => match ed with
        | Sum.inl ⟨e, he4⟩ => if h : e ∉ D then cH' (Sum.inl ⟨e, he4, h⟩) else 0
        | Sum.inr ⟨v, hv3⟩ => if h : (M.incEdges v ∩ D).card ≤ 1 then cH' (Sum.inr ⟨v, hv3, h⟩) else 0
      let d_cnt : E_H → ℕ := fun ed => match ed with
        | Sum.inl ⟨e, _⟩ => if e ∈ D then 1 else 0
        | Sum.inr ⟨v, _⟩ => (M.incEdges v ∩ D).card
      -- (1) `∑ ed : E_H, c_ret ed = ∑ ed' : E_H', cH' ed'`!
      have hret_forget : ∀ ed' : E_H', c_ret (forget ed') = cH' ed' := by
        intro ed'
        rcases ed' with ⟨e, he4, heD⟩ | ⟨v, hv3, hvD⟩
        · simp [c_ret, forget, heD]
        · simp [c_ret, forget, hvD]
      have hret_eq : ∑ ed : E_H, c_ret ed = ∑ ed' : E_H', cH' ed' := by
        calc ∑ ed : E_H, c_ret ed
            = ∑ ed ∈ Finset.univ.image forget, c_ret ed := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun ed _ hnin => ?_
                rcases ed with ⟨e, he4⟩ | ⟨v, hv3⟩
                · by_cases heD : e ∉ D
                  · exact absurd (Finset.mem_image.mpr ⟨(Sum.inl ⟨e, he4, heD⟩ : E_H'), Finset.mem_univ _, rfl⟩) hnin
                  · simp [c_ret, heD]
                · by_cases hvD : (M.incEdges v ∩ D).card ≤ 1
                  · exact absurd (Finset.mem_image.mpr ⟨(Sum.inr ⟨v, hv3, hvD⟩ : E_H'), Finset.mem_univ _, rfl⟩) hnin
                  · simp [c_ret, hvD]
          _ = ∑ ed' : E_H', c_ret (forget ed') :=
                Finset.sum_image (fun a _ b _ h => hforget_inj h)
          _ = ∑ ed' : E_H', cH' ed' := Finset.sum_congr rfl fun ed' _ => hret_forget ed'
      -- (2) Pointwise bound: `cH ed ≤ c_ret ed + 2 * d_cnt ed` for every `ed : E_H`!
      have hpt : ∀ ed : E_H, cH ed ≤ c_ret ed + 2 * d_cnt ed := by
        intro ed
        rcases ed with ⟨e, he4⟩ | ⟨v, hv3⟩
        · by_cases heD : e ∈ D
          · have hle2 : cH (Sum.inl ⟨e, he4⟩) ≤ 2 := by
              dsimp only [cH]; split_ifs
              · exact (card_imageParts_le P _).trans (by rw [show (H.verts (Sum.inl ⟨e, he4⟩)).card = 2 from h2edge_card e he4])
              · omega
            simp only [c_ret, d_cnt, heD, not_true_eq_false, ↓reduceDIte, ↓reduceIte]; omega
          · simp only [c_ret, d_cnt, heD, not_false_eq_true, ↓reduceDIte, ↓reduceIte]
            change cH (Sum.inl ⟨e, he4⟩) ≤ cH' (Sum.inl ⟨e, he4, heD⟩) + 2 * 0
            dsimp only [cH, cH', H, H']; omega
        · by_cases hd0 : (M.incEdges v ∩ D).card = 0
          · have hvD : (M.incEdges v ∩ D).card ≤ 1 := by omega
            have hveq : H'.verts (Sum.inr ⟨v, hv3, hvD⟩) = H.verts (Sum.inr ⟨v, hv3⟩) := by
              ext u; simp only [H', H, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨e, _, he⟩; exact ⟨e, he⟩
              · rintro ⟨e, he⟩
                refine ⟨e, fun heD => ?_, he⟩
                have := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr
                  ⟨mem_incEdges.mpr (by rw [he]; exact Sym2.mem_mk_left _ _), heD⟩⟩
                omega
            have hret_v : c_ret (Sum.inr ⟨v, hv3⟩) = cH' (Sum.inr ⟨v, hv3, hvD⟩) := by
              dsimp only [c_ret]; exact dite_eq_left_of_eq_true (eq_true hvD)
            rw [hret_v]
            dsimp only [cH, cH', d_cnt]; rw [hveq]; omega
          · by_cases hd1 : (M.incEdges v ∩ D).card = 1
            · have hvD : (M.incEdges v ∩ D).card ≤ 1 := by omega
              have hret_v : c_ret (Sum.inr ⟨v, hv3⟩) = cH' (Sum.inr ⟨v, hv3, hvD⟩) := by
                dsimp only [c_ret]; exact dite_eq_left_of_eq_true (eq_true hvD)
              rw [hret_v]
              change cH (Sum.inr ⟨v, hv3⟩) ≤ cH' (Sum.inr ⟨v, hv3, hvD⟩) + 2 * (M.incEdges v ∩ D).card
              have h2d : 2 * (M.incEdges v ∩ D).card = 2 := by omega
              have hle3 : cH (Sum.inr ⟨v, hv3⟩) ≤ 3 := by
                dsimp only [cH]; split_ifs
                · exact (card_imageParts_le P _).trans (H.card_verts_le_three _)
                · omega
              by_cases hc3 : cH (Sum.inr ⟨v, hv3⟩) = 3
              · have hcard_H : (H.verts (Sum.inr ⟨v, hv3⟩)).card = 3 := by
                  have := hnbr_card v hv3 ∅; simpa [H, M.card_incEdges v, hv3] using this
                have hcard_H' : (H'.verts (Sum.inr ⟨v, hv3, hvD⟩)).card = 2 := by
                  have hc := hnbr_card v hv3 D
                  have hsd := Finset.card_sdiff_add_card_inter (M.incEdges v) D
                  rw [M.card_incEdges v, hv3, hd1] at hsd
                  change (Finset.univ.filter fun u : V₄ => ∃ e : E, e ∉ D ∧ M.ends e = s(v, u.1)).card = 2
                  omega
                have hsub_v : H'.verts (Sum.inr ⟨v, hv3, hvD⟩) ⊆ H.verts (Sum.inr ⟨v, hv3⟩) := by
                  intro u hu; simp only [H', H, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                  obtain ⟨e, _, he⟩ := hu; exact ⟨e, he⟩
                have himg3 : (imageParts P (H.verts (Sum.inr ⟨v, hv3⟩))).card = 3 := by
                  dsimp only [cH] at hc3; split_ifs at hc3
                  exact hc3
                have hinj_part : Set.InjOn P.part (H.verts (Sum.inr ⟨v, hv3⟩) : Set V₄) := by
                  have hcard_im : ((H.verts (Sum.inr ⟨v, hv3⟩)).image P.part).card = (H.verts (Sum.inr ⟨v, hv3⟩)).card := by
                    have hsub_im : imageParts P (H.verts (Sum.inr ⟨v, hv3⟩)) ⊆
                        Finset.univ.filter fun A : {C : Finset V₄ // C ∈ P.parts} =>
                          A.1 ∈ (H.verts (Sum.inr ⟨v, hv3⟩)).image P.part := by
                      intro A hA
                      simp only [imageParts, Finset.mem_filter, Finset.mem_attach, true_and] at hA
                      obtain ⟨u, hu⟩ := hA; simp only [Finset.mem_inter] at hu
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨u, hu.1, ?_⟩⟩
                      exact P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ u)) A.2 (P.mem_part_self.mpr (Finset.mem_univ u)) hu.2
                    have hle_im : (imageParts P (H.verts (Sum.inr ⟨v, hv3⟩))).card ≤
                        ((H.verts (Sum.inr ⟨v, hv3⟩)).image P.part).card := by
                      calc (imageParts P (H.verts (Sum.inr ⟨v, hv3⟩))).card
                          ≤ (Finset.univ.filter fun A : {C : Finset V₄ // C ∈ P.parts} =>
                              A.1 ∈ (H.verts (Sum.inr ⟨v, hv3⟩)).image P.part).card := Finset.card_le_card hsub_im
                        _ ≤ ((H.verts (Sum.inr ⟨v, hv3⟩)).image P.part).card := by
                              refine Finset.card_le_card_of_injOn Subtype.val (fun A hA => (Finset.mem_filter.mp hA).2)
                                (fun _ _ _ _ h => Subtype.ext h)
                    have hle2 := Finset.card_image_le (f := P.part) (s := H.verts (Sum.inr ⟨v, hv3⟩))
                    omega
                  exact Finset.injOn_of_card_image_eq hcard_im
                obtain ⟨u₁, u₂, hu12, hpair⟩ := Finset.card_eq_two.mp hcard_H'
                have hu1 : u₁ ∈ H'.verts (Sum.inr ⟨v, hv3, hvD⟩) := by rw [hpair]; exact Finset.mem_insert_self _ _
                have hu2 : u₂ ∈ H'.verts (Sum.inr ⟨v, hv3, hvD⟩) := by rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                have hp12 : P.part u₁ ≠ P.part u₂ := fun h => hu12 (hinj_part (hsub_v hu1) (hsub_v hu2) h)
                have hcross' : Crosses P (H'.verts (Sum.inr ⟨v, hv3, hvD⟩)) :=
                  ⟨P.part u₁, P.part_mem.mpr (Finset.mem_univ _), P.part u₂, P.part_mem.mpr (Finset.mem_univ _), hp12,
                    ⟨u₁, Finset.mem_inter.mpr ⟨hu1, P.mem_part_self.mpr (Finset.mem_univ _)⟩⟩,
                    ⟨u₂, Finset.mem_inter.mpr ⟨hu2, P.mem_part_self.mpr (Finset.mem_univ _)⟩⟩⟩
                have hge2' : 2 ≤ (imageParts P (H'.verts (Sum.inr ⟨v, hv3, hvD⟩))).card := by
                  let A₁ : {C : Finset V₄ // C ∈ P.parts} := ⟨P.part u₁, P.part_mem.mpr (Finset.mem_univ _)⟩
                  let A₂ : {C : Finset V₄ // C ∈ P.parts} := ⟨P.part u₂, P.part_mem.mpr (Finset.mem_univ _)⟩
                  have hA12 : A₁ ≠ A₂ := fun h => hp12 (congrArg Subtype.val h)
                  have hsub2 : ({A₁, A₂} : Finset _) ⊆ imageParts P (H'.verts (Sum.inr ⟨v, hv3, hvD⟩)) := by
                    intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
                    rcases hA with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, u₁, Finset.mem_inter.mpr ⟨hu1, P.mem_part_self.mpr (Finset.mem_univ _)⟩⟩
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, u₂, Finset.mem_inter.mpr ⟨hu2, P.mem_part_self.mpr (Finset.mem_univ _)⟩⟩
                  calc 2 = ({A₁, A₂} : Finset _).card := (Finset.card_pair hA12).symm
                    _ ≤ _ := Finset.card_le_card hsub2
                have hc'_ge2 : 2 ≤ cH' (Sum.inr ⟨v, hv3, hvD⟩) := by simp only [cH', hcross', ↓reduceIte]; exact hge2'
                omega
              · omega
            · have hge2 : 2 ≤ (M.incEdges v ∩ D).card := by omega
              have hle3 : cH (Sum.inr ⟨v, hv3⟩) ≤ 3 := by
                dsimp only [cH]; split_ifs
                · exact (card_imageParts_le P _).trans (H.card_verts_le_three _)
                · omega
              simp only [d_cnt]; omega
      -- (3) `∑ ed : E_H, d_cnt ed ≤ D.card ≤ 2` via pairwise-disjoint ownership subsets of `D`!
      let owned : E_H → Finset E := fun ed => match ed with
        | Sum.inl ⟨e, _⟩ => if e ∈ D then {e} else ∅
        | Sum.inr ⟨v, _⟩ => M.incEdges v ∩ D
      have howned_card : ∀ ed : E_H, (owned ed).card = d_cnt ed := fun ed => by
        rcases ed with ⟨e, _⟩ | ⟨v, _⟩
        · dsimp only [owned, d_cnt]; split_ifs <;> simp
        · rfl
      have howned_sub : ∀ ed : E_H, owned ed ⊆ D := fun ed => by
        rcases ed with ⟨e, _⟩ | ⟨v, _⟩
        · dsimp only [owned]; split_ifs with h
          · exact Finset.singleton_subset_iff.mpr h
          · exact Finset.empty_subset _
        · exact Finset.inter_subset_right
      have howned_pw : Set.PairwiseDisjoint (Finset.univ : Finset E_H) owned := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]; intro e hea heb
        rcases a with ⟨e₁, he₁4⟩ | ⟨v₁, hv₁3⟩ <;> rcases b with ⟨e₂, he₂4⟩ | ⟨v₂, hv₂3⟩
        · dsimp only [owned] at hea heb; split_ifs at hea heb
          · rw [Finset.mem_singleton] at hea heb; exact hab (congrArg Sum.inl (Subtype.ext (hea.symm.trans heb)))
          all_goals simp at hea heb
        · dsimp only [owned] at hea heb; split_ifs at hea
          · rw [Finset.mem_singleton] at hea; subst hea
            have hv2m : v₂ ∈ M.ends e := mem_incEdges.mp (Finset.mem_inter.mp heb).1
            have := he₁4 v₂ hv2m; omega
          · simp at hea
        · dsimp only [owned] at hea heb; split_ifs at heb
          · rw [Finset.mem_singleton] at heb; subst heb
            have hv1m : v₁ ∈ M.ends e := mem_incEdges.mp (Finset.mem_inter.mp hea).1
            have := he₂4 v₁ hv1m; omega
          · simp at heb
        · have hv1m : v₁ ∈ M.ends e := mem_incEdges.mp (Finset.mem_inter.mp hea).1
          have hv2m : v₂ ∈ M.ends e := mem_incEdges.mp (Finset.mem_inter.mp heb).1
          have hv12 : v₁ ≠ v₂ := fun h => hab (congrArg Sum.inr (Subtype.ext h))
          have hend : M.ends e = s(v₁, v₂) := ends_eq_pair_of_mem hv12 hv1m hv2m
          have := hdeg3_nbr5 hv₁3 hend; omega
      have hd_sum : ∑ ed : E_H, d_cnt ed ≤ 2 := by
        calc ∑ ed : E_H, d_cnt ed
            = ∑ ed : E_H, (owned ed).card := Finset.sum_congr rfl fun ed _ => (howned_card ed).symm
          _ = (Finset.univ.biUnion owned).card := (Finset.card_biUnion howned_pw).symm
          _ ≤ D.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun ed _ => howned_sub ed)
          _ ≤ 2 := hD
      calc ∑ ed : E_H, cH ed
          ≤ ∑ ed : E_H, (c_ret ed + 2 * d_cnt ed) := Finset.sum_le_sum fun ed _ => hpt ed
        _ = (∑ ed : E_H, c_ret ed) + 2 * (∑ ed : E_H, d_cnt ed) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (∑ ed' : E_H', cH' ed') + 4 := by rw [hret_eq]; omega
    · -- Every 3-hyperedge of `H'.contract P` has all incident classes of degree ≥ 5 in `H.contract P`!
      intro P hn2 e' h3 A hA
      rcases e' with ⟨⟨e, he4, _⟩ | ⟨v, hv3, hvD⟩, he_cross⟩
      · exfalso
        have hle := card_imageParts_le P (H'.verts (Sum.inl ⟨e, he4, ‹_›⟩))
        have h2 : (H'.verts (Sum.inl ⟨e, he4, ‹_›⟩)).card = 2 := h2edge_card e he4
        change (imageParts P (H'.verts (Sum.inl ⟨e, he4, ‹_›⟩))).card = 3 at h3
        omega
      · have hcard3' : (H'.verts (Sum.inr ⟨v, hv3, hvD⟩)).card = 3 := by
          have hle := H'.card_verts_le_three (Sum.inr ⟨v, hv3, hvD⟩)
          have hge : 3 ≤ (H'.verts (Sum.inr ⟨v, hv3, hvD⟩)).card := by
            have := card_imageParts_le P (H'.verts (Sum.inr ⟨v, hv3, hvD⟩))
            change (imageParts P (H'.verts (Sum.inr ⟨v, hv3, hvD⟩))).card = 3 at h3
            omega
          omega
        have hD0 : (M.incEdges v ∩ D).card = 0 := by
          have hc := hnbr_card v hv3 D
          have hsd := Finset.card_sdiff_add_card_inter (M.incEdges v) D
          rw [M.card_incEdges v, hv3] at hsd
          change (Finset.univ.filter fun u : V₄ => ∃ e : E, e ∉ D ∧ M.ends e = s(v, u.1)).card = 3 at hcard3'
          omega
        have hverts_eq : H'.verts (Sum.inr ⟨v, hv3, hvD⟩) = H.verts (Sum.inr ⟨v, hv3⟩) := by
          ext u; simp only [H', H, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨e, _, he⟩; exact ⟨e, he⟩
          · rintro ⟨e, he⟩
            refine ⟨e, fun heD => ?_, he⟩
            have hmem : e ∈ M.incEdges v ∩ D :=
              Finset.mem_inter.mpr ⟨mem_incEdges.mpr (by rw [he]; exact Sym2.mem_mk_left _ _), heD⟩
            have := Finset.card_pos.mpr ⟨e, hmem⟩; omega
        rw [H.degree_contract_eq_card_cutEdges P A]
        have hne_univ : A.1 ≠ Finset.univ := by
          intro huniv
          obtain ⟨B₁, hB₁, B₂, hB₂, hBne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.parts.card)
          obtain ⟨B, hB, hBA⟩ : ∃ B ∈ P.parts, B ≠ A.1 := by
            by_cases h1 : B₁ = A.1; exact ⟨B₂, hB₂, h1 ▸ hBne.symm⟩; exact ⟨B₁, hB₁, h1⟩
          obtain ⟨w, hw⟩ := P.nonempty_of_mem_parts hB
          exact hBA (P.eq_of_mem_parts hB A.2 hw (by rw [huniv]; exact Finset.mem_univ w))
        have hge4 : 4 ≤ (H.cutEdges A.1).card := hcut_claim4.1 A.1 (P.nonempty_of_mem_parts A.2) hne_univ
        have hv_in_cut : Sum.inr ⟨v, hv3⟩ ∈ H.cutEdges A.1 := by
          simp only [Hypergraph3.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hverts_eq]
          simp only [Hypergraph3.contract, imageParts, Finset.mem_filter, Finset.mem_attach, true_and] at hA
          obtain ⟨u, hu⟩ := hA; simp only [Finset.mem_inter] at hu
          refine ⟨⟨u, hu.1, hu.2⟩, ?_⟩
          obtain ⟨B₁, hB₁, B₂, hB₂, hBne, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := he_cross
          simp only [Finset.mem_inter] at hw₁ hw₂
          by_cases h1 : B₁ = A.1
          · exact ⟨w₂, hw₂.1, fun hw₂A => hBne (h1.trans (P.eq_of_mem_parts A.2 hB₂ hw₂A hw₂.2))⟩
          · exact ⟨w₁, hw₁.1, fun hw₁A => h1 (P.eq_of_mem_parts hB₁ A.2 hw₁.2 hw₁A)⟩
        have hne4 : (H.cutEdges A.1).card ≠ 4 := fun h4 =>
          hcut_claim4.2 A.1 (P.nonempty_of_mem_parts A.2) hne_univ h4 (Sum.inr ⟨v, hv3⟩) hv_in_cut (by rw [← hverts_eq]; exact hcard3')
        omega
  -- Step 2: Obtain anticonnected quasitree `π` in `H'` and connected `X₄`-join `(S_exp, F_exp)` in `H'.expand`!
  obtain ⟨π, hπTree, hπAnti⟩ := hEx_qt
  let X₄ : Finset V₄ := Finset.univ.filter fun u : V₄ => u.1 ∈ X
  have hX4_card : X₄.card = X.card := by
    refine Finset.card_bij (fun u _ => u.1)
      (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp (hXW hx)).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  have hEvenX4 : Even X₄.card := hX4_card ▸ hEvenX
  obtain ⟨S_exp, F_exp, hWS_exp, _, hFsub_exp, hConn_exp, hDeg_exp⟩ :=
    kaiser_vrana_even_quasitree_join π hπTree hπAnti X₄ hEvenX4
  -- Step 3: Push `(S_exp, F_exp)` back into `M - D` via `img : H'.ExpandEdge → Finset E`!
  let img : H'.ExpandEdge → Finset E := fun ed => match ed with
    | Sum.inl ⟨Sum.inl ⟨e, _, _⟩, _⟩ => {e}
    | Sum.inl ⟨Sum.inr ⟨v, _, _⟩, _⟩ => M.incEdges v \ D
    | Sum.inr ⟨⟨Sum.inl _, _⟩, _⟩ => ∅
    | Sum.inr ⟨⟨Sum.inr ⟨v, _, _⟩, _⟩, ⟨u, _⟩⟩ => parEdges M v u.1 \ D
  -- Helper: `Sum.inr ⟨Sum.inl _, h3⟩` is impossible since `Sum.inl` edges have card 2 ≠ 3!
  have hnot_inl3 : ∀ (e : {e : E // (∀ u ∈ M.ends e, 4 ≤ M.degree u) ∧ e ∉ D}),
      (H'.verts (Sum.inl e)).card ≠ 3 := fun ⟨e, he4, _⟩ h3 => by
    have := h2edge_card e he4; change (Finset.univ.filter fun u : V₄ => u.1 ∈ M.ends e).card = 3 at h3; omega
  -- Helper: for any `ed : H'.ExpandEdge`, `img ed` is disjoint from `D`!
  have himg_D : ∀ ed : H'.ExpandEdge, Disjoint (img ed) D := fun ed => by
    rcases ed with ⟨⟨e, _, heD⟩ | ⟨v, _, _⟩, _⟩ | ⟨⟨e | v, _⟩, _⟩
    · exact Finset.disjoint_singleton_left.mpr heD
    · exact Finset.sdiff_disjoint
    · exact Finset.disjoint_empty_left D
    · exact Finset.sdiff_disjoint
  -- Helper: `img` is pairwise disjoint across ALL `H'.ExpandEdge`!
  have himg_pw : Set.PairwiseDisjoint (Finset.univ : Finset H'.ExpandEdge) img := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]; intro e hea heb
    rcases a with ⟨⟨ea, hea4, heaD⟩ | ⟨va, hva3, hvaD⟩, ha2⟩ | ⟨⟨ea | ⟨va, hva3, hvaD⟩, ha3⟩, ⟨ua, hua⟩⟩
    · -- `a = Sum.inl (Sum.inl ea)`: `e = ea` has BOTH endpoints of degree ≥ 4!
      rw [Finset.mem_singleton] at hea; subst hea
      rcases b with ⟨⟨eb, _, _⟩ | ⟨vb, hvb3, _⟩, _⟩ | ⟨⟨_ | ⟨vb, hvb3, _⟩, _⟩, ⟨ub, _⟩⟩
      · rw [Finset.mem_singleton] at heb; subst heb; exact hab rfl
      · have := hea4 vb (mem_incEdges.mp (Finset.mem_sdiff.mp heb).1); omega
      · exact Finset.notMem_empty _ heb
      · have := hea4 vb (by rw [mem_parEdges.mp (Finset.mem_sdiff.mp heb).1]; exact Sym2.mem_mk_left _ _); omega
    · -- `a = Sum.inl (Sum.inr va)`: `e ∈ M.incEdges va \ D` and `(H'.verts (Sum.inr va)).card = 2`!
      have hva_in : va ∈ M.ends e := mem_incEdges.mp (Finset.mem_sdiff.mp hea).1
      rcases b with ⟨⟨eb, heb4, _⟩ | ⟨vb, hvb3, hvbD⟩, hb2⟩ | ⟨⟨_ | ⟨vb, hvb3, hvbD⟩, hb3⟩, ⟨ub, _⟩⟩
      · rw [Finset.mem_singleton] at heb; subst heb; have := heb4 va hva_in; omega
      · have hvb_in : vb ∈ M.ends e := mem_incEdges.mp (Finset.mem_sdiff.mp heb).1
        by_cases hvab : va = vb
        · subst hvab; exact hab rfl
        · have := hdeg3_nbr5 hva3 (ends_eq_pair_of_mem hvab hva_in hvb_in); omega
      · exact Finset.notMem_empty _ heb
      · have hvb_in : vb ∈ M.ends e := by rw [mem_parEdges.mp (Finset.mem_sdiff.mp heb).1]; exact Sym2.mem_mk_left _ _
        by_cases hvab : va = vb
        · subst hvab; omega
        · have := hdeg3_nbr5 hva3 (ends_eq_pair_of_mem hvab hva_in hvb_in); omega
    · exact Finset.notMem_empty _ hea
    · -- `a = Sum.inr ⟨Sum.inr va, ua⟩`: `M.ends e = s(va, ua.1)` and `(H'.verts (Sum.inr va)).card = 3`!
      have hea_e : M.ends e = s(va, ua.1) := mem_parEdges.mp (Finset.mem_sdiff.mp hea).1
      rcases b with ⟨⟨eb, heb4, _⟩ | ⟨vb, hvb3, _⟩, hb2⟩ | ⟨⟨_ | ⟨vb, hvb3, _⟩, hb3⟩, ⟨ub, _⟩⟩
      · rw [Finset.mem_singleton] at heb; subst heb
        have := heb4 va (by rw [hea_e]; exact Sym2.mem_mk_left _ _); omega
      · have hvb_in : vb ∈ M.ends e := mem_incEdges.mp (Finset.mem_sdiff.mp heb).1
        rw [hea_e, Sym2.mem_iff] at hvb_in
        rcases hvb_in with rfl | hEq
        · omega
        · have := ua.2; rw [← hEq] at this; omega
      · exact Finset.notMem_empty _ heb
      · have heb_e : M.ends e = s(vb, ub.1) := mem_parEdges.mp (Finset.mem_sdiff.mp heb).1
        rcases Sym2.eq_iff.mp (hea_e.symm.trans heb_e) with ⟨hv_eq, hu_eq⟩ | ⟨hbad, _⟩
        · subst hv_eq; have hua_eq : ua = ub := Subtype.ext hu_eq; subst hua_eq; exact hab rfl
        · have := ub.2; rw [← hbad] at this; omega
  let F : Finset E := F_exp.biUnion img
  let S : Finset V := W ∪ Finset.univ.filter fun v : V => ∃ e ∈ F, v ∈ M.ends e
  have hF_D : Disjoint F D := by
    rw [Finset.disjoint_left]; intro e he
    obtain ⟨ed, _, hed⟩ := Finset.mem_biUnion.mp he
    exact Finset.disjoint_left.mp (himg_D ed) hed
  refine ⟨S, F, hF_D, Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    exact ⟨w, Finset.mem_union_left _ hw⟩
  · intro e he v hv
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hv⟩)
  · -- Connectivity of `(S, F)`:
    -- Step A: Every `u₁, u₂ ∈ W` are connected in `(S, F)` by lifting a path in `(S_exp, F_exp)`!
    let liftV : H'.ExpandVert → V := fun w => match w with
      | Sum.inl u => u.1
      | Sum.inr ⟨Sum.inr v, _⟩ => v.1
      | Sum.inr ⟨Sum.inl _, _⟩ => Classical.arbitrary V
    have hstep_lift : ∀ a b : H'.ExpandVert,
        (∃ ed ∈ F_exp, H'.expand.ends ed = s(a, b)) →
        Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y))
          (liftV a) (liftV b) := by
      intro a b ⟨ed, hedF, hend⟩
      rcases ed with ⟨⟨e, he4, heD⟩ | ⟨v, hv3, hvD⟩, h2⟩ | ⟨⟨e | ⟨v, hv3, hvD⟩, h3⟩, ⟨u, hu⟩⟩
      · -- `ed = Sum.inl (Sum.inl e)`: `img ed = {e}`, 1-step in `(S, F)`!
        have heF : e ∈ F := Finset.mem_biUnion.mpr ⟨_, hedF, Finset.mem_singleton_self e⟩
        have hpair_eq : H'.expand.ends (Sum.inl ⟨Sum.inl ⟨e, he4, heD⟩, h2⟩) = s(a, b) := hend
        simp only [Hypergraph3.expand] at hpair_eq
        have ha_in : a ∈ Sym2.map Sum.inl (finsetPairSym2 (H'.verts (Sum.inl ⟨e, he4, heD⟩)) h2) := by
          rw [hpair_eq]; exact Sym2.mem_mk_left _ _
        have hb_in : b ∈ Sym2.map Sum.inl (finsetPairSym2 (H'.verts (Sum.inl ⟨e, he4, heD⟩)) h2) := by
          rw [hpair_eq]; exact Sym2.mem_mk_right _ _
        obtain ⟨ua, hua, rfl⟩ := Sym2.mem_map.mp ha_in
        obtain ⟨ub, hub, rfl⟩ := Sym2.mem_map.mp hb_in
        have hua_e : ua.1 ∈ M.ends e := (Finset.mem_filter.mp ((mem_finsetPairSym2 h2 ua).mp hua)).2
        have hub_e : ub.1 ∈ M.ends e := (Finset.mem_filter.mp ((mem_finsetPairSym2 h2 ub).mp hub)).2
        have huab : ua.1 ≠ ub.1 := fun h =>
          H'.expand_isLoopless.ne_of_ends hend (congrArg Sum.inl (Subtype.ext h))
        have he_ends : M.ends e = s(ua.1, ub.1) := ends_eq_pair_of_mem huab hua_e hub_e
        exact Relation.ReflTransGen.single ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ua.2⟩),
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ub.2⟩), e, heF, he_ends⟩
      · -- `ed = Sum.inl (Sum.inr v)`: `img ed = M.incEdges v \ D`, 2-step `ua.1 —(ea)— v —(eb)— ub.1` in `(S, F)`!
        simp only [Hypergraph3.expand] at hend
        have ha_in : a ∈ Sym2.map Sum.inl (finsetPairSym2 (H'.verts (Sum.inr ⟨v, hv3, hvD⟩)) h2) := by
          rw [hend]; exact Sym2.mem_mk_left _ _
        have hb_in : b ∈ Sym2.map Sum.inl (finsetPairSym2 (H'.verts (Sum.inr ⟨v, hv3, hvD⟩)) h2) := by
          rw [hend]; exact Sym2.mem_mk_right _ _
        obtain ⟨ua, hua, rfl⟩ := Sym2.mem_map.mp ha_in
        obtain ⟨ub, hub, rfl⟩ := Sym2.mem_map.mp hb_in
        obtain ⟨ea, heaD, hea_e⟩ := (Finset.mem_filter.mp ((mem_finsetPairSym2 h2 ua).mp hua)).2
        obtain ⟨eb, hebD, heb_e⟩ := (Finset.mem_filter.mp ((mem_finsetPairSym2 h2 ub).mp hub)).2
        have hea_F : ea ∈ F := Finset.mem_biUnion.mpr ⟨_, hedF, Finset.mem_sdiff.mpr
          ⟨mem_incEdges.mpr (by rw [hea_e]; exact Sym2.mem_mk_left _ _), heaD⟩⟩
        have heb_F : eb ∈ F := Finset.mem_biUnion.mpr ⟨_, hedF, Finset.mem_sdiff.mpr
          ⟨mem_incEdges.mpr (by rw [heb_e]; exact Sym2.mem_mk_left _ _), hebD⟩⟩
        have hvS : v ∈ S := Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ea, hea_F, by rw [hea_e]; exact Sym2.mem_mk_left _ _⟩)
        have huaS : ua.1 ∈ S := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ua.2⟩)
        have hubS : ub.1 ∈ S := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ub.2⟩)
        exact (Relation.ReflTransGen.single ⟨huaS, hvS, ea, hea_F, hea_e.trans Sym2.eq_swap⟩).trans
          (Relation.ReflTransGen.single ⟨hvS, hubS, eb, heb_F, heb_e⟩)
      · exact False.elim (hnot_inl3 e h3)
      · -- `ed = Sum.inr ⟨Sum.inr v, u⟩`: `img ed = parEdges M v u.1 \ D` (nonempty!), 1-step in `(S, F)`!
        obtain ⟨e, heD, he_e⟩ := (Finset.mem_filter.mp hu).2
        have heF : e ∈ F := Finset.mem_biUnion.mpr ⟨_, hedF, Finset.mem_sdiff.mpr ⟨mem_parEdges.mpr he_e, heD⟩⟩
        have hvS : v ∈ S := Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, e, heF, by rw [he_e]; exact Sym2.mem_mk_left _ _⟩)
        have huS : u.1 ∈ S := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
        simp only [Hypergraph3.expand] at hend
        rcases Sym2.eq_iff.mp hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Relation.ReflTransGen.single ⟨huS, hvS, e, heF, he_e.trans Sym2.eq_swap⟩
        · exact Relation.ReflTransGen.single ⟨hvS, huS, e, heF, he_e⟩
    have hW_conn : ∀ u₁ u₂ : V₄,
        Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y)) u₁.1 u₂.1 := by
      intro u₁ u₂
      have hu1S : (Sum.inl u₁ : H'.ExpandVert) ∈ S_exp :=
        hWS_exp (Finset.mem_map.mpr ⟨u₁, Finset.mem_univ _, rfl⟩)
      have hu2S : (Sum.inl u₂ : H'.ExpandVert) ∈ S_exp :=
        hWS_exp (Finset.mem_map.mpr ⟨u₂, Finset.mem_univ _, rfl⟩)
      have hgen : ∀ w : H'.ExpandVert,
          Relation.ReflTransGen (fun a b : H'.ExpandVert => a ∈ S_exp ∧ b ∈ S_exp ∧ ∃ ed ∈ F_exp, H'.expand.ends ed = s(a, b))
            (Sum.inl u₁) w →
          Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y))
            (liftV (Sum.inl u₁)) (liftV w) := by
        intro w hp
        induction hp with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih => exact ih.trans (hstep_lift _ _ hs.2.2)
      exact hgen (Sum.inl u₂) (hConn_exp (Sum.inl u₁) hu1S (Sum.inl u₂) hu2S)
    have hsym : ∀ {a b : V},
        Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y)) a b →
        Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y)) b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        exact Relation.ReflTransGen.head ⟨hs.2.1, hs.1, by
          obtain ⟨e, he, hEq⟩ := hs.2.2; exact ⟨e, he, hEq.trans Sym2.eq_swap⟩⟩ ih
    have hex_W : ∀ x ∈ S, ∃ u : V₄,
        Relation.ReflTransGen (fun a b : V => a ∈ S ∧ b ∈ S ∧ ∃ e ∈ F, M.ends e = s(a, b)) x u.1 := by
      intro x hx
      by_cases hx4 : 4 ≤ M.degree x
      · exact ⟨⟨x, hx4⟩, Relation.ReflTransGen.refl⟩
      · have hx3 : M.degree x = 3 := by have := hdeg3 x; omega
        have hxW : x ∉ W := fun h => hx4 (Finset.mem_filter.mp h).2
        rcases Finset.mem_union.mp hx with h | h
        · exact absurd h hxW
        · obtain ⟨e, heF, hxe⟩ := (Finset.mem_filter.mp h).2
          obtain ⟨w, hwe, _⟩ := exists_other_end hL hxe
          have hw4 : 4 ≤ M.degree w := by have := hdeg3_nbr5 hx3 hwe; omega
          exact ⟨⟨w, hw4⟩, Relation.ReflTransGen.single ⟨hx,
            Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw4⟩), e, heF, hwe⟩⟩
    intro x hx y hy
    obtain ⟨ux, hux⟩ := hex_W x hx
    obtain ⟨uy, huy⟩ := hex_W y hy
    exact hux.trans ((hW_conn ux uy).trans (hsym huy))
  · -- Subdegrees in `M`:
    have hdeg_biUnion : ∀ x : V, M.subDegree F x = ∑ ed ∈ F_exp, M.subDegree (img ed) x := by
      intro x
      simp only [Multigraph.subDegree_eq_card_filter, F, Finset.filter_biUnion]
      refine Finset.card_biUnion fun a ha b hb hab => ?_
      exact (himg_pw (Finset.mem_univ a) (Finset.mem_univ b) hab).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    intro x
    rw [hdeg_biUnion x]
    by_cases hx4 : 4 ≤ M.degree x
    · -- For `u := ⟨x, hx4⟩ : V₄`, `M.subDegree F x = H'.expand.subDegree F_exp (Sum.inl u)`!
      let u : V₄ := ⟨x, hx4⟩
      have hterm : ∀ ed ∈ F_exp, M.subDegree (img ed) x =
          if (Sum.inl u : H'.ExpandVert) ∈ H'.expand.ends ed then 1 else 0 := by
        intro ed _
        rw [Multigraph.subDegree_eq_card_filter]
        rcases ed with ⟨⟨e, he4, heD⟩ | ⟨v, hv3, hvD⟩, h2⟩ | ⟨⟨e | ⟨v, hv3, hvD⟩, h3⟩, ⟨u₀, hu₀⟩⟩
        · have hiff : (x ∈ M.ends e) ↔ (Sum.inl u : H'.ExpandVert) ∈ H'.expand.ends (Sum.inl ⟨Sum.inl ⟨e, he4, heD⟩, h2⟩) := by
            change (x ∈ M.ends e) ↔ (Sum.inl u : H'.ExpandVert) ∈ Sym2.map Sum.inl (finsetPairSym2 (H'.verts (Sum.inl ⟨e, he4, heD⟩)) h2)
            rw [Sym2.mem_map]
            constructor
            · intro h; exact ⟨u, (mem_finsetPairSym2 h2 u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), rfl⟩
            · rintro ⟨w, hw, heq⟩; have hwu : w = u := Sum.inl.inj heq; rw [hwu] at hw
              exact (Finset.mem_filter.mp ((mem_finsetPairSym2 h2 u).mp hw)).2
          dsimp only [img]
          by_cases hm : x ∈ M.ends e
          · simp only [Finset.filter_singleton, hm, hiff.mp hm, ↓reduceIte, Finset.card_singleton]
          · simp only [Finset.filter_singleton, hm, mt hiff.mpr hm, ↓reduceIte, Finset.card_empty]
        · have hiff : (∃ e ∈ M.incEdges v \ D, x ∈ M.ends e) ↔
              (Sum.inl u : H'.ExpandVert) ∈ H'.expand.ends (Sum.inl ⟨Sum.inr ⟨v, hv3, hvD⟩, h2⟩) := by
            change (∃ e ∈ M.incEdges v \ D, x ∈ M.ends e) ↔
              (Sum.inl u : H'.ExpandVert) ∈ Sym2.map Sum.inl (finsetPairSym2 (H'.verts (Sum.inr ⟨v, hv3, hvD⟩)) h2)
            rw [Sym2.mem_map]
            constructor
            · rintro ⟨e, he_sd, hxe⟩
              obtain ⟨hve_inc, heD⟩ := Finset.mem_sdiff.mp he_sd
              have hve : v ∈ M.ends e := mem_incEdges.mp hve_inc
              have hvx : v ≠ x := fun h => by subst h; omega
              refine ⟨u, (mem_finsetPairSym2 h2 u).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heD, ends_eq_pair_of_mem hvx hve hxe⟩), rfl⟩
            · rintro ⟨w, hw, heq⟩
              have hwu : w = u := Sum.inl.inj heq; rw [hwu] at hw
              obtain ⟨e, heD, he_e⟩ := (Finset.mem_filter.mp ((mem_finsetPairSym2 h2 u).mp hw)).2
              exact ⟨e, Finset.mem_sdiff.mpr ⟨mem_incEdges.mpr (by rw [he_e]; exact Sym2.mem_mk_left _ _), heD⟩,
                by rw [he_e]; exact Sym2.mem_mk_right _ _⟩
          have hle1 : ((M.incEdges v \ D).filter fun e => x ∈ M.ends e).card ≤ 1 := by
            have hsub : (M.incEdges v \ D).filter (fun e => x ∈ M.ends e) ⊆ parEdges M v x := by
              intro e he
              obtain ⟨he1, hxe⟩ := Finset.mem_filter.mp he
              have hve : v ∈ M.ends e := mem_incEdges.mp (Finset.mem_sdiff.mp he1).1
              have hvx : v ≠ x := fun h => by subst h; omega
              exact mem_parEdges.mpr (ends_eq_pair_of_mem hvx hve hxe)
            exact (Finset.card_le_card hsub).trans (hdeg3_simple v hv3 x)
          dsimp only [img]
          by_cases hm : ∃ e ∈ M.incEdges v \ D, x ∈ M.ends e
          · have hpos : 1 ≤ ((M.incEdges v \ D).filter fun e => x ∈ M.ends e).card := by
              obtain ⟨e, he1, he2⟩ := hm; exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he1, he2⟩⟩
            simp only [hiff.mp hm, ↓reduceIte]; omega
          · have h0 : ((M.incEdges v \ D).filter fun e => x ∈ M.ends e).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he hxe; exact hm ⟨e, he, hxe⟩
            simp only [mt hiff.mpr hm, ↓reduceIte]; exact h0
        · exact False.elim (hnot_inl3 e h3)
        · have hvx : v ≠ x := fun h => by subst h; omega
          have hcard1 : (parEdges M v u₀.1 \ D).card = 1 := by
            obtain ⟨e, heD, he_e⟩ := (Finset.mem_filter.mp hu₀).2
            have hpos : 1 ≤ (parEdges M v u₀.1 \ D).card :=
              Finset.card_pos.mpr ⟨e, Finset.mem_sdiff.mpr ⟨mem_parEdges.mpr he_e, heD⟩⟩
            have hle1 : (parEdges M v u₀.1 \ D).card ≤ 1 :=
              (Finset.card_le_card Finset.sdiff_subset).trans (hdeg3_simple v hv3 u₀.1)
            omega
          have hiff : u₀ = u ↔ (Sum.inl u : H'.ExpandVert) ∈ H'.expand.ends (Sum.inr ⟨⟨Sum.inr ⟨v, hv3, hvD⟩, h3⟩, ⟨u₀, hu₀⟩⟩) := by
            change u₀ = u ↔ (Sum.inl u : H'.ExpandVert) ∈ s(Sum.inl u₀, Sum.inr ⟨Sum.inr ⟨v, hv3, hvD⟩, h3⟩)
            rw [Sym2.mem_iff]
            exact ⟨fun h => Or.inl (congrArg Sum.inl h.symm), fun h => by
              rcases h with h1 | h2
              · exact (Sum.inl.inj h1).symm
              · exact absurd h2 Sum.inl_ne_inr⟩
          dsimp only [img]
          by_cases hu0 : u₀ = u
          · subst hu0
            rw [Finset.filter_eq_self.mpr (fun e he => by
              rw [mem_parEdges.mp (Finset.mem_sdiff.mp he).1]; exact Sym2.mem_mk_right _ _)]
            simp only [hiff.mp rfl, ↓reduceIte]; exact hcard1
          · have hux : u₀.1 ≠ x := fun h => hu0 (Subtype.ext h)
            rw [Finset.filter_eq_empty_iff.mpr (fun e he => by
              rw [mem_parEdges.mp (Finset.mem_sdiff.mp he).1, Sym2.mem_iff, not_or]
              exact ⟨hvx.symm, hux.symm⟩)]
            simp only [mt hiff.mpr hu0, ↓reduceIte, Finset.card_empty]
      have hsum_eq : ∑ ed ∈ F_exp, M.subDegree (img ed) x = H'.expand.subDegree F_exp (Sum.inl u) := by
        rw [Finset.sum_congr rfl hterm, Multigraph.subDegree_eq_card_filter, Finset.sum_boole, Nat.cast_id]
      rw [hsum_eq, hDeg_exp (Sum.inl u)]
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
        X₄, Finset.mem_filter, Finset.mem_univ, true_and, u]
    · -- `M.degree x = 3`: `x ∉ X`, so we show `Even (∑ ed ∈ F_exp, M.subDegree (img ed) x)`!
      have hx3 : M.degree x = 3 := by have := hdeg3 x; omega
      have hxnX : x ∉ X := fun h => hx4 (Finset.mem_filter.mp (hXW h)).2
      simp only [hxnX, iff_false, Nat.not_odd_iff_even]
      by_cases hxD1 : (M.incEdges x ∩ D).card ≤ 1
      · by_cases hxD0 : (M.incEdges x ∩ D).card = 0
        · -- Untouched degree-3 vertex: `∑ = H'.expand.subDegree F_exp (Sum.inr ⟨Sum.inr x, h3⟩)` (even!)
          have h3x : (H'.verts (Sum.inr ⟨x, hx3, hxD1⟩)).card = 3 := by
            have hc := hnbr_card x hx3 D
            have hsd := Finset.card_sdiff_add_card_inter (M.incEdges x) D
            rw [M.card_incEdges x, hx3, hxD0] at hsd
            change (Finset.univ.filter fun u : V₄ => ∃ e : E, e ∉ D ∧ M.ends e = s(x, u.1)).card = 3
            omega
          let vx : H'.ExpandVert := Sum.inr ⟨Sum.inr ⟨x, hx3, hxD1⟩, h3x⟩
          have hterm : ∀ ed ∈ F_exp, M.subDegree (img ed) x =
              if vx ∈ H'.expand.ends ed then 1 else 0 := by
            intro ed _
            rw [Multigraph.subDegree_eq_card_filter]
            rcases ed with ⟨⟨e, he4, heD⟩ | ⟨v, hv3, hvD⟩, h2⟩ | ⟨⟨e | ⟨v, hv3, hvD⟩, h3⟩, ⟨u₀, hu₀⟩⟩
            · have hnot1 : x ∉ M.ends e := fun hm => by have := he4 x hm; omega
              have hnot2 : vx ∉ H'.expand.ends (Sum.inl ⟨Sum.inl ⟨e, he4, heD⟩, h2⟩) := by
                simp [vx, Hypergraph3.expand]
              simp [img, hnot1, hnot2]
            · have hvx : v ≠ x := fun h => by subst h; omega
              have hnot1 : (M.incEdges v \ D).filter (fun e => x ∈ M.ends e) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro e he hxe
                have hve : v ∈ M.ends e := mem_incEdges.mp (Finset.mem_sdiff.mp he).1
                have := hdeg3_nbr5 hv3 (ends_eq_pair_of_mem hvx hve hxe); omega
              have hnot2 : vx ∉ H'.expand.ends (Sum.inl ⟨Sum.inr ⟨v, hv3, hvD⟩, h2⟩) := by
                simp [vx, Hypergraph3.expand]
              simp [img, hnot1, hnot2]
            · exact False.elim (hnot_inl3 e h3)
            · by_cases hvx : v = x
              · subst hvx
                have hcard1 : (parEdges M v u₀.1 \ D).card = 1 := by
                  obtain ⟨e, heD, he_e⟩ := (Finset.mem_filter.mp hu₀).2
                  have hpos : 1 ≤ (parEdges M v u₀.1 \ D).card :=
                    Finset.card_pos.mpr ⟨e, Finset.mem_sdiff.mpr ⟨mem_parEdges.mpr he_e, heD⟩⟩
                  have hle1 : (parEdges M v u₀.1 \ D).card ≤ 1 :=
                    (Finset.card_le_card Finset.sdiff_subset).trans (hdeg3_simple v hv3 u₀.1)
                  omega
                have hmem : vx ∈ H'.expand.ends (Sum.inr ⟨⟨Sum.inr ⟨v, hv3, hvD⟩, h3⟩, ⟨u₀, hu₀⟩⟩) := by
                  simp [vx, Hypergraph3.expand]
                dsimp only [img]
                rw [Finset.filter_eq_self.mpr (fun e he => by
                  rw [mem_parEdges.mp (Finset.mem_sdiff.mp he).1]; exact Sym2.mem_mk_left _ _)]
                simp [hmem, hcard1]
              · have hnot1 : (parEdges M v u₀.1 \ D).filter (fun e => x ∈ M.ends e) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro e he hxe
                  rw [mem_parEdges.mp (Finset.mem_sdiff.mp he).1, Sym2.mem_iff] at hxe
                  rcases hxe with h1 | h2
                  · exact hvx h1.symm
                  · have := u₀.2; rw [← h2] at this; omega
                have hnot2 : vx ∉ H'.expand.ends (Sum.inr ⟨⟨Sum.inr ⟨v, hv3, hvD⟩, h3⟩, ⟨u₀, hu₀⟩⟩) := by
                  intro hm
                  change vx ∈ s(Sum.inl u₀, Sum.inr ⟨Sum.inr ⟨v, hv3, hvD⟩, h3⟩) at hm
                  rw [Sym2.mem_iff] at hm
                  rcases hm with h1 | h2
                  · exact Sum.inl_ne_inr h1.symm
                  · have hsub := Sum.inr.inj h2
                    have he' : (Sum.inr ⟨x, hx3, hxD1⟩ : E_H') = Sum.inr ⟨v, hv3, hvD⟩ := congrArg Subtype.val hsub
                    exact hvx (congrArg Subtype.val (Sum.inr.inj he')).symm
                simp [img, hnot1, hnot2]
          have hsum_eq : ∑ ed ∈ F_exp, M.subDegree (img ed) x = H'.expand.subDegree F_exp vx := by
            rw [Finset.sum_congr rfl hterm, Multigraph.subDegree_eq_card_filter, Finset.sum_boole, Nat.cast_id]
          rw [hsum_eq, ← Nat.not_odd_iff_even, hDeg_exp vx]
          simp [vx]
        · -- `(M.incEdges x ∩ D).card = 1`: ONLY `ed₀ = Sum.inl ⟨Sum.inr x, h2x⟩` contributes `2` (all others `0`)!
          have hterm_even : ∀ ed ∈ F_exp, Even (M.subDegree (img ed) x) := by
            intro ed _
            rw [Multigraph.subDegree_eq_card_filter]
            rcases ed with ⟨⟨e, he4, _⟩ | ⟨v, hv3, hvD⟩, h2⟩ | ⟨⟨e | ⟨v, hv3, hvD⟩, h3⟩, ⟨u₀, _⟩⟩
            · have hnot1 : x ∉ M.ends e := fun hm => by have := he4 x hm; omega
              simp only [img, Finset.filter_singleton, hnot1, ↓reduceIte, Finset.card_empty]; exact ⟨0, rfl⟩
            · by_cases hvx : v = x
              · subst hvx
                dsimp only [img]
                rw [Finset.filter_eq_self.mpr (fun e he => mem_incEdges.mp (Finset.mem_sdiff.mp he).1)]
                have hsd := Finset.card_sdiff_add_card_inter (M.incEdges v) D
                rw [M.card_incEdges v, hv3] at hsd
                have h2card : (M.incEdges v \ D).card = 2 := by omega
                rw [h2card]; exact ⟨1, rfl⟩
              · have hnot1 : (M.incEdges v \ D).filter (fun e => x ∈ M.ends e) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]; intro e he hxe
                  have hve : v ∈ M.ends e := mem_incEdges.mp (Finset.mem_sdiff.mp he).1
                  have := hdeg3_nbr5 hv3 (ends_eq_pair_of_mem hvx hve hxe); omega
                simp [img, hnot1]
            · exact False.elim (hnot_inl3 e h3)
            · have hvx : v ≠ x := fun h => by
                subst h
                have hc := hnbr_card v hv3 D
                have hsd := Finset.card_sdiff_add_card_inter (M.incEdges v) D
                rw [M.card_incEdges v, hv3] at hsd
                change (Finset.univ.filter fun u : V₄ => ∃ e : E, e ∉ D ∧ M.ends e = s(v, u.1)).card = 3 at h3
                omega
              have hnot1 : (parEdges M v u₀.1 \ D).filter (fun e => x ∈ M.ends e) = ∅ := by
                rw [Finset.filter_eq_empty_iff]; intro e he hxe
                rw [mem_parEdges.mp (Finset.mem_sdiff.mp he).1, Sym2.mem_iff] at hxe
                rcases hxe with h1 | h2
                · exact hvx h1.symm
                · have := u₀.2; rw [← h2] at this; omega
              simp [img, hnot1]
          -- Sum of even numbers is even!
          have hsum_even : ∀ s : Finset H'.ExpandEdge, (∀ ed ∈ s, Even (M.subDegree (img ed) x)) →
              Even (∑ ed ∈ s, M.subDegree (img ed) x) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | @insert a s ha ih =>
              intro h; rw [Finset.sum_insert ha]
              exact (h a (Finset.mem_insert_self _ _)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
          exact hsum_even F_exp hterm_even
      · -- `2 ≤ (M.incEdges x ∩ D).card`: NO `ed ∈ F_exp` touches `x`, so sum = `0`!
        have h0 : ∑ ed ∈ F_exp, M.subDegree (img ed) x = 0 := by
          refine Finset.sum_eq_zero fun ed _ => ?_
          rw [Multigraph.subDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rcases ed with ⟨⟨e, he4, _⟩ | ⟨v, hv3, hvD⟩, _⟩ | ⟨⟨e | ⟨v, hv3, hvD⟩, h3⟩, ⟨u₀, _⟩⟩
          · intro f hf hfx; rw [Finset.mem_singleton] at hf; subst hf; have := he4 x hfx; omega
          · intro f hf hfx
            have hvx : v ≠ x := fun h => by subst h; omega
            have hve : v ∈ M.ends f := mem_incEdges.mp (Finset.mem_sdiff.mp hf).1
            have := hdeg3_nbr5 hv3 (ends_eq_pair_of_mem hvx hve hfx); omega
          · exact False.elim (hnot_inl3 e h3)
          · intro f hf hfx
            have hvx : v ≠ x := fun h => by subst h; omega
            rw [mem_parEdges.mp (Finset.mem_sdiff.mp hf).1, Sym2.mem_iff] at hfx
            rcases hfx with h1 | h2
            · exact hvx h1.symm
            · have := u₀.2; rw [← h2] at this; omega
        rw [h0]; exact ⟨0, rfl⟩

end BaseCaseHypergraph

/-! ### Section 4: Strong Induction & Main Multigraph Theorems (Proposition 22 & Section 9) -/

section InductionStep

/-- Helper: lift a `Sym2 V` whose elements satisfy `P` to `Sym2 {u : V // P u}`. -/
private noncomputable def liftSym2Sub {V : Type*} {P : V → Prop} [Nonempty {u : V // P u}]
    (s : Sym2 V) : Sym2 {u : V // P u} :=
  Sym2.map (fun u : V => if h : P u then ⟨u, h⟩ else Classical.arbitrary _) s

private theorem map_val_liftSym2Sub {V : Type*} {P : V → Prop} [Nonempty {u : V // P u}]
    (s : Sym2 V) (hs : ∀ u ∈ s, P u) :
    Sym2.map Subtype.val (liftSym2Sub (P := P) s) = s := by
  induction s using Sym2.ind with
  | _ a b =>
    have ha : P a := hs a (Sym2.mem_mk_left _ _)
    have hb : P b := hs b (Sym2.mem_mk_right _ _)
    simp [liftSym2Sub, Sym2.map_mk, ha, hb]

private theorem mem_liftSym2Sub {V : Type*} {P : V → Prop} [Nonempty {u : V // P u}]
    {s : Sym2 V} (hs : ∀ u ∈ s, P u) (u' : {u : V // P u}) :
    u' ∈ liftSym2Sub (P := P) s ↔ u'.1 ∈ s := by
  have hm := map_val_liftSym2Sub s hs
  constructor
  · intro h; rw [← hm]; exact Sym2.mem_map.mpr ⟨u', h, rfl⟩
  · intro h; rw [← hm] at h
    obtain ⟨w', hw', heq⟩ := Sym2.mem_map.mp h
    exact (Subtype.ext heq) ▸ hw'

/-- Any multigraph with `MinEdgeWeightGe 6` and at least one edge has `5 < Fintype.card E`. -/
private theorem card_edges_gt_five_of_weight6 {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    {M : Multigraph V E} (hW6 : M.MinEdgeWeightGe 6) (e₀ : E) :
    5 < Fintype.card E := by
  let S := Finset.univ.filter fun f : E => f ≠ e₀ ∧ ∃ w, w ∈ M.ends e₀ ∧ w ∈ M.ends f
  have h6 : 6 ≤ S.card := by
    have := hW6 e₀; rw [edgeWeight_eq_card] at this; exact this
  have hnin : e₀ ∉ S := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hle : (insert e₀ S).card ≤ Fintype.card E := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem hnin] at hle
  omega

/-- Helper: a `Sym2 α` is non-diagonal if its image under `Subtype.val` is non-diagonal. -/
private theorem not_isDiag_of_map_val {V : Type*} {P : V → Prop} {s : Sym2 {u : V // P u}}
    (h : ¬ (Sym2.map Subtype.val s).IsDiag) : ¬ s.IsDiag := by
  induction s using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff]
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at h
    exact fun heq => h (congrArg Subtype.val heq)

/-- **Claim 0 Reduction:** Delete an isolated vertex `v` (`M.degree v = 0`). -/
private theorem reduce_deg0 {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {M : Multigraph V E} (hL : M.IsLoopless)
    (hEss5 : M.IsEssentiallyEdgeConnected 5) (hW6 : M.MinEdgeWeightGe 6)
    (D : Finset E) (hD : D.card ≤ 2)
    (X : Finset V) (hXW : X ⊆ Finset.univ.filter fun u : V => 4 ≤ M.degree u)
    (hEvenX : Even X.card)
    (v : V) (hv0 : M.degree v = 0)
    (hne' : Nonempty {u : V // u ≠ v})
    (hRec : ∀ (M' : Multigraph {u : V // u ≠ v} E), M'.IsLoopless →
      M'.IsEssentiallyEdgeConnected 5 → M'.MinEdgeWeightGe 6 →
      ∀ (D' : Finset E), D'.card ≤ 2 →
      ∀ (X' : Finset {u : V // u ≠ v}),
        X' ⊆ (Finset.univ.filter fun u : {u : V // u ≠ v} => 4 ≤ M'.degree u) →
        Even X'.card →
        ∃ (S' : Finset {u : V // u ≠ v}) (F' : Finset E),
          Disjoint F' D' ∧ M'.IsConnectedXJoin X' (Finset.univ.filter fun u => 4 ≤ M'.degree u) S' F') :
    ∃ (S : Finset V) (F : Finset E),
      Disjoint F D ∧ M.IsConnectedXJoin X (Finset.univ.filter fun u : V => 4 ≤ M.degree u) S F := by
  let V' := {u : V // u ≠ v}
  have hv_nin : ∀ e : E, ∀ u ∈ M.ends e, u ≠ v := by
    intro e u hu heq; subst heq
    have hpos : 0 < (M.incEdges u).card := Finset.card_pos.mpr ⟨e, mem_incEdges.mpr hu⟩
    rw [M.card_incEdges u] at hpos; omega
  let M' : Multigraph V' E := { ends := fun e => liftSym2Sub (P := fun u => u ≠ v) (M.ends e) }
  have hends_map : ∀ e : E, M.ends e = Sym2.map Subtype.val (M'.ends e) :=
    fun e => (map_val_liftSym2Sub (M.ends e) (hv_nin e)).symm
  have hL' : M'.IsLoopless := fun e =>
    not_isDiag_of_map_val (by rw [← hends_map e]; exact hL e)
  have hdeg' : ∀ u' : V', M'.degree u' = M.degree u'.1 := by
    intro u'
    rw [← M'.card_incEdges u', ← M.card_incEdges u'.1]
    congr 1; ext e
    rw [mem_incEdges, mem_incEdges]
    exact mem_liftSym2Sub (hv_nin e) u'
  have hW6' : M'.MinEdgeWeightGe 6 := by
    intro e
    have hset : (Finset.univ.filter fun f : E => f ≠ e ∧ ∃ w : V', w ∈ M'.ends e ∧ w ∈ M'.ends f) =
        (Finset.univ.filter fun f : E => f ≠ e ∧ ∃ w : V, w ∈ M.ends e ∧ w ∈ M.ends f) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, w', h1, h2⟩
        exact ⟨hne, w'.1, (mem_liftSym2Sub (hv_nin e) w').mp h1, (mem_liftSym2Sub (hv_nin f) w').mp h2⟩
      · rintro ⟨hne, w, h1, h2⟩
        exact ⟨hne, ⟨w, hv_nin e w h1⟩, (mem_liftSym2Sub (hv_nin e) ⟨w, hv_nin e w h1⟩).mpr h1,
          (mem_liftSym2Sub (hv_nin f) ⟨w, hv_nin e w h1⟩).mpr h2⟩
    rw [edgeWeight_eq_card, hset, ← edgeWeight_eq_card]; exact hW6 e
  have hEss5' : M'.IsEssentiallyEdgeConnected 5 := by
    refine ⟨hEss5.1, fun A' hind hout => ?_⟩
    let embV : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let A := A'.map embV
    have hcut_eq : M'.cutEdges A' = M.cutEdges A := by
      ext e; rw [mem_cutEdges, mem_cutEdges]
      constructor
      · rintro ⟨a', b', hab, ha', hb'⟩
        refine ⟨a'.1, b'.1, by rw [hends_map e, hab, Sym2.map_mk],
          Finset.mem_map.mpr ⟨a', ha', rfl⟩, fun hm => hb' (by
            obtain ⟨x', hx', heq⟩ := Finset.mem_map.mp hm; exact Subtype.ext heq ▸ hx')⟩
      · rintro ⟨a, b, hab, ha, hb⟩
        have ha' : a ≠ v := hv_nin e a (by rw [hab]; exact Sym2.mem_mk_left _ _)
        have hb' : b ≠ v := hv_nin e b (by rw [hab]; exact Sym2.mem_mk_right _ _)
        refine ⟨⟨a, ha'⟩, ⟨b, hb'⟩, ?_, ?_, ?_⟩
        · apply Sym2.map.injective Subtype.val_injective
          rw [← hends_map e, hab, Sym2.map_mk]
        · obtain ⟨x', hx', heq⟩ := Finset.mem_map.mp ha
          have hx_eq : x' = ⟨a, ha'⟩ := Subtype.ext heq
          exact hx_eq ▸ hx'
        · intro hbm; exact hb (Finset.mem_map.mpr ⟨⟨b, hb'⟩, hbm, rfl⟩)
    have hind_M : (M.inducedEdges A).Nonempty := by
      obtain ⟨e, he⟩ := hind
      refine ⟨e, mem_inducedEdges.mpr fun u hu => ?_⟩
      have hu' : u ≠ v := hv_nin e u hu
      exact Finset.mem_map.mpr ⟨⟨u, hu'⟩, mem_inducedEdges.mp he ⟨u, hu'⟩
        ((mem_liftSym2Sub (hv_nin e) ⟨u, hu'⟩).mpr hu), rfl⟩
    have hout_M : (M.outsideEdges A).Nonempty := by
      obtain ⟨e, he⟩ := hout
      refine ⟨e, mem_outsideEdges.mpr fun u hu hm => ?_⟩
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hm
      exact mem_outsideEdges.mp he u' ((mem_liftSym2Sub (hv_nin e) u').mpr hu) hu'
    rw [hcut_eq]; exact hEss5.2 A hind_M hout_M
  let embV : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let W := Finset.univ.filter fun u : V => 4 ≤ M.degree u
  let W' := Finset.univ.filter fun u' : V' => 4 ≤ M'.degree u'
  let X' := Finset.univ.filter fun u' : V' => u'.1 ∈ X
  have hW'_map : W'.map embV = W := by
    ext u; simp only [W', W, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embV,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u', h4, rfl⟩; rwa [hdeg' u'] at h4
    · intro h4; have huv : u ≠ v := fun h => by subst h; omega
      exact ⟨⟨u, huv⟩, by rw [hdeg']; exact h4, rfl⟩
  have hX'_map : X'.map embV = X := by
    ext u; simp only [X', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embV,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u', h, rfl⟩; exact h
    · intro h; have huv : u ≠ v := fun heq => by
        have := (Finset.mem_filter.mp (hXW h)).2; subst heq; omega
      exact ⟨⟨u, huv⟩, h, rfl⟩
  have hX'W' : X' ⊆ W' := fun u' hu' => by
    simp only [W', Finset.mem_filter, Finset.mem_univ, true_and, hdeg' u']
    exact (Finset.mem_filter.mp (hXW (Finset.mem_filter.mp hu').2)).2
  have hEvenX' : Even X'.card := by
    have : X'.card = X.card := by rw [← hX'_map, Finset.card_map]
    rwa [this]
  obtain ⟨S', F', hFD', hJoin'⟩ := hRec M' hL' hEss5' hW6' D hD X' hX'W' hEvenX'
  have hLift := lift_join_embedding embV (Function.Embedding.refl E) hends_map hJoin'
  rw [hX'_map, hW'_map] at hLift
  have hF_eq : F'.map (Function.Embedding.refl E) = F' := by ext e; simp
  rw [hF_eq] at hLift
  exact ⟨S'.map embV, F', hFD', hLift⟩

/-- **Claims 1b & 2a Unified Reduction (`reduce_pendant`):**
Given a subset `U` disjoint from `W ∪ {z}` whose vertices only have edges to `z`,
either a direct shortcut (`shortcut_hub` or `shortcut_two_hubs`) succeeds, or deleting `U`
gives a strictly smaller essentially `5`-edge-connected multigraph `M - U` of minimum edge
weight `≥ 6` to which `hRec` applies. -/
private theorem reduce_pendant {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {M : Multigraph V E} (hL : M.IsLoopless)
    (hEss5 : M.IsEssentiallyEdgeConnected 5) (hW6 : M.MinEdgeWeightGe 6)
    (D : Finset E) (hD : D.card ≤ 2)
    (X : Finset V) (hXW : X ⊆ Finset.univ.filter fun u : V => 4 ≤ M.degree u)
    (hEvenX : Even X.card)
    (z : V) (U : Finset V) (hzU : z ∉ U)
    (hUW : Disjoint U (Finset.univ.filter fun u : V => 4 ≤ M.degree u))
    (hU_only_z : ∀ u ∈ U, ∀ e : E, u ∈ M.ends e → z ∈ M.ends e)
    (hUz_ind : (M.inducedEdges (U ∪ {z})).Nonempty)
    (hdeg_x3 : ∀ x ∉ U, x ≠ z → (parEdges M z x).Nonempty → 3 ≤ M.degree x)
    (hno_deg2_split : ∀ u : V, ∀ w₁ w₂ : V, w₁ ≠ w₂ →
      (parEdges M u w₁).Nonempty → (parEdges M u w₂).Nonempty → 3 ≤ M.degree u)
    (hRec : ∀ (M' : Multigraph {u : V // u ∉ U} {e : E // ∀ u ∈ M.ends e, u ∉ U}),
      M'.IsLoopless → M'.IsEssentiallyEdgeConnected 5 → M'.MinEdgeWeightGe 6 →
      ∀ (D' : Finset {e : E // ∀ u ∈ M.ends e, u ∉ U}), D'.card ≤ 2 →
      ∀ (X' : Finset {u : V // u ∉ U}),
        X' ⊆ (Finset.univ.filter fun u => 4 ≤ M'.degree u) → Even X'.card →
        ∃ (S' : Finset {u : V // u ∉ U}) (F' : Finset {e : E // ∀ u ∈ M.ends e, u ∉ U}),
          Disjoint F' D' ∧ M'.IsConnectedXJoin X' (Finset.univ.filter fun u => 4 ≤ M'.degree u) S' F') :
    ∃ (S : Finset V) (F : Finset E),
      Disjoint F D ∧ M.IsConnectedXJoin X (Finset.univ.filter fun u : V => 4 ≤ M.degree u) S F := by
  set W := Finset.univ.filter fun u : V => 4 ≤ M.degree u
  set R := Finset.univ \ (U ∪ {z})
  have hno_U_of_R : ∀ w : V, w ∉ U → w ≠ z → ∀ e : E, w ∈ M.ends e → ∀ u ∈ M.ends e, u ∉ U := by
    intro w hwU hwz e hwe u hue huU
    have hz_in := hU_only_z u huU e hue
    have huw : u ≠ w := fun h => hwU (h ▸ huU)
    have hpair := ends_eq_pair_of_mem huw hue hwe
    rw [hpair, Sym2.mem_iff] at hz_in
    rcases hz_in with h1 | h2
    · exact hzU (h1 ▸ huU)
    · exact hwz h2.symm
  -- Case 1: `M.inducedEdges R = ∅` → `shortcut_hub`!
  by_cases hR_empty : M.inducedEdges R = ∅
  · refine shortcut_hub hL z W X hXW hEvenX D fun w hwW hwz => ?_
    have hwU : w ∉ U := fun h => Finset.disjoint_left.mp hUW h hwW
    have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwU, hwz]⟩
    have hsub : M.incEdges w ⊆ parEdges M w z := by
      intro e he
      obtain ⟨y, hye, _⟩ := exists_other_end hL (mem_incEdges.mp he)
      have hyU : y ∉ U := hno_U_of_R w hwU hwz e (by rw [hye]; exact Sym2.mem_mk_left _ _) y
        (by rw [hye]; exact Sym2.mem_mk_right _ _)
      have hyR : y ∉ R := fun hyR' => by
        have hm : e ∈ M.inducedEdges R := mem_inducedEdges.mpr fun t ht => by
          rw [hye, Sym2.mem_iff] at ht; rcases ht with rfl | rfl; exact hwR; exact hyR'
        rw [hR_empty] at hm; exact Finset.notMem_empty _ hm
      have hyz : y = z := by
        simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, not_or] at hyR
        push Not at hyR
        exact hyR hyU
      exact mem_parEdges.mpr (hyz ▸ hye)
    have h4w : 4 ≤ M.degree w := (Finset.mem_filter.mp hwW).2
    have hle : 4 ≤ (parEdges M w z).card := h4w.trans (by rw [← M.card_incEdges w]; exact Finset.card_le_card hsub)
    have hsd := Finset.card_sdiff_add_card_inter (parEdges M w z) D
    have hinter : (parEdges M w z ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
    omega
  -- Case 2: `(M.inducedEdges R).Nonempty`!
  have hR_ne : (M.inducedEdges R).Nonempty := Finset.ne_empty_iff_nonempty.mp hR_empty
  have hout_Uz : M.outsideEdges (U ∪ {z}) = M.inducedEdges R := by
    ext e; rw [mem_outsideEdges, mem_inducedEdges]; simp [R]
  have hcut_Uz_ge5 : 5 ≤ (M.cutEdges (U ∪ {z})).card :=
    hEss5.2 (U ∪ {z}) hUz_ind (hout_Uz ▸ hR_ne)
  have hcut_eq_zout : M.cutEdges (U ∪ {z}) = M.incEdges z \ M.inducedEdges (U ∪ {z}) := by
    ext e; rw [mem_cutEdges, Finset.mem_sdiff, mem_incEdges, mem_inducedEdges]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      have ha_notU : a ∉ U := fun haU => by
        have hz_in := hU_only_z a haU e (by rw [hab]; exact Sym2.mem_mk_left _ _)
        rw [hab, Sym2.mem_iff] at hz_in
        rcases hz_in with rfl | rfl
        · exact hzU haU
        · exact hb (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      have haz : a = z := by
        rcases Finset.mem_union.mp ha with h | h
        · exact absurd h ha_notU
        · exact Finset.mem_singleton.mp h
      refine ⟨by rw [hab, haz]; exact Sym2.mem_mk_left _ _,
        fun hall => hb (hall b (by rw [hab]; exact Sym2.mem_mk_right _ _))⟩
    · rintro ⟨hze, hnotall⟩
      push Not at hnotall
      obtain ⟨b, hbe, hb_nin⟩ := hnotall
      have hzb : z ≠ b := fun h => hb_nin (h ▸ Finset.mem_union_right _ (Finset.mem_singleton_self _))
      exact ⟨z, b, ends_eq_pair_of_mem hzb hze hbe, Finset.mem_union_right _ (Finset.mem_singleton_self _), hb_nin⟩
  -- Build `M' := M - U` on `V' = {u : V // u ∉ U}`, `E' = {e : E // ∀ u ∈ M.ends e, u ∉ U}`!
  let V' := {u : V // u ∉ U}
  let E' := {e : E // ∀ u ∈ M.ends e, u ∉ U}
  have hV'_ne : Nonempty V' := ⟨⟨z, hzU⟩⟩
  let z' : V' := ⟨z, hzU⟩
  let M' : Multigraph V' E' :=
    { ends := fun e => liftSym2Sub (P := fun u => u ∉ U) (M.ends e.1) }
  have hends_map : ∀ e : E', M.ends e.1 = Sym2.map Subtype.val (M'.ends e) :=
    fun e => (map_val_liftSym2Sub (M.ends e.1) e.2).symm
  have hL' : M'.IsLoopless := fun e =>
    not_isDiag_of_map_val (by rw [← hends_map e]; exact hL e.1)
  have hdeg_z' : M'.degree z' = (M.cutEdges (U ∪ {z})).card := by
    rw [← M'.card_incEdges z', hcut_eq_zout]
    refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun e he => ?_)
    · have hz_in : z ∈ M.ends e.1 := (mem_liftSym2Sub e.2 z').mp (mem_incEdges.mp he)
      obtain ⟨y, hye, hyz⟩ := exists_other_end hL hz_in
      refine Finset.mem_sdiff.mpr ⟨mem_incEdges.mpr hz_in, fun hind => ?_⟩
      rcases Finset.mem_union.mp (mem_inducedEdges.mp hind y (by rw [hye]; exact Sym2.mem_mk_right _ _)) with hyU | hy_eq
      · exact e.2 y (by rw [hye]; exact Sym2.mem_mk_right _ _) hyU
      · exact hyz (Finset.mem_singleton.mp hy_eq)
    · rw [Finset.mem_sdiff] at he
      have hz_in : z ∈ M.ends e := mem_incEdges.mp he.1
      have hnoU : ∀ u ∈ M.ends e, u ∉ U := fun u hue huU => by
        apply he.2
        have hzu : z ≠ u := fun h => hzU (h ▸ huU)
        have hpair := ends_eq_pair_of_mem hzu hz_in hue
        refine mem_inducedEdges.mpr fun t ht => ?_
        rw [hpair, Sym2.mem_iff] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact Finset.mem_union_left _ huU
      exact ⟨⟨e, hnoU⟩, mem_incEdges.mpr ((mem_liftSym2Sub hnoU z').mpr hz_in), rfl⟩
  have hdeg_other' : ∀ u' : V', u' ≠ z' → M'.degree u' = M.degree u'.1 := by
    intro u' huz'
    have huz : u'.1 ≠ z := fun h => huz' (Subtype.ext h)
    rw [← M'.card_incEdges u', ← M.card_incEdges u'.1]
    refine Finset.card_bij (fun e _ => e.1)
      (fun e he => mem_incEdges.mpr ((mem_liftSym2Sub e.2 u').mp (mem_incEdges.mp he)))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => by
        have hue : u'.1 ∈ M.ends e := mem_incEdges.mp he
        have hnoU := hno_U_of_R u'.1 u'.2 huz e hue
        exact ⟨⟨e, hnoU⟩, mem_incEdges.mpr ((mem_liftSym2Sub hnoU u').mpr hue), rfl⟩)
  by_cases hW6' : M'.MinEdgeWeightGe 6
  · have hEss5' : M'.IsEssentiallyEdgeConnected 5 := by
      refine ⟨?_, fun A' hind hout => ?_⟩
      · obtain ⟨e0, he0⟩ := hR_ne
        have he0_noU : ∀ u ∈ M.ends e0, u ∉ U := fun u hu => by
          have huR := mem_inducedEdges.mp he0 u hu
          simp only [R, Finset.mem_sdiff, Finset.mem_union, not_or] at huR
          exact huR.2.1
        exact card_edges_gt_five_of_weight6 hW6' ⟨e0, he0_noU⟩
      · let embV : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        let A : Finset V := if z' ∈ A' then U ∪ A'.map embV else A'.map embV
        have hmem_A : ∀ u' : V', u'.1 ∈ A ↔ u' ∈ A' := by
          intro u'; dsimp only [A]; split_ifs <;>
          · simp only [Finset.mem_union, Finset.mem_map, embV, Function.Embedding.coeFn_mk]
            constructor
            · first
              | (rintro (hU | ⟨x', hx', heq⟩); exact absurd hU u'.2; exact Subtype.ext heq ▸ hx')
              | (rintro ⟨x', hx', heq⟩; exact Subtype.ext heq ▸ hx')
            · intro h; first | exact Or.inr ⟨u', h, rfl⟩ | exact ⟨u', h, rfl⟩
        have hcut_card : (M'.cutEdges A').card = (M.cutEdges A).card := by
          refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun e he => ?_)
          · obtain ⟨a', b', hab, ha', hb'⟩ := mem_cutEdges.mp he
            exact mem_cutEdges.mpr ⟨a'.1, b'.1,
              by rw [hends_map e, hab, Sym2.map_mk], (hmem_A a').mpr ha', fun h => hb' ((hmem_A b').mp h)⟩
          · obtain ⟨a, b, hab, ha, hb⟩ := mem_cutEdges.mp he
            have hnoU : ∀ u ∈ M.ends e, u ∉ U := fun u hue huU => by
              have hz_in := hU_only_z u huU e hue
              have hzu : u ≠ z := fun h => hzU (h ▸ huU)
              have hpair := ends_eq_pair_of_mem hzu hue hz_in
              have hsame : (u ∈ A) ↔ (z ∈ A) := by
                dsimp only [A]; by_cases hzA : z' ∈ A'
                · simp [hzA, huU, show z ∈ A'.map embV from Finset.mem_map.mpr ⟨z', hzA, rfl⟩]
                · have hzn : z ∉ A'.map embV := fun hm => by
                    obtain ⟨x', hx', heq⟩ := Finset.mem_map.mp hm
                    have hx_eq : x' = z' := Subtype.ext heq
                    exact hzA (hx_eq ▸ hx')
                  have hun : u ∉ A'.map embV := fun hm => by
                    obtain ⟨x', _, heq⟩ := Finset.mem_map.mp hm
                    have hxu : x'.1 = u := heq
                    exact x'.2 (hxu.symm ▸ huU)
                  simp [hzA, hzn, hun]
              rcases Sym2.eq_iff.mp (hab.symm.trans hpair) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hb (hsame.mp ha)
              · exact hb (hsame.mpr ha)
            have haU : a ∉ U := hnoU a (by rw [hab]; exact Sym2.mem_mk_left _ _)
            have hbU : b ∉ U := hnoU b (by rw [hab]; exact Sym2.mem_mk_right _ _)
            refine ⟨⟨e, hnoU⟩, mem_cutEdges.mpr ⟨⟨a, haU⟩, ⟨b, hbU⟩, ?_,
              (hmem_A ⟨a, haU⟩).mp ha, fun h => hb ((hmem_A ⟨b, hbU⟩).mpr h)⟩, rfl⟩
            apply Sym2.map.injective Subtype.val_injective
            rw [← hends_map ⟨e, hnoU⟩, hab, Sym2.map_mk]
        have hind_M : (M.inducedEdges A).Nonempty := by
          obtain ⟨e, he⟩ := hind
          refine ⟨e.1, mem_inducedEdges.mpr fun u hu => ?_⟩
          exact (hmem_A ⟨u, e.2 u hu⟩).mpr (mem_inducedEdges.mp he ⟨u, e.2 u hu⟩
            ((mem_liftSym2Sub e.2 ⟨u, e.2 u hu⟩).mpr hu))
        have hout_M : (M.outsideEdges A).Nonempty := by
          obtain ⟨e, he⟩ := hout
          refine ⟨e.1, mem_outsideEdges.mpr fun u hu hm => ?_⟩
          exact mem_outsideEdges.mp he ⟨u, e.2 u hu⟩
            ((mem_liftSym2Sub e.2 ⟨u, e.2 u hu⟩).mpr hu) ((hmem_A ⟨u, e.2 u hu⟩).mp hm)
        rw [hcut_card]; exact hEss5.2 A hind_M hout_M
    let embV : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let embE : E' ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
    let W' := Finset.univ.filter fun u' : V' => 4 ≤ M'.degree u'
    let D' := Finset.univ.filter fun e' : E' => e'.1 ∈ D
    let X' := Finset.univ.filter fun u' : V' => u'.1 ∈ X
    have hD' : D'.card ≤ 2 :=
      (Finset.card_le_card_of_injOn Subtype.val (fun e he => (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h => Subtype.ext h)).trans hD
    have hdeg_z_M : 4 ≤ M.degree z := by
      have hsub : M.cutEdges (U ∪ {z}) ⊆ M.incEdges z := by rw [hcut_eq_zout]; exact Finset.sdiff_subset
      have := Finset.card_le_card hsub; rw [M.card_incEdges z] at this; omega
    have hW'_map : W'.map embV = W := by
      ext u; simp only [W', W, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embV,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨u', h4, rfl⟩
        by_cases huz : u' = z'
        · subst huz; exact hdeg_z_M
        · rwa [hdeg_other' u' huz] at h4
      · intro h4
        have huU : u ∉ U := fun h => Finset.disjoint_left.mp hUW h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩)
        refine ⟨⟨u, huU⟩, ?_, rfl⟩
        by_cases huz : (⟨u, huU⟩ : V') = z'
        · rw [huz, hdeg_z']; omega
        · rw [hdeg_other' ⟨u, huU⟩ huz]; exact h4
    have hX'_map : X'.map embV = X := by
      ext u; simp only [X', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embV,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨u', h, rfl⟩; exact h
      · intro h; exact ⟨⟨u, fun hU => Finset.disjoint_left.mp hUW hU (hXW h)⟩, h, rfl⟩
    have hX'W' : X' ⊆ W' := fun u' hu' => by
      have huW : u'.1 ∈ W := hXW (Finset.mem_filter.mp hu').2
      rw [← hW'_map] at huW
      obtain ⟨w', hw', heq⟩ := Finset.mem_map.mp huW
      exact Subtype.ext heq ▸ hw'
    have hEvenX' : Even X'.card := by
      have : X'.card = X.card := by rw [← hX'_map, Finset.card_map]
      rwa [this]
    obtain ⟨S', F', hFD', hJoin'⟩ := hRec M' hL' hEss5' hW6' D' hD' X' hX'W' hEvenX'
    have hLift := lift_join_embedding embV embE hends_map hJoin'
    rw [hX'_map, hW'_map] at hLift
    refine ⟨S'.map embV, F'.map embE, ?_, hLift⟩
    rw [Finset.disjoint_left]; intro e he heD
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    exact Finset.disjoint_left.mp hFD' he' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heD⟩)
  · unfold Multigraph.MinEdgeWeightGe at hW6'
    push Not at hW6'
    obtain ⟨e', hlt6⟩ := hW6'
    have hz'_in : z' ∈ M'.ends e' := by
      by_contra hzn
      obtain ⟨a', b', h⟩ : ∃ a' b', M'.ends e' = s(a', b') := by
        induction M'.ends e' using Sym2.ind with | _ a' b' => exact ⟨a', b', rfl⟩
      have ha' : a' ≠ z' := fun heq => hzn (by rw [h, heq]; exact Sym2.mem_mk_left _ _)
      have hb' : b' ≠ z' := fun heq => hzn (by rw [h, heq]; exact Sym2.mem_mk_right _ _)
      have hpar_eq : (parEdges M' a' b').card = (parEdges M a'.1 b'.1).card := by
        have haz : a'.1 ≠ z := fun heq => ha' (Subtype.ext heq)
        refine Finset.card_bij (fun f _ => f.1)
          (fun f hf => mem_parEdges.mpr (by rw [hends_map f, mem_parEdges.mp hf, Sym2.map_mk]))
          (fun _ _ _ _ h' => Subtype.ext h')
          (fun f hf => by
            have hnoU := hno_U_of_R a'.1 a'.2 haz f (by rw [mem_parEdges.mp hf]; exact Sym2.mem_mk_left _ _)
            refine ⟨⟨f, hnoU⟩, mem_parEdges.mpr ?_, rfl⟩
            apply Sym2.map.injective Subtype.val_injective
            rw [← hends_map ⟨f, hnoU⟩, mem_parEdges.mp hf, Sym2.map_mk])
      have h1 := edgeWeight_add_par_add_one hL' h
      have hM_e : M.ends e'.1 = s(a'.1, b'.1) := by rw [hends_map e', h, Sym2.map_mk]
      have h2 := edgeWeight_add_par_add_one hL hM_e
      rw [hdeg_other' a' ha', hdeg_other' b' hb', hpar_eq] at h1
      have := hW6 e'.1; omega
    obtain ⟨x', he'_ends, hxz'⟩ := exists_other_end hL' hz'_in
    have hzx : z ≠ x'.1 := fun h => hxz' (Subtype.ext h.symm)
    have he'_M : M.ends e'.1 = s(z, x'.1) := by rw [hends_map e', he'_ends, Sym2.map_mk]
    have hdeg_x : 3 ≤ M.degree x'.1 := hdeg_x3 x'.1 x'.2 hzx.symm ⟨e'.1, mem_parEdges.mpr he'_M⟩
    have hpar_eq : (parEdges M' z' x').card = (parEdges M z x'.1).card := by
      refine Finset.card_bij (fun f _ => f.1)
        (fun f hf => mem_parEdges.mpr (by rw [hends_map f, mem_parEdges.mp hf, Sym2.map_mk]))
        (fun _ _ _ _ h => Subtype.ext h)
        (fun f hf => by
          have hnoU := hno_U_of_R x'.1 x'.2 hzx.symm f (by rw [mem_parEdges.mp hf]; exact Sym2.mem_mk_right _ _)
          refine ⟨⟨f, hnoU⟩, mem_parEdges.mpr ?_, rfl⟩
          apply Sym2.map.injective Subtype.val_injective
          rw [← hends_map ⟨f, hnoU⟩, mem_parEdges.mp hf, Sym2.map_mk])
    have hp2 : 2 ≤ (parEdges M z x'.1).card := by
      have h1 := edgeWeight_add_par_add_one hL' he'_ends
      rw [hdeg_z', hdeg_other' x' hxz', hpar_eq] at h1
      omega
    have hR'_empty : M.inducedEdges (Finset.univ \ (U ∪ {z, x'.1})) = ∅ := by
      have hind_U : (M.inducedEdges (U ∪ {z, x'.1})).Nonempty :=
        ⟨e'.1, mem_inducedEdges.mpr fun t ht => by
          rw [he'_M, Sym2.mem_iff] at ht
          rcases ht with rfl | rfl <;> simp⟩
      let C := M.cutEdges (U ∪ {z, x'.1})
      let P_ot := (parEdges M z x'.1).erase e'.1
      have hdisj_CP : Disjoint C P_ot := by
        rw [Finset.disjoint_left]; intro f hfC hfP
        obtain ⟨a, b, hab, _, hb⟩ := mem_cutEdges.mp hfC
        have hzx_f := mem_parEdges.mp (Finset.mem_of_mem_erase hfP)
        rcases Sym2.eq_iff.mp (hab.symm.trans hzx_f) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact hb (by simp)
      have hsub_nbr : ∀ f ∈ C ∪ P_ot, ∃ f' : E', f'.1 = f ∧ f' ≠ e' ∧ ∃ w', w' ∈ M'.ends e' ∧ w' ∈ M'.ends f' := by
        intro f hf
        rcases Finset.mem_union.mp hf with hfC | hfP
        · obtain ⟨a, b, hab, ha, hb⟩ := mem_cutEdges.mp hfC
          have hb_noU : b ∉ U := fun h => hb (Finset.mem_union_left _ h)
          have hbz : b ≠ z := fun h => hb (by simp [h])
          have hnoU : ∀ u ∈ M.ends f, u ∉ U := hno_U_of_R b hb_noU hbz f (by rw [hab]; exact Sym2.mem_mk_right _ _)
          have ha_notU : a ∉ U := hnoU a (by rw [hab]; exact Sym2.mem_mk_left _ _)
          have hazx : a = z ∨ a = x'.1 := by
            rcases Finset.mem_union.mp ha with hU | hzx'
            · exact absurd hU ha_notU
            · simpa using hzx'
          refine ⟨⟨f, hnoU⟩, rfl, fun heq => ?_, ?_⟩
          · have : f = e'.1 := congrArg Subtype.val heq
            rw [this, he'_M] at hab
            rcases Sym2.eq_iff.mp hab with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hb (by simp [← h2])
            · exact hb (by simp [← h1])
          · rcases hazx with rfl | hax
            · exact ⟨z', by rw [he'_ends]; exact Sym2.mem_mk_left _ _,
                (mem_liftSym2Sub hnoU z').mpr (by rw [hab]; exact Sym2.mem_mk_left _ _)⟩
            · exact ⟨x', by rw [he'_ends]; exact Sym2.mem_mk_right _ _,
                (mem_liftSym2Sub hnoU x').mpr (by rw [hab, hax]; exact Sym2.mem_mk_left _ _)⟩
        · have hne_e' : f ≠ e'.1 := Finset.ne_of_mem_erase hfP
          have hzx_f := mem_parEdges.mp (Finset.mem_of_mem_erase hfP)
          have hnoU := hno_U_of_R x'.1 x'.2 hzx.symm f (by rw [hzx_f]; exact Sym2.mem_mk_right _ _)
          exact ⟨⟨f, hnoU⟩, rfl, fun heq => hne_e' (congrArg Subtype.val heq),
            z', by rw [he'_ends]; exact Sym2.mem_mk_left _ _,
            (mem_liftSym2Sub hnoU z').mpr (by rw [hzx_f]; exact Sym2.mem_mk_left _ _)⟩
      have hcard_le : (C ∪ P_ot).card ≤ M'.edgeWeight e' := by
        rw [edgeWeight_eq_card]
        let g : E → E' := fun f => if h : f ∈ C ∪ P_ot then Classical.choose (hsub_nbr f h) else e'
        refine Finset.card_le_card_of_injOn g
          (fun f hf => ?_) (fun f₁ hf₁ f₂ hf₂ heq => ?_)
        · have hf' : f ∈ C ∪ P_ot := hf
          have hg_eq : g f = Classical.choose (hsub_nbr f hf') := dite_eq_left_of_eq_true (eq_true hf')
          rw [hg_eq]
          have hsp := Classical.choose_spec (hsub_nbr f hf')
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.2⟩
        · have hf1' : f₁ ∈ C ∪ P_ot := hf₁
          have hf2' : f₂ ∈ C ∪ P_ot := hf₂
          have h1 : (g f₁).1 = f₁ := by
            have hg1 : g f₁ = Classical.choose (hsub_nbr f₁ hf1') := dite_eq_left_of_eq_true (eq_true hf1')
            rw [hg1]; exact (Classical.choose_spec (hsub_nbr f₁ hf1')).1
          have h2 : (g f₂).1 = f₂ := by
            have hg2 : g f₂ = Classical.choose (hsub_nbr f₂ hf2') := dite_eq_left_of_eq_true (eq_true hf2')
            rw [hg2]; exact (Classical.choose_spec (hsub_nbr f₂ hf2')).1
          rw [← h1, ← h2, heq]
      rw [Finset.card_union_of_disjoint hdisj_CP, Finset.card_erase_of_mem (mem_parEdges.mpr he'_M)] at hcard_le
      have hC_le4 : C.card ≤ 4 := by
        have hpot : 1 ≤ (parEdges M z x'.1).card - 1 := by omega
        omega
      have hout_eq : M.outsideEdges (U ∪ {z, x'.1}) = M.inducedEdges (Finset.univ \ (U ∪ {z, x'.1})) := by
        ext e; rw [mem_outsideEdges, mem_inducedEdges]; simp
      by_contra hne
      have hout_ne : (M.outsideEdges (U ∪ {z, x'.1})).Nonempty := by
        rw [hout_eq]; exact Finset.ne_empty_iff_nonempty.mp hne
      have h5 := hEss5.2 (U ∪ {z, x'.1}) hind_U hout_ne
      change 5 ≤ C.card at h5
      omega
    exact shortcut_two_hubs hL hEss5 z x'.1 hzx U W X rfl hXW hEvenX hzU x'.2 hUW hU_only_z
      hR'_empty hp2 (hcut_eq_zout ▸ hcut_Uz_ge5) hdeg_x
      (fun u _ h1 h2 => hno_deg2_split u z x'.1 hzx h1 h2) D hD

/-- **Claim 1a Reduction:** Suppress a degree-`2` vertex `v` with two distinct neighbors `w₁ ≠ w₂`. -/
private theorem reduce_deg2_split {V : Type u} {E : Type v}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {M : Multigraph V E} (hL : M.IsLoopless)
    (hEss5 : M.IsEssentiallyEdgeConnected 5) (hW6 : M.MinEdgeWeightGe 6)
    (D : Finset E) (hD : D.card ≤ 2)
    (X : Finset V) (hXW : X ⊆ Finset.univ.filter fun u : V => 4 ≤ M.degree u)
    (hEvenX : Even X.card)
    (v w₁ w₂ : V) (hw12 : w₁ ≠ w₂) (e₁ e₂ : E)
    (hv2 : M.degree v = 2) (he1 : M.ends e₁ = s(v, w₁)) (he2 : M.ends e₂ = s(v, w₂))
    (hRec : ∀ (M' : Multigraph {u : V // u ≠ v} ({e : E // e ≠ e₁ ∧ e ≠ e₂} ⊕ PUnit.{v + 1})),
      M'.IsLoopless → M'.IsEssentiallyEdgeConnected 5 → M'.MinEdgeWeightGe 6 →
      ∀ (D' : Finset ({e : E // e ≠ e₁ ∧ e ≠ e₂} ⊕ PUnit.{v + 1})), D'.card ≤ 2 →
      ∀ (X' : Finset {u : V // u ≠ v}),
        X' ⊆ (Finset.univ.filter fun u => 4 ≤ M'.degree u) → Even X'.card →
        ∃ (S' : Finset {u : V // u ≠ v}) (F' : Finset ({e : E // e ≠ e₁ ∧ e ≠ e₂} ⊕ PUnit.{v + 1})),
          Disjoint F' D' ∧ M'.IsConnectedXJoin X' (Finset.univ.filter fun u => 4 ≤ M'.degree u) S' F') :
    ∃ (S : Finset V) (F : Finset E),
      Disjoint F D ∧ M.IsConnectedXJoin X (Finset.univ.filter fun u : V => 4 ≤ M.degree u) S F := by
  set W := Finset.univ.filter fun u : V => 4 ≤ M.degree u
  have hw1v : w₁ ≠ v := (hL.ne_of_ends he1).symm
  have hw2v : w₂ ≠ v := (hL.ne_of_ends he2).symm
  have he12 : e₁ ≠ e₂ := fun h => by
    rw [h, he2] at he1
    rcases Sym2.eq_iff.mp he1 with ⟨_, h'⟩ | ⟨h', _⟩; exact hw12 h'.symm; exact hw1v h'.symm
  have hinc_v : M.incEdges v = {e₁, e₂} := by
    symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair he12, M.card_incEdges v, hv2])
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_incEdges.mpr (by rw [he1]; exact Sym2.mem_mk_left _ _)
    · exact mem_incEdges.mpr (by rw [he2]; exact Sym2.mem_mk_left _ _)
  have hdeg_w1 : 6 ≤ M.degree w₁ := by have := (degree_add_ge_of_weight6 hL hW6 he1).2; omega
  have hdeg_w2 : 6 ≤ M.degree w₂ := by have := (degree_add_ge_of_weight6 hL hW6 he2).2; omega
  let B : Finset V := {v, w₁, w₂}
  let p := (parEdges M w₁ w₂).card
  let C := M.cutEdges B
  let a := C.card
  -- Exact degree-sum identity: `M.degree w₁ + M.degree w₂ = 2 * p + a + 2`!
  have hsum_deg : M.degree w₁ + M.degree w₂ = 2 * p + a + 2 := by
    have hpart : ∀ (w o : V) (ew : E), (w = w₁ ∧ o = w₂ ∧ ew = e₁ ∨ w = w₂ ∧ o = w₁ ∧ ew = e₂) →
        M.incEdges w = ({ew} ∪ parEdges M w o) ∪ (M.incEdges w ∩ C) ∧
        Disjoint ({ew} : Finset E) (parEdges M w o) ∧
        Disjoint ({ew} ∪ parEdges M w o) (M.incEdges w ∩ C) := by
      intro w o ew hwo
      have hne_wo : w ≠ o := by rcases hwo with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact hw12; exact hw12.symm
      have hne_wv : w ≠ v := by rcases hwo with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact hw1v; exact hw2v
      have hne_ov : o ≠ v := by rcases hwo with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact hw2v; exact hw1v
      have hew : M.ends ew = s(v, w) := by rcases hwo with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact he1; exact he2
      have hB_eq : B = {v, w, o} := by
        rcases hwo with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rfl
        · ext t; simp only [B, Finset.mem_insert, Finset.mem_singleton]; tauto
      refine ⟨?_, ?_, ?_⟩
      · ext f; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_inter, mem_incEdges, mem_parEdges]
        constructor
        · intro hfw
          obtain ⟨y, hfy, hyw⟩ := exists_other_end hL hfw
          by_cases hyv : y = v
          · have hfv : f ∈ M.incEdges v := mem_incEdges.mpr (by rw [hfy, hyv]; exact Sym2.mem_mk_right _ _)
            rw [hinc_v, Finset.mem_insert, Finset.mem_singleton] at hfv
            left; left
            rcases hwo with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · rcases hfv with rfl | rfl; rfl
              · rw [hyv, he2] at hfy; rcases Sym2.eq_iff.mp hfy with ⟨h', _⟩ | ⟨_, h'⟩
                · exact absurd h'.symm hw1v
                · exact absurd h'.symm hw12
            · rcases hfv with rfl | rfl
              · rw [hyv, he1] at hfy; rcases Sym2.eq_iff.mp hfy with ⟨h', _⟩ | ⟨_, h'⟩
                · exact absurd h'.symm hw2v
                · exact absurd h'.symm hw12.symm
              · rfl
          · by_cases hyo : y = o
            · left; right; rw [hfy, hyo]
            · right; refine ⟨hfw, mem_cutEdges.mpr ⟨w, y, hfy, by rw [hB_eq]; simp, ?_⟩⟩
              rw [hB_eq]; simp [hyv, hyw, hyo]
        · rintro ((rfl | hfp) | ⟨hfw, _⟩)
          · rw [hew]; exact Sym2.mem_mk_right _ _
          · rw [hfp]; exact Sym2.mem_mk_left _ _
          · exact hfw
      · rw [Finset.disjoint_singleton_left, mem_parEdges, hew]
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩; exact hne_wv h'.symm; exact hne_ov h'.symm
      · rw [Finset.disjoint_left]; intro f hf1 hf2
        obtain ⟨x, y, hxy, _, hy⟩ := mem_cutEdges.mp (Finset.mem_inter.mp hf2).2
        rcases Finset.mem_union.mp hf1 with h | h
        · rw [Finset.mem_singleton] at h; subst h
          rcases Sym2.eq_iff.mp (hxy.symm.trans hew) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hy (by rw [hB_eq]; simp)
        · rcases Sym2.eq_iff.mp (hxy.symm.trans (mem_parEdges.mp h)) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            exact hy (by rw [hB_eq]; simp)
    have h1 := hpart w₁ w₂ e₁ (Or.inl ⟨rfl, rfl, rfl⟩)
    have h2 := hpart w₂ w₁ e₂ (Or.inr ⟨rfl, rfl, rfl⟩)
    have hc1 : M.degree w₁ = 1 + p + (M.incEdges w₁ ∩ C).card := by
      have h := h1.1
      rw [← M.card_incEdges w₁]
      conv_lhs => rw [h]
      rw [Finset.card_union_of_disjoint h1.2.2,
        Finset.card_union_of_disjoint h1.2.1, Finset.card_singleton]
    have hc2 : M.degree w₂ = 1 + p + (M.incEdges w₂ ∩ C).card := by
      have h := h2.1
      rw [← M.card_incEdges w₂]
      conv_lhs => rw [h]
      rw [Finset.card_union_of_disjoint h2.2.2,
        Finset.card_union_of_disjoint h2.2.1, Finset.card_singleton, parEdges_symm M w₂ w₁]
    have hC_un : C = (M.incEdges w₁ ∩ C) ∪ (M.incEdges w₂ ∩ C) := by
      ext f; simp only [Finset.mem_union, Finset.mem_inter, mem_incEdges]
      constructor
      · intro hfC
        obtain ⟨x, y, hxy, hxB, hyB⟩ := mem_cutEdges.mp hfC
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
        rcases hxB with hxv | rfl | rfl
        · exfalso
          have hfv : f ∈ M.incEdges v := mem_incEdges.mpr (by rw [hxy, hxv]; exact Sym2.mem_mk_left _ _)
          rw [hinc_v, Finset.mem_insert, Finset.mem_singleton] at hfv
          rcases hfv with rfl | rfl
          · rcases Sym2.eq_iff.mp (hxy.symm.trans he1) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hyB (by simp [B])
          · rcases Sym2.eq_iff.mp (hxy.symm.trans he2) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hyB (by simp [B])
        · exact Or.inl ⟨by rw [hxy]; exact Sym2.mem_mk_left _ _, hfC⟩
        · exact Or.inr ⟨by rw [hxy]; exact Sym2.mem_mk_left _ _, hfC⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hC_disj : Disjoint (M.incEdges w₁ ∩ C) (M.incEdges w₂ ∩ C) := by
      rw [Finset.disjoint_left]; intro f hf1 hf2
      have hpair := ends_eq_pair_of_mem hw12 (mem_incEdges.mp (Finset.mem_inter.mp hf1).1)
        (mem_incEdges.mp (Finset.mem_inter.mp hf2).1)
      obtain ⟨x, y, hxy, _, hyB⟩ := mem_cutEdges.mp (Finset.mem_inter.mp hf1).2
      rcases Sym2.eq_iff.mp (hxy.symm.trans hpair) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hyB (by simp [B])
    have ha_eq : a = (M.incEdges w₁ ∩ C).card + (M.incEdges w₂ ∩ C).card := by
      dsimp only [a]; conv_lhs => rw [hC_un]; exact Finset.card_union_of_disjoint hC_disj
    omega
  -- Case 1: `a = 0` → `W ⊆ {w₁, w₂}` and `p ≥ 5`, call `shortcut_two_parallel`!
  by_cases ha0 : a = 0
  · have hout_empty : M.outsideEdges B = ∅ := by
      by_contra hne
      have hind_B : (M.inducedEdges B).Nonempty :=
        ⟨e₁, mem_inducedEdges.mpr fun t ht => by rw [he1, Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> simp [B]⟩
      have h5 := hEss5.2 B hind_B (Finset.ne_empty_iff_nonempty.mp hne)
      change 5 ≤ a at h5; omega
    have hWsub : W ⊆ {w₁, w₂} := by
      intro u hu
      have h4u : 4 ≤ M.degree u := (Finset.mem_filter.mp hu).2
      have huB : u ∈ B := by
        by_contra hunB
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [M.card_incEdges u]; omega : 0 < (M.incEdges u).card)
        obtain ⟨y, hye, _⟩ := exists_other_end hL (mem_incEdges.mp he)
        by_cases hyB : y ∈ B
        · have hm : e ∈ C := mem_cutEdges.mpr ⟨y, u, hye.trans Sym2.eq_swap, hyB, hunB⟩
          have := Finset.card_pos.mpr ⟨e, hm⟩; omega
        · have hm : e ∈ M.outsideEdges B := mem_outsideEdges.mpr fun t ht => by
            rw [hye, Sym2.mem_iff] at ht; rcases ht with rfl | rfl; exact hunB; exact hyB
          rw [hout_empty] at hm; exact Finset.notMem_empty _ hm
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
      rcases huB with rfl | rfl | rfl
      · omega
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hp_rem : 2 ≤ (parEdges M w₁ w₂ \ D).card := by
      have hsd := Finset.card_sdiff_add_card_inter (parEdges M w₁ w₂) D
      have hinter : (parEdges M w₁ w₂ ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
      omega
    exact shortcut_two_parallel M hw12 W X hWsub hXW hEvenX D hp_rem
  -- Case 2: `1 ≤ a` → suppress `v` into `e₀ = s(w₁', w₂')` and recurse via `hRec` + `lift_join_split_edge`!
  let V' := {u : V // u ≠ v}
  let E_sub := {e : E // e ≠ e₁ ∧ e ≠ e₂}
  let E' := E_sub ⊕ PUnit.{v + 1}
  have hV'_ne : Nonempty V' := ⟨⟨w₁, hw1v⟩⟩
  let w₁' : V' := ⟨w₁, hw1v⟩
  let w₂' : V' := ⟨w₂, hw2v⟩
  let e₀ : E' := Sum.inr PUnit.unit
  have he_no_v : ∀ e : E_sub, ∀ u ∈ M.ends e.1, u ≠ v := fun e u hu heq => by
    subst heq
    have hm : e.1 ∈ M.incEdges u := mem_incEdges.mpr hu
    rw [hinc_v, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2; exact e.2.1 h1; exact e.2.2 h2
  let M' : Multigraph V' E' :=
    { ends := fun ed => match ed with
        | Sum.inl e => liftSym2Sub (P := fun u => u ≠ v) (M.ends e.1)
        | Sum.inr _ => s(w₁', w₂') }
  have hends_old : ∀ e : E_sub, M.ends e.1 = Sym2.map Subtype.val (M'.ends (Sum.inl e)) :=
    fun e => (map_val_liftSym2Sub (M.ends e.1) (he_no_v e)).symm
  have hL' : M'.IsLoopless := fun ed => by
    cases ed with
    | inl e => exact not_isDiag_of_map_val (by rw [← hends_old e]; exact hL e.1)
    | inr u_unit =>
      cases u_unit
      change ¬ (s(w₁', w₂') : Sym2 V').IsDiag
      rw [Sym2.mk_isDiag_iff]
      exact fun heq => hw12 (congrArg Subtype.val heq)
  -- Exact degrees in `M'`: `M'.degree u' = M.degree u'.1` for ALL `u' : V'`!
  have hdeg' : ∀ u' : V', M'.degree u' = M.degree u'.1 := by
    intro u'
    rw [← M'.card_incEdges u', ← M.card_incEdges u'.1]
    by_cases hu1 : u' = w₁'
    · subst hu1
      refine Finset.card_bij
        (fun ed _ => match ed with | Sum.inl e => e.1 | Sum.inr _ => e₁)
        (fun ed hed => ?_) (fun a' ha' b' hb' heq => ?_) (fun e he => ?_)
      · cases ed with
        | inl e => exact mem_incEdges.mpr ((mem_liftSym2Sub (he_no_v e) w₁').mp (mem_incEdges.mp hed))
        | inr _ => exact mem_incEdges.mpr (by rw [he1]; exact Sym2.mem_mk_right _ _)
      · cases a' with
        | inl ea =>
          cases b' with
          | inl eb => exact congrArg Sum.inl (Subtype.ext heq)
          | inr _ => exact absurd heq ea.2.1
        | inr ua =>
          cases ua; cases b' with
          | inl eb => exact absurd heq.symm eb.2.1
          | inr ub => cases ub; rfl
      · by_cases he_1 : e = e₁
        · subst he_1; exact ⟨e₀, mem_incEdges.mpr (Sym2.mem_mk_left _ _), rfl⟩
        · have he_2 : e ≠ e₂ := fun h => by
            subst h; have h1 := mem_incEdges.mp he; rw [he2, Sym2.mem_iff] at h1
            rcases h1 with h' | h'; exact hw1v h'; exact hw12 h'
          exact ⟨Sum.inl ⟨e, he_1, he_2⟩,
            mem_incEdges.mpr ((mem_liftSym2Sub (he_no_v ⟨e, he_1, he_2⟩) w₁').mpr (mem_incEdges.mp he)), rfl⟩
    · by_cases hu2 : u' = w₂'
      · subst hu2
        refine Finset.card_bij
          (fun ed _ => match ed with | Sum.inl e => e.1 | Sum.inr _ => e₂)
          (fun ed hed => ?_) (fun a' ha' b' hb' heq => ?_) (fun e he => ?_)
        · cases ed with
          | inl e => exact mem_incEdges.mpr ((mem_liftSym2Sub (he_no_v e) w₂').mp (mem_incEdges.mp hed))
          | inr _ => exact mem_incEdges.mpr (by rw [he2]; exact Sym2.mem_mk_right _ _)
        · cases a' with
          | inl ea =>
            cases b' with
            | inl eb => exact congrArg Sum.inl (Subtype.ext heq)
            | inr _ => exact absurd heq ea.2.2
          | inr ua =>
            cases ua; cases b' with
            | inl eb => exact absurd heq.symm eb.2.2
            | inr ub => cases ub; rfl
        · by_cases he_2 : e = e₂
          · subst he_2; exact ⟨e₀, mem_incEdges.mpr (Sym2.mem_mk_right _ _), rfl⟩
          · have he_1 : e ≠ e₁ := fun h => by
              subst h; have h1 := mem_incEdges.mp he; rw [he1, Sym2.mem_iff] at h1
              rcases h1 with h' | h'; exact hw2v h'; exact hw12 h'.symm
            exact ⟨Sum.inl ⟨e, he_1, he_2⟩,
              mem_incEdges.mpr ((mem_liftSym2Sub (he_no_v ⟨e, he_1, he_2⟩) w₂').mpr (mem_incEdges.mp he)), rfl⟩
      · refine Finset.card_bij
          (fun ed hed => match ed with | Sum.inl e => e.1 | Sum.inr _ => e₁)
          (fun ed hed => ?_) (fun a' ha' b' hb' heq => ?_) (fun e he => ?_)
        · cases ed with
          | inl e => exact mem_incEdges.mpr ((mem_liftSym2Sub (he_no_v e) u').mp (mem_incEdges.mp hed))
          | inr _ =>
            have hmem := mem_incEdges.mp hed
            simp only [M', Sym2.mem_iff] at hmem
            rcases hmem with h1 | h2; exact absurd h1 hu1; exact absurd h2 hu2
        · cases a' with
          | inl ea =>
            cases b' with
            | inl eb => exact congrArg Sum.inl (Subtype.ext heq)
            | inr _ =>
              have hmem := mem_incEdges.mp hb'; simp only [M', Sym2.mem_iff] at hmem
              rcases hmem with h1 | h2; exact absurd h1 hu1; exact absurd h2 hu2
          | inr _ =>
            have hmem := mem_incEdges.mp ha'; simp only [M', Sym2.mem_iff] at hmem
            rcases hmem with h1 | h2; exact absurd h1 hu1; exact absurd h2 hu2
        · have hne1 : e ≠ e₁ := fun h => by
            subst h; have h1 := mem_incEdges.mp he; rw [he1, Sym2.mem_iff] at h1
            rcases h1 with h' | h'; exact u'.2 h'; exact hu1 (Subtype.ext h')
          have hne2 : e ≠ e₂ := fun h => by
            subst h; have h1 := mem_incEdges.mp he; rw [he2, Sym2.mem_iff] at h1
            rcases h1 with h' | h'; exact u'.2 h'; exact hu2 (Subtype.ext h')
          exact ⟨Sum.inl ⟨e, hne1, hne2⟩,
            mem_incEdges.mpr ((mem_liftSym2Sub (he_no_v ⟨e, hne1, hne2⟩) u').mpr (mem_incEdges.mp he)), rfl⟩
  -- `M'.MinEdgeWeightGe 6` via `edgeWeight_add_par_add_one`!
  have hW6' : M'.MinEdgeWeightGe 6 := by
    intro ed
    obtain ⟨a', b', hab'⟩ : ∃ a' b', M'.ends ed = s(a', b') := by
      induction M'.ends ed using Sym2.ind with | _ a' b' => exact ⟨a', b', rfl⟩
    have h1 := edgeWeight_add_par_add_one hL' hab'
    rw [hdeg' a', hdeg' b'] at h1
    by_cases hpair : s(a', b') = s(w₁', w₂')
    · -- `(parEdges M' a' b').card = p + 1`, so `M'.edgeWeight ed = p + a ≥ 6`!
      have hpar_card : (parEdges M' a' b').card = p + 1 := by
        rw [show parEdges M' a' b' = parEdges M' w₁' w₂' from by ext f; simp [parEdges, hpair]]
        have h0_in : e₀ ∈ parEdges M' w₁' w₂' := mem_parEdges.mpr rfl
        rw [← Finset.card_erase_add_one h0_in]
        congr 1
        refine Finset.card_bij
          (fun f hf => match f with | Sum.inl e => e.1 | Sum.inr _ => e₁)
          (fun f hf => ?_) (fun f₁ hf₁ f₂ hf₂ heq => ?_) (fun e he => ?_)
        · obtain ⟨hne0, hfp⟩ := Finset.mem_erase.mp hf
          cases f with
          | inl e => exact mem_parEdges.mpr (by rw [hends_old e, mem_parEdges.mp hfp, Sym2.map_mk])
          | inr u_unit => cases u_unit; exact absurd rfl hne0
        · obtain ⟨hne1, _⟩ := Finset.mem_erase.mp hf₁
          obtain ⟨hne2, _⟩ := Finset.mem_erase.mp hf₂
          cases f₁ with
          | inr u1 => cases u1; exact absurd rfl hne1
          | inl e1' =>
            cases f₂ with
            | inr u2 => cases u2; exact absurd rfl hne2
            | inl e2' => exact congrArg Sum.inl (Subtype.ext heq)
        · have he_w := mem_parEdges.mp he
          have hne1 : e ≠ e₁ := fun h => by
            rw [h, he1] at he_w; rcases Sym2.eq_iff.mp he_w with ⟨h', _⟩ | ⟨h', _⟩; exact hw1v h'.symm; exact hw2v h'.symm
          have hne2 : e ≠ e₂ := fun h => by
            rw [h, he2] at he_w; rcases Sym2.eq_iff.mp he_w with ⟨h', _⟩ | ⟨h', _⟩; exact hw1v h'.symm; exact hw2v h'.symm
          refine ⟨Sum.inl ⟨e, hne1, hne2⟩, Finset.mem_erase.mpr ⟨by simp [e₀], mem_parEdges.mpr ?_⟩, rfl⟩
          apply Sym2.map.injective Subtype.val_injective
          rw [← hends_old ⟨e, hne1, hne2⟩, he_w, Sym2.map_mk]
      have hdeg_ab : M.degree a'.1 + M.degree b'.1 = M.degree w₁ + M.degree w₂ := by
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · change M.degree w₂ + M.degree w₁ = M.degree w₁ + M.degree w₂; omega
      rw [hpar_card, hdeg_ab, hsum_deg] at h1
      omega
    · -- `s(a', b') ≠ s(w₁', w₂')`: `ed = Sum.inl e` and `(parEdges M' a' b').card = (parEdges M a'.1 b'.1).card`!
      cases ed with
      | inr u_unit => cases u_unit; exact absurd hab'.symm hpair
      | inl e =>
        have hpar_card : (parEdges M' a' b').card = (parEdges M a'.1 b'.1).card := by
          refine Finset.card_bij
            (fun f hf => match f with | Sum.inl g => g.1 | Sum.inr _ => e₁)
            (fun f hf => ?_) (fun f₁ hf₁ f₂ hf₂ heq => ?_) (fun g hg => ?_)
          · cases f with
            | inl g => exact mem_parEdges.mpr (by rw [hends_old g, mem_parEdges.mp hf, Sym2.map_mk])
            | inr u_unit => cases u_unit; exact absurd (mem_parEdges.mp hf).symm hpair
          · cases f₁ with
            | inr u1 => cases u1; exact absurd (mem_parEdges.mp hf₁).symm hpair
            | inl g1 =>
              cases f₂ with
              | inr u2 => cases u2; exact absurd (mem_parEdges.mp hf₂).symm hpair
              | inl g2 => exact congrArg Sum.inl (Subtype.ext heq)
          · have hg_e := mem_parEdges.mp hg
            have hne1 : g ≠ e₁ := fun h => by
              rw [h, he1] at hg_e; rcases Sym2.eq_iff.mp hg_e with ⟨h', _⟩ | ⟨h', _⟩
              · exact a'.2 h'.symm
              · exact b'.2 h'.symm
            have hne2 : g ≠ e₂ := fun h => by
              rw [h, he2] at hg_e; rcases Sym2.eq_iff.mp hg_e with ⟨h', _⟩ | ⟨h', _⟩
              · exact a'.2 h'.symm
              · exact b'.2 h'.symm
            refine ⟨Sum.inl ⟨g, hne1, hne2⟩, mem_parEdges.mpr ?_, rfl⟩
            apply Sym2.map.injective Subtype.val_injective
            rw [← hends_old ⟨g, hne1, hne2⟩, hg_e, Sym2.map_mk]
        have he_M : M.ends e.1 = s(a'.1, b'.1) := by rw [hends_old e, hab', Sym2.map_mk]
        have h2 := edgeWeight_add_par_add_one hL he_M
        rw [hpar_card] at h1
        have := hW6 e.1; omega
  -- `M'.IsEssentiallyEdgeConnected 5`!
  have hEss5' : M'.IsEssentiallyEdgeConnected 5 := by
    refine ⟨card_edges_gt_five_of_weight6 hW6' e₀, fun A' hind hout => ?_⟩
    let embV : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    -- Choose `A := insert v (A'.map embV)` if BOTH `w₁', w₂' ∈ A'`, else `A'.map embV`!
    let A : Finset V := if w₁' ∈ A' ∧ w₂' ∈ A' then insert v (A'.map embV) else A'.map embV
    have hmem_A : ∀ u' : V', u'.1 ∈ A ↔ u' ∈ A' := fun u' => by
      dsimp only [A]; split_ifs <;>
      · simp only [Finset.mem_insert, Finset.mem_map, embV, Function.Embedding.coeFn_mk]
        constructor
        · first
          | (rintro (hv | ⟨x', hx', heq⟩); exact absurd hv u'.2; exact Subtype.ext heq ▸ hx')
          | (rintro ⟨x', hx', heq⟩; exact Subtype.ext heq ▸ hx')
        · intro h; first | exact Or.inr ⟨u', h, rfl⟩ | exact ⟨u', h, rfl⟩
    have hv_A : v ∈ A ↔ w₁' ∈ A' ∧ w₂' ∈ A' := by
      dsimp only [A]; split_ifs with h
      · simp [h]
      · simp only [Finset.mem_map, embV, Function.Embedding.coeFn_mk, h, iff_false, not_exists, not_and]
        intro x' _; exact x'.2
    -- Bijection `(M'.cutEdges A').card = (M.cutEdges A).card`!
    have hcut_card : (M'.cutEdges A').card = (M.cutEdges A).card := by
      refine Finset.card_bij
        (fun ed _ => match ed with | Sum.inl e => e.1 | Sum.inr _ => if w₁' ∈ A' then e₁ else e₂)
        (fun ed hed => ?_) (fun a' ha' b' hb' heq => ?_) (fun e he => ?_)
      · cases ed with
        | inl e =>
          obtain ⟨x', y', hxy, hx', hy'⟩ := mem_cutEdges.mp hed
          exact mem_cutEdges.mpr ⟨x'.1, y'.1, by rw [hends_old e, hxy, Sym2.map_mk],
            (hmem_A x').mpr hx', fun h => hy' ((hmem_A y').mp h)⟩
        | inr u_unit =>
          cases u_unit
          obtain ⟨x', y', hxy, hx', hy'⟩ := mem_cutEdges.mp hed
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hv_out : v ∉ A := by rw [hv_A]; tauto
            simp only [hx', ↓reduceIte]
            exact mem_cutEdges.mpr ⟨w₁, v, he1.trans Sym2.eq_swap, (hmem_A w₁').mpr hx', hv_out⟩
          · have hv_out : v ∉ A := by rw [hv_A]; tauto
            simp only [hy', ↓reduceIte]
            exact mem_cutEdges.mpr ⟨w₂, v, he2.trans Sym2.eq_swap, (hmem_A w₂').mpr hx', hv_out⟩
      · cases a' with
        | inl ea =>
          cases b' with
          | inl eb => exact congrArg Sum.inl (Subtype.ext heq)
          | inr _ => dsimp only at heq; split_ifs at heq; exact absurd heq ea.2.1; exact absurd heq ea.2.2
        | inr ua =>
          cases ua; cases b' with
          | inl eb => dsimp only at heq; split_ifs at heq; exact absurd heq.symm eb.2.1; exact absurd heq.symm eb.2.2
          | inr ub => cases ub; rfl
      · by_cases he_1 : e = e₁
        · subst he_1
          obtain ⟨x, y, hxy, hx, hy⟩ := mem_cutEdges.mp he
          have hw1_in : w₁' ∈ A' ∧ w₂' ∉ A' := by
            rcases Sym2.eq_iff.mp (hxy.symm.trans he1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hv_A] at hx; exact absurd ((hmem_A w₁').mpr hx.1) hy
            · have hw1A := (hmem_A w₁').mp hx; rw [hv_A] at hy; exact ⟨hw1A, fun h => hy ⟨hw1A, h⟩⟩
          exact ⟨e₀, mem_cutEdges.mpr ⟨w₁', w₂', rfl, hw1_in.1, hw1_in.2⟩, by dsimp [e₀]; simp [hw1_in.1]⟩
        · by_cases he_2 : e = e₂
          · subst he_2
            obtain ⟨x, y, hxy, hx, hy⟩ := mem_cutEdges.mp he
            have hw2_in : w₂' ∈ A' ∧ w₁' ∉ A' := by
              rcases Sym2.eq_iff.mp (hxy.symm.trans he2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hv_A] at hx; exact absurd ((hmem_A w₂').mpr hx.2) hy
              · have hw2A := (hmem_A w₂').mp hx; rw [hv_A] at hy; exact ⟨hw2A, fun h => hy ⟨h, hw2A⟩⟩
            exact ⟨e₀, mem_cutEdges.mpr ⟨w₂', w₁', Sym2.eq_swap, hw2_in.1, hw2_in.2⟩, by dsimp [e₀]; simp [hw2_in.2]⟩
          · obtain ⟨x, y, hxy, hx, hy⟩ := mem_cutEdges.mp he
            have hxv : x ≠ v := he_no_v ⟨e, he_1, he_2⟩ x (by rw [hxy]; exact Sym2.mem_mk_left _ _)
            have hyv : y ≠ v := he_no_v ⟨e, he_1, he_2⟩ y (by rw [hxy]; exact Sym2.mem_mk_right _ _)
            refine ⟨Sum.inl ⟨e, he_1, he_2⟩, mem_cutEdges.mpr ⟨⟨x, hxv⟩, ⟨y, hyv⟩, ?_,
              (hmem_A ⟨x, hxv⟩).mp hx, fun h => hy ((hmem_A ⟨y, hyv⟩).mpr h)⟩, rfl⟩
            apply Sym2.map.injective Subtype.val_injective
            rw [← hends_old ⟨e, he_1, he_2⟩, hxy, Sym2.map_mk]
    have hind_M : (M.inducedEdges A).Nonempty := by
      obtain ⟨ed, hed⟩ := hind
      cases ed with
      | inl e =>
        exact ⟨e.1, mem_inducedEdges.mpr fun u hu =>
          (hmem_A ⟨u, he_no_v e u hu⟩).mpr (mem_inducedEdges.mp hed ⟨u, he_no_v e u hu⟩
            ((mem_liftSym2Sub (he_no_v e) ⟨u, he_no_v e u hu⟩).mpr hu))⟩
      | inr _ =>
        have hw1A : w₁' ∈ A' := mem_inducedEdges.mp hed w₁' (Sym2.mem_mk_left _ _)
        have hw2A : w₂' ∈ A' := mem_inducedEdges.mp hed w₂' (Sym2.mem_mk_right _ _)
        exact ⟨e₁, mem_inducedEdges.mpr fun u hu => by
          rw [he1, Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · exact hv_A.mpr ⟨hw1A, hw2A⟩
          · exact (hmem_A w₁').mpr hw1A⟩
    have hout_M : (M.outsideEdges A).Nonempty := by
      obtain ⟨ed, hed⟩ := hout
      cases ed with
      | inl e =>
        exact ⟨e.1, mem_outsideEdges.mpr fun u hu hm =>
          mem_outsideEdges.mp hed ⟨u, he_no_v e u hu⟩
            ((mem_liftSym2Sub (he_no_v e) ⟨u, he_no_v e u hu⟩).mpr hu) ((hmem_A ⟨u, he_no_v e u hu⟩).mp hm)⟩
      | inr _ =>
        have hw1n : w₁' ∉ A' := mem_outsideEdges.mp hed w₁' (Sym2.mem_mk_left _ _)
        exact ⟨e₁, mem_outsideEdges.mpr fun u hu hm => by
          rw [he1, Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · exact hw1n (hv_A.mp hm).1
          · exact hw1n ((hmem_A w₁').mp hm)⟩
    rw [hcut_card]; exact hEss5.2 A hind_M hout_M
  -- Construct `D'` with `D'.card ≤ 2`, `X'`, call `hRec`, and lift via `lift_join_split_edge`!
  let embV : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let embE : E_sub ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  let D_sub : Finset E' := (Finset.univ.filter fun e : E_sub => e.1 ∈ D).map ⟨Sum.inl, Sum.inl_injective⟩
  let D' : Finset E' := if e₁ ∈ D ∨ e₂ ∈ D then insert e₀ D_sub else D_sub
  have hD' : D'.card ≤ 2 := by
    have hDsub_eq : D_sub.card = (D \ {e₁, e₂}).card := by
      rw [Finset.card_map]
      refine Finset.card_bij (fun e _ => e.1)
        (fun e he => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).2, by simp [e.2.1, e.2.2]⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => by
          obtain ⟨heD, he_n⟩ := Finset.mem_sdiff.mp he
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_n
          exact ⟨⟨e, he_n.1, he_n.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heD⟩, rfl⟩)
    have hsd := Finset.card_sdiff_add_card_inter D ({e₁, e₂} : Finset E)
    dsimp only [D']; split_ifs with h12
    · have hpos : 1 ≤ (D ∩ {e₁, e₂}).card := by
        rcases h12 with h1 | h2
        · exact Finset.card_pos.mpr ⟨e₁, Finset.mem_inter.mpr ⟨h1, Finset.mem_insert_self _ _⟩⟩
        · exact Finset.card_pos.mpr ⟨e₂, Finset.mem_inter.mpr ⟨h2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
      have hle := Finset.card_insert_le e₀ D_sub
      omega
    · omega
  let W' := Finset.univ.filter fun u' : V' => 4 ≤ M'.degree u'
  let X' := Finset.univ.filter fun u' : V' => u'.1 ∈ X
  have hW'_map : W'.map embV = W := by
    ext u; simp only [W', W, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embV,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u', h4, rfl⟩; rwa [hdeg' u'] at h4
    · intro h4; have huv : u ≠ v := fun h => by subst h; omega
      exact ⟨⟨u, huv⟩, by rw [hdeg']; exact h4, rfl⟩
  have hX'_map : X'.map embV = X := by
    ext u; simp only [X', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embV,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u', h, rfl⟩; exact h
    · intro h; have huv : u ≠ v := fun heq => by
        have := (Finset.mem_filter.mp (hXW h)).2; subst heq; omega
      exact ⟨⟨u, huv⟩, h, rfl⟩
  have hX'W' : X' ⊆ W' := fun u' hu' => by
    simp only [W', Finset.mem_filter, Finset.mem_univ, true_and, hdeg' u']
    exact (Finset.mem_filter.mp (hXW (Finset.mem_filter.mp hu').2)).2
  have hEvenX' : Even X'.card := by
    have : X'.card = X.card := by rw [← hX'_map, Finset.card_map]
    rwa [this]
  obtain ⟨S', F', hFD', hJoin'⟩ := hRec M' hL' hEss5' hW6' D' hD' X' hX'W' hEvenX'
  obtain ⟨S, F, hFD, hJoin⟩ := lift_join_split_edge hw1v hw2v hw12 he1 he2 embE
    (fun e hvm => he_no_v e v hvm rfl) hends_old rfl hJoin'
    (fun e heF' heD => Finset.disjoint_left.mp hFD' heF' (by
      dsimp only [D']; split_ifs
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heD⟩, rfl⟩)
      · exact Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heD⟩, rfl⟩))
    (fun h0F' => by
      have h0nD : e₀ ∉ D' := Finset.disjoint_left.mp hFD' h0F'
      by_contra hnot; push Not at hnot
      have h12 : e₁ ∈ D ∨ e₂ ∈ D := by tauto
      exact h0nD (by simp [D', h12]))
  rw [hX'_map, hW'_map] at hJoin
  exact ⟨S, F, hFD, hJoin⟩

/-- **Claim 2b Reduction:** Given a degree-`3` vertex `v` with two parallel edges `e₁ ≠ e₂` to `w`
and one edge `e₃` to `z ≠ w` (assuming `∀ u, 3 ≤ M.degree u`), either `shortcut_two_hubs` applies
to `{w, z}` (with `U = ∅`) or replacing `v` by a single edge `e₀ = wz` gives a strictly smaller
essentially `5`-edge-connected multigraph `M'` of minimum edge weight `≥ 6` to which `hRec` applies. -/
private theorem reduce_deg3_par2 {V : Type u} {E : Type v}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {M : Multigraph V E} (hL : M.IsLoopless)
    (hEss5 : M.IsEssentiallyEdgeConnected 5) (hW6 : M.MinEdgeWeightGe 6)
    (hdeg3 : ∀ u : V, 3 ≤ M.degree u)
    (D : Finset E) (hD : D.card ≤ 2)
    (X : Finset V) (hXW : X ⊆ Finset.univ.filter fun u : V => 4 ≤ M.degree u)
    (hEvenX : Even X.card)
    (v w z : V) (hwz : w ≠ z) (e₁ e₂ e₃ : E) (he12 : e₁ ≠ e₂)
    (hv3 : M.degree v = 3)
    (he1 : M.ends e₁ = s(v, w)) (he2 : M.ends e₂ = s(v, w)) (he3 : M.ends e₃ = s(v, z))
    (hRec : ∀ (M' : Multigraph {u : V // u ≠ v} ({e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ e₃} ⊕ PUnit.{v + 1})),
      M'.IsLoopless → M'.IsEssentiallyEdgeConnected 5 → M'.MinEdgeWeightGe 6 →
      ∀ (D' : Finset ({e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ e₃} ⊕ PUnit.{v + 1})), D'.card ≤ 2 →
      ∀ (X' : Finset {u : V // u ≠ v}),
        X' ⊆ (Finset.univ.filter fun u => 4 ≤ M'.degree u) → Even X'.card →
        ∃ (S' : Finset {u : V // u ≠ v}) (F' : Finset ({e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ e₃} ⊕ PUnit.{v + 1})),
          Disjoint F' D' ∧ M'.IsConnectedXJoin X' (Finset.univ.filter fun u => 4 ≤ M'.degree u) S' F') :
    ∃ (S : Finset V) (F : Finset E),
      Disjoint F D ∧ M.IsConnectedXJoin X (Finset.univ.filter fun u : V => 4 ≤ M.degree u) S F := by
  set W := Finset.univ.filter fun u : V => 4 ≤ M.degree u
  have hwv : w ≠ v := (hL.ne_of_ends he1).symm
  have hzv : z ≠ v := (hL.ne_of_ends he3).symm
  have he13 : e₁ ≠ e₃ := fun h => by
    rw [h, he3] at he1; rcases Sym2.eq_iff.mp he1 with ⟨_, h'⟩ | ⟨h', _⟩; exact hwz h'.symm; exact hwv h'.symm
  have he23 : e₂ ≠ e₃ := fun h => by
    rw [h, he3] at he2; rcases Sym2.eq_iff.mp he2 with ⟨_, h'⟩ | ⟨h', _⟩; exact hwz h'.symm; exact hwv h'.symm
  have hinc_v : M.incEdges v = {e₁, e₂, e₃} := by
    symm
    have hcard3 : ({e₁, e₂, e₃} : Finset E).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [he12, he13]), Finset.card_pair he23]
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard3, M.card_incEdges v, hv3])
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_incEdges.mpr (by rw [he1]; exact Sym2.mem_mk_left _ _)
    · exact mem_incEdges.mpr (by rw [he2]; exact Sym2.mem_mk_left _ _)
    · exact mem_incEdges.mpr (by rw [he3]; exact Sym2.mem_mk_left _ _)
  have hpar_vw2 : 2 ≤ (parEdges M v w).card := by
    have hsub : ({e₁, e₂} : Finset E) ⊆ parEdges M v w := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl; exact mem_parEdges.mpr he1; exact mem_parEdges.mpr he2
    calc 2 = ({e₁, e₂} : Finset E).card := (Finset.card_pair he12).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hdeg_w : 6 ≤ M.degree w := by have := (degree_add_ge_of_weight6 hL hW6 he1).1; omega
  have hdeg_z : 5 ≤ M.degree z := by have := (degree_add_ge_of_weight6 hL hW6 he3).2; omega
  -- Build `M'` on `V' = {u // u ≠ v}`, `E' = E_sub ⊕ PUnit`!
  let V' := {u : V // u ≠ v}
  let E_sub := {e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ e₃}
  let E' := E_sub ⊕ PUnit.{v + 1}
  have hV'_ne : Nonempty V' := ⟨⟨w, hwv⟩⟩
  let w' : V' := ⟨w, hwv⟩
  let z' : V' := ⟨z, hzv⟩
  let e₀ : E' := Sum.inr PUnit.unit
  have he_no_v : ∀ e : E_sub, ∀ u ∈ M.ends e.1, u ≠ v := fun e u hu heq => by
    subst heq
    have hm : e.1 ∈ M.incEdges u := mem_incEdges.mpr hu
    rw [hinc_v, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3; exact e.2.1 h1; exact e.2.2.1 h2; exact e.2.2.2 h3
  let M' : Multigraph V' E' :=
    { ends := fun ed => match ed with
        | Sum.inl e => liftSym2Sub (P := fun u => u ≠ v) (M.ends e.1)
        | Sum.inr _ => s(w', z') }
  have hends_old : ∀ e : E_sub, M.ends e.1 = Sym2.map Subtype.val (M'.ends (Sum.inl e)) :=
    fun e => (map_val_liftSym2Sub (M.ends e.1) (he_no_v e)).symm
  have hL' : M'.IsLoopless := fun ed => by
    cases ed with
    | inl e => exact not_isDiag_of_map_val (by rw [← hends_old e]; exact hL e.1)
    | inr u_unit =>
      cases u_unit
      change ¬ (s(w', z') : Sym2 V').IsDiag
      rw [Sym2.mk_isDiag_iff]
      exact fun heq => hwz (congrArg Subtype.val heq)
  -- Exact degrees in `M'`: `M'.degree w' + 1 = M.degree w`, and `M'.degree u' = M.degree u'.1` for `u' ≠ w'`!
  have hdeg_w' : M'.degree w' + 1 = M.degree w := by
    rw [← M'.card_incEdges w', ← M.card_incEdges w]
    have he2_in : e₂ ∈ M.incEdges w := mem_incEdges.mpr (by rw [he2]; exact Sym2.mem_mk_right _ _)
    rw [← Finset.card_erase_add_one he2_in]
    congr 1
    refine Finset.card_bij
      (fun ed _ => match ed with | Sum.inl e => e.1 | Sum.inr _ => e₁)
      (fun ed hed => ?_) (fun a' _ b' _ heq => ?_) (fun e he => ?_)
    · cases ed with
      | inl e =>
        exact Finset.mem_erase.mpr ⟨e.2.2.1, mem_incEdges.mpr ((mem_liftSym2Sub (he_no_v e) w').mp (mem_incEdges.mp hed))⟩
      | inr _ => exact Finset.mem_erase.mpr ⟨he12, mem_incEdges.mpr (by rw [he1]; exact Sym2.mem_mk_right _ _)⟩
    · cases a' with
      | inl ea =>
        cases b' with
        | inl eb => exact congrArg Sum.inl (Subtype.ext heq)
        | inr _ => exact absurd heq ea.2.1
      | inr ua =>
        cases ua; cases b' with
        | inl eb => exact absurd heq.symm eb.2.1
        | inr ub => cases ub; rfl
    · obtain ⟨hne2, hew⟩ := Finset.mem_erase.mp he
      by_cases he_1 : e = e₁
      · subst he_1; exact ⟨e₀, mem_incEdges.mpr (Sym2.mem_mk_left _ _), rfl⟩
      · have he_3 : e ≠ e₃ := fun h => by
          subst h; have h1 := mem_incEdges.mp hew; rw [he3, Sym2.mem_iff] at h1
          rcases h1 with h' | h'; exact hwv h'; exact hwz h'
        exact ⟨Sum.inl ⟨e, he_1, hne2, he_3⟩,
          mem_incEdges.mpr ((mem_liftSym2Sub (he_no_v ⟨e, he_1, hne2, he_3⟩) w').mpr (mem_incEdges.mp hew)), rfl⟩
  have hdeg_other' : ∀ u' : V', u' ≠ w' → M'.degree u' = M.degree u'.1 := by
    intro u' huw
    rw [← M'.card_incEdges u', ← M.card_incEdges u'.1]
    by_cases huz : u' = z'
    · subst huz
      refine Finset.card_bij
        (fun ed _ => match ed with | Sum.inl e => e.1 | Sum.inr _ => e₃)
        (fun ed hed => ?_) (fun a' _ b' _ heq => ?_) (fun e he => ?_)
      · cases ed with
        | inl e => exact mem_incEdges.mpr ((mem_liftSym2Sub (he_no_v e) z').mp (mem_incEdges.mp hed))
        | inr _ => exact mem_incEdges.mpr (by rw [he3]; exact Sym2.mem_mk_right _ _)
      · cases a' with
        | inl ea =>
          cases b' with
          | inl eb => exact congrArg Sum.inl (Subtype.ext heq)
          | inr _ => exact absurd heq ea.2.2.2
        | inr ua =>
          cases ua; cases b' with
          | inl eb => exact absurd heq.symm eb.2.2.2
          | inr ub => cases ub; rfl
      · by_cases he_3 : e = e₃
        · subst he_3; exact ⟨e₀, mem_incEdges.mpr (Sym2.mem_mk_right _ _), rfl⟩
        · have he_1 : e ≠ e₁ := fun h => by
            subst h; have h1 := mem_incEdges.mp he; rw [he1, Sym2.mem_iff] at h1
            rcases h1 with h' | h'; exact hzv h'; exact hwz h'.symm
          have he_2 : e ≠ e₂ := fun h => by
            subst h; have h1 := mem_incEdges.mp he; rw [he2, Sym2.mem_iff] at h1
            rcases h1 with h' | h'; exact hzv h'; exact hwz h'.symm
          exact ⟨Sum.inl ⟨e, he_1, he_2, he_3⟩,
            mem_incEdges.mpr ((mem_liftSym2Sub (he_no_v ⟨e, he_1, he_2, he_3⟩) z').mpr (mem_incEdges.mp he)), rfl⟩
    · refine Finset.card_bij
        (fun ed _ => match ed with | Sum.inl e => e.1 | Sum.inr _ => e₁)
        (fun ed hed => ?_) (fun a' ha' b' hb' heq => ?_) (fun e he => ?_)
      · cases ed with
        | inl e => exact mem_incEdges.mpr ((mem_liftSym2Sub (he_no_v e) u').mp (mem_incEdges.mp hed))
        | inr _ =>
          have hmem := mem_incEdges.mp hed; simp only [M', Sym2.mem_iff] at hmem
          rcases hmem with h1 | h2; exact absurd h1 huw; exact absurd h2 huz
      · cases a' with
        | inl ea =>
          cases b' with
          | inl eb => exact congrArg Sum.inl (Subtype.ext heq)
          | inr _ =>
            have hmem := mem_incEdges.mp hb'; simp only [M', Sym2.mem_iff] at hmem
            rcases hmem with h1 | h2; exact absurd h1 huw; exact absurd h2 huz
        | inr _ =>
          have hmem := mem_incEdges.mp ha'; simp only [M', Sym2.mem_iff] at hmem
          rcases hmem with h1 | h2; exact absurd h1 huw; exact absurd h2 huz
      · have hne1 : e ≠ e₁ := fun h => by
          subst h; have h1 := mem_incEdges.mp he; rw [he1, Sym2.mem_iff] at h1
          rcases h1 with h' | h'; exact u'.2 h'; exact huw (Subtype.ext h')
        have hne2 : e ≠ e₂ := fun h => by
          subst h; have h1 := mem_incEdges.mp he; rw [he2, Sym2.mem_iff] at h1
          rcases h1 with h' | h'; exact u'.2 h'; exact huw (Subtype.ext h')
        have hne3 : e ≠ e₃ := fun h => by
          subst h; have h1 := mem_incEdges.mp he; rw [he3, Sym2.mem_iff] at h1
          rcases h1 with h' | h'; exact u'.2 h'; exact huz (Subtype.ext h')
        exact ⟨Sum.inl ⟨e, hne1, hne2, hne3⟩,
          mem_incEdges.mpr ((mem_liftSym2Sub (he_no_v ⟨e, hne1, hne2, hne3⟩) u').mpr (mem_incEdges.mp he)), rfl⟩
  -- Check `M'.MinEdgeWeightGe 6`: if ANY edge has weight `< 6`, it MUST be a `w'—z'` edge and triggers `shortcut_two_hubs`!
  by_cases hW6' : M'.MinEdgeWeightGe 6
  · -- `M'.IsEssentiallyEdgeConnected 5`!
    have hEss5' : M'.IsEssentiallyEdgeConnected 5 := by
      refine ⟨card_edges_gt_five_of_weight6 hW6' e₀, fun A' hind hout => ?_⟩
      let embV : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      -- Put `v ∈ A ↔ w' ∈ A'`!
      let A : Finset V := if w' ∈ A' then insert v (A'.map embV) else A'.map embV
      have hmem_A : ∀ u' : V', u'.1 ∈ A ↔ u' ∈ A' := fun u' => by
        dsimp only [A]; split_ifs <;>
        · simp only [Finset.mem_insert, Finset.mem_map, embV, Function.Embedding.coeFn_mk]
          constructor
          · first
            | (rintro (hv | ⟨x', hx', heq⟩); exact absurd hv u'.2; exact Subtype.ext heq ▸ hx')
            | (rintro ⟨x', hx', heq⟩; exact Subtype.ext heq ▸ hx')
          · intro h; first | exact Or.inr ⟨u', h, rfl⟩ | exact ⟨u', h, rfl⟩
      have hv_A : v ∈ A ↔ w' ∈ A' := by
        dsimp only [A]; split_ifs with h
        · simp [h]
        · simp only [Finset.mem_map, embV, Function.Embedding.coeFn_mk, h, iff_false, not_exists, not_and]
          intro x' _; exact x'.2
      -- Bijection `(M'.cutEdges A').card = (M.cutEdges A).card` (`e₀ ↔ e₃`, while `e₁, e₂` NEVER cross `A`!)!
      have hcut_card : (M'.cutEdges A').card = (M.cutEdges A).card := by
        refine Finset.card_bij
          (fun ed _ => match ed with | Sum.inl e => e.1 | Sum.inr _ => e₃)
          (fun ed hed => ?_) (fun a' _ b' _ heq => ?_) (fun e he => ?_)
        · cases ed with
          | inl e =>
            obtain ⟨x', y', hxy, hx', hy'⟩ := mem_cutEdges.mp hed
            exact mem_cutEdges.mpr ⟨x'.1, y'.1, by rw [hends_old e, hxy, Sym2.map_mk],
              (hmem_A x').mpr hx', fun h => hy' ((hmem_A y').mp h)⟩
          | inr u_unit =>
            cases u_unit
            obtain ⟨x', y', hxy, hx', hy'⟩ := mem_cutEdges.mp hed
            rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact mem_cutEdges.mpr ⟨v, z, he3, hv_A.mpr hx', fun h => hy' ((hmem_A z').mp h)⟩
            · exact mem_cutEdges.mpr ⟨z, v, he3.trans Sym2.eq_swap, (hmem_A z').mpr hx', fun h => hy' (hv_A.mp h)⟩
        · cases a' with
          | inl ea =>
            cases b' with
            | inl eb => exact congrArg Sum.inl (Subtype.ext heq)
            | inr _ => exact absurd heq ea.2.2.2
          | inr ua =>
            cases ua; cases b' with
            | inl eb => exact absurd heq.symm eb.2.2.2
            | inr ub => cases ub; rfl
        · obtain ⟨x, y, hxy, hx, hy⟩ := mem_cutEdges.mp he
          have hne1 : e ≠ e₁ := fun h => by
            rw [h, he1] at hxy
            rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hy ((hmem_A w').mpr (hv_A.mp hx))
            · exact hy (hv_A.mpr ((hmem_A w').mp hx))
          have hne2 : e ≠ e₂ := fun h => by
            rw [h, he2] at hxy
            rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hy ((hmem_A w').mpr (hv_A.mp hx))
            · exact hy (hv_A.mpr ((hmem_A w').mp hx))
          by_cases he_3 : e = e₃
          · subst he_3
            rcases Sym2.eq_iff.mp (hxy.symm.trans he3) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨e₀, mem_cutEdges.mpr ⟨w', z', rfl, hv_A.mp hx, fun h => hy ((hmem_A z').mpr h)⟩, rfl⟩
            · exact ⟨e₀, mem_cutEdges.mpr ⟨z', w', Sym2.eq_swap, (hmem_A z').mp hx, fun h => hy (hv_A.mpr h)⟩, rfl⟩
          · have hxv : x ≠ v := he_no_v ⟨e, hne1, hne2, he_3⟩ x (by rw [hxy]; exact Sym2.mem_mk_left _ _)
            have hyv : y ≠ v := he_no_v ⟨e, hne1, hne2, he_3⟩ y (by rw [hxy]; exact Sym2.mem_mk_right _ _)
            refine ⟨Sum.inl ⟨e, hne1, hne2, he_3⟩, mem_cutEdges.mpr ⟨⟨x, hxv⟩, ⟨y, hyv⟩, ?_,
              (hmem_A ⟨x, hxv⟩).mp hx, fun h => hy ((hmem_A ⟨y, hyv⟩).mpr h)⟩, rfl⟩
            apply Sym2.map.injective Subtype.val_injective
            rw [← hends_old ⟨e, hne1, hne2, he_3⟩, hxy, Sym2.map_mk]
      have hind_M : (M.inducedEdges A).Nonempty := by
        obtain ⟨ed, hed⟩ := hind
        cases ed with
        | inl e =>
          exact ⟨e.1, mem_inducedEdges.mpr fun u hu =>
            (hmem_A ⟨u, he_no_v e u hu⟩).mpr (mem_inducedEdges.mp hed ⟨u, he_no_v e u hu⟩
              ((mem_liftSym2Sub (he_no_v e) ⟨u, he_no_v e u hu⟩).mpr hu))⟩
        | inr _ =>
          have hwA : w' ∈ A' := mem_inducedEdges.mp hed w' (Sym2.mem_mk_left _ _)
          exact ⟨e₁, mem_inducedEdges.mpr fun u hu => by
            rw [he1, Sym2.mem_iff] at hu; rcases hu with rfl | rfl; exact hv_A.mpr hwA; exact (hmem_A w').mpr hwA⟩
      have hout_M : (M.outsideEdges A).Nonempty := by
        obtain ⟨ed, hed⟩ := hout
        cases ed with
        | inl e =>
          exact ⟨e.1, mem_outsideEdges.mpr fun u hu hm =>
            mem_outsideEdges.mp hed ⟨u, he_no_v e u hu⟩
              ((mem_liftSym2Sub (he_no_v e) ⟨u, he_no_v e u hu⟩).mpr hu) ((hmem_A ⟨u, he_no_v e u hu⟩).mp hm)⟩
        | inr _ =>
          have hwn : w' ∉ A' := mem_outsideEdges.mp hed w' (Sym2.mem_mk_left _ _)
          exact ⟨e₁, mem_outsideEdges.mpr fun u hu hm => by
            rw [he1, Sym2.mem_iff] at hu; rcases hu with rfl | rfl; exact hwn (hv_A.mp hm); exact hwn ((hmem_A w').mp hm)⟩
      rw [hcut_card]; exact hEss5.2 A hind_M hout_M
    -- Define `D'` (`card ≤ 2`), `X'`, call `hRec`, and lift via `lift_join_split_edge`!
    let embV : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let embE : E_sub ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
    let D_sub : Finset E' := (Finset.univ.filter fun e : E_sub => e.1 ∈ D).map ⟨Sum.inl, Sum.inl_injective⟩
    let D' : Finset E' := if e₃ ∈ D ∨ (e₁ ∈ D ∧ e₂ ∈ D) then insert e₀ D_sub else D_sub
    have hD' : D'.card ≤ 2 := by
      have hDsub_eq : D_sub.card = (D \ {e₁, e₂, e₃}).card := by
        rw [Finset.card_map]
        refine Finset.card_bij (fun e _ => e.1)
          (fun e he => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).2, by simp [e.2.1, e.2.2.1, e.2.2.2]⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => by
            obtain ⟨heD, he_n⟩ := Finset.mem_sdiff.mp he
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_n
            exact ⟨⟨e, he_n.1, he_n.2.1, he_n.2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heD⟩, rfl⟩)
      have hsd := Finset.card_sdiff_add_card_inter D ({e₁, e₂, e₃} : Finset E)
      dsimp only [D']; split_ifs with h123
      · have hpos : 1 ≤ (D ∩ {e₁, e₂, e₃}).card := by
          rcases h123 with h3 | ⟨h1, _⟩
          · exact Finset.card_pos.mpr ⟨e₃, Finset.mem_inter.mpr ⟨h3, by simp⟩⟩
          · exact Finset.card_pos.mpr ⟨e₁, Finset.mem_inter.mpr ⟨h1, by simp⟩⟩
        have hle := Finset.card_insert_le e₀ D_sub
        omega
      · omega
    let W' := Finset.univ.filter fun u' : V' => 4 ≤ M'.degree u'
    let X' := Finset.univ.filter fun u' : V' => u'.1 ∈ X
    have hW'_map : W'.map embV = W := by
      ext u; simp only [W', W, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embV,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨u', h4, rfl⟩
        by_cases huw : u' = w'
        · subst huw; change 4 ≤ M.degree w; omega
        · rwa [hdeg_other' u' huw] at h4
      · intro h4; have huv : u ≠ v := fun h => by subst h; omega
        refine ⟨⟨u, huv⟩, ?_, rfl⟩
        by_cases huw : (⟨u, huv⟩ : V') = w'
        · rw [huw]; omega
        · rw [hdeg_other' ⟨u, huv⟩ huw]; exact h4
    have hX'_map : X'.map embV = X := by
      ext u; simp only [X', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, embV,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨u', h, rfl⟩; exact h
      · intro h; have huv : u ≠ v := fun heq => by
          have := (Finset.mem_filter.mp (hXW h)).2; subst heq; omega
        exact ⟨⟨u, huv⟩, h, rfl⟩
    have hX'W' : X' ⊆ W' := fun u' hu' => by
      have huW : u'.1 ∈ W := hXW (Finset.mem_filter.mp hu').2
      rw [← hW'_map] at huW
      obtain ⟨y', hy', heq⟩ := Finset.mem_map.mp huW
      exact Subtype.ext heq ▸ hy'
    have hEvenX' : Even X'.card := by
      have : X'.card = X.card := by rw [← hX'_map, Finset.card_map]
      rwa [this]
    obtain ⟨S', F', hFD', hJoin'⟩ := hRec M' hL' hEss5' hW6' D' hD' X' hX'W' hEvenX'
    let e_w : E := if e₁ ∈ D then e₂ else e₁
    have he_w_ends : M.ends e_w = s(v, w) := by dsimp only [e_w]; split_ifs; exact he2; exact he1
    obtain ⟨S, F, hFD, hJoin⟩ := lift_join_split_edge hwv hzv hwz he_w_ends he3 embE
      (fun e hvm => he_no_v e v hvm rfl) hends_old rfl hJoin'
      (fun e heF' heD => Finset.disjoint_left.mp hFD' heF' (by
        dsimp only [D']; split_ifs
        · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heD⟩, rfl⟩)
        · exact Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heD⟩, rfl⟩))
      (fun h0F' => by
        have h0nD : e₀ ∉ D' := Finset.disjoint_left.mp hFD' h0F'
        have hnot : ¬ (e₃ ∈ D ∨ (e₁ ∈ D ∧ e₂ ∈ D)) := fun h => h0nD (by simp [D', h])
        push Not at hnot
        refine ⟨?_, hnot.1⟩
        dsimp only [e_w]; split_ifs with h1
        · exact hnot.2 h1
        · exact h1)
    rw [hX'_map, hW'_map] at hJoin
    exact ⟨S, F, hFD, hJoin⟩
  · -- `¬ M'.MinEdgeWeightGe 6`: pick `ed : E'` with `M'.edgeWeight ed ≤ 5`!
    unfold Multigraph.MinEdgeWeightGe at hW6'
    push Not at hW6'
    obtain ⟨ed, hlt6⟩ := hW6'
    -- `ed` MUST be incident to `w'`!
    have hw'_in : w' ∈ M'.ends ed := by
      by_contra hwn
      cases ed with
      | inr u_unit => cases u_unit; exact hwn (Sym2.mem_mk_left _ _)
      | inl e =>
        obtain ⟨a', b', hab'⟩ : ∃ a' b', M'.ends (Sum.inl e) = s(a', b') := by
          induction M'.ends (Sum.inl e) using Sym2.ind with | _ a' b' => exact ⟨a', b', rfl⟩
        have ha' : a' ≠ w' := fun h => hwn (by rw [hab', h]; exact Sym2.mem_mk_left _ _)
        have hb' : b' ≠ w' := fun h => hwn (by rw [hab', h]; exact Sym2.mem_mk_right _ _)
        have hpair_ne : s(a', b') ≠ s(w', z') := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact ha' h1; exact hb' h2
        have hpar_eq : (parEdges M' a' b').card = (parEdges M a'.1 b'.1).card := by
          refine Finset.card_bij
            (fun f _ => match f with | Sum.inl g => g.1 | Sum.inr _ => e₁)
            (fun f hf => ?_) (fun f₁ hf₁ f₂ hf₂ heq => ?_) (fun g hg => ?_)
          · cases f with
            | inl g => exact mem_parEdges.mpr (by rw [hends_old g, mem_parEdges.mp hf, Sym2.map_mk])
            | inr u_unit => cases u_unit; exact absurd (mem_parEdges.mp hf).symm hpair_ne
          · cases f₁ with
            | inr u1 => cases u1; exact absurd (mem_parEdges.mp hf₁).symm hpair_ne
            | inl g1 =>
              cases f₂ with
              | inr u2 => cases u2; exact absurd (mem_parEdges.mp hf₂).symm hpair_ne
              | inl g2 => exact congrArg Sum.inl (Subtype.ext heq)
          · have hg_e := mem_parEdges.mp hg
            have hne1 : g ≠ e₁ := fun h => by rw [h, he1] at hg_e; rcases Sym2.eq_iff.mp hg_e with ⟨h', _⟩ | ⟨h', _⟩; exact a'.2 h'.symm; exact b'.2 h'.symm
            have hne2 : g ≠ e₂ := fun h => by rw [h, he2] at hg_e; rcases Sym2.eq_iff.mp hg_e with ⟨h', _⟩ | ⟨h', _⟩; exact a'.2 h'.symm; exact b'.2 h'.symm
            have hne3 : g ≠ e₃ := fun h => by rw [h, he3] at hg_e; rcases Sym2.eq_iff.mp hg_e with ⟨h', _⟩ | ⟨h', _⟩; exact a'.2 h'.symm; exact b'.2 h'.symm
            refine ⟨Sum.inl ⟨g, hne1, hne2, hne3⟩, mem_parEdges.mpr ?_, rfl⟩
            apply Sym2.map.injective Subtype.val_injective
            rw [← hends_old ⟨g, hne1, hne2, hne3⟩, hg_e, Sym2.map_mk]
        have h1 := edgeWeight_add_par_add_one hL' hab'
        have hM_e : M.ends e.1 = s(a'.1, b'.1) := by rw [hends_old e, hab', Sym2.map_mk]
        have h2 := edgeWeight_add_par_add_one hL hM_e
        rw [hdeg_other' a' ha', hdeg_other' b' hb', hpar_eq] at h1
        have := hW6 e.1; omega
    obtain ⟨u', hed_ends, huw'⟩ := exists_other_end hL' hw'_in
    -- Split `u' = z'` vs `u' ≠ z'`!
    by_cases huz' : u' = z'
    · -- **Subcase `u' = z'`:** `ed` is a `w'—z'` edge → `M.inducedEdges (V \ {w, z}) = ∅` → `shortcut_two_hubs`!
      subst huz'
      have hpar_wz : (parEdges M' w' z').card = (parEdges M w z).card + 1 := by
        have h0_in : e₀ ∈ parEdges M' w' z' := mem_parEdges.mpr rfl
        rw [← Finset.card_erase_add_one h0_in]; congr 1
        refine Finset.card_bij
          (fun f _ => match f with | Sum.inl g => g.1 | Sum.inr _ => e₁)
          (fun f hf => ?_) (fun f₁ hf₁ f₂ hf₂ heq => ?_) (fun g hg => ?_)
        · obtain ⟨hne0, hfp⟩ := Finset.mem_erase.mp hf
          cases f with
          | inl g => exact mem_parEdges.mpr (by rw [hends_old g, mem_parEdges.mp hfp, Sym2.map_mk])
          | inr u_unit => cases u_unit; exact absurd rfl hne0
        · obtain ⟨hne1, _⟩ := Finset.mem_erase.mp hf₁
          obtain ⟨hne2, _⟩ := Finset.mem_erase.mp hf₂
          cases f₁ with
          | inr u1 => cases u1; exact absurd rfl hne1
          | inl g1 =>
            cases f₂ with
            | inr u2 => cases u2; exact absurd rfl hne2
            | inl g2 => exact congrArg Sum.inl (Subtype.ext heq)
        · have hg_e := mem_parEdges.mp hg
          have hne1 : g ≠ e₁ := fun h => by rw [h, he1] at hg_e; rcases Sym2.eq_iff.mp hg_e with ⟨h', _⟩ | ⟨h', _⟩; exact hwv h'.symm; exact hzv h'.symm
          have hne2 : g ≠ e₂ := fun h => by rw [h, he2] at hg_e; rcases Sym2.eq_iff.mp hg_e with ⟨h', _⟩ | ⟨h', _⟩; exact hwv h'.symm; exact hzv h'.symm
          have hne3 : g ≠ e₃ := fun h => by rw [h, he3] at hg_e; rcases Sym2.eq_iff.mp hg_e with ⟨h', _⟩ | ⟨h', _⟩; exact hwv h'.symm; exact hzv h'.symm
          refine ⟨Sum.inl ⟨g, hne1, hne2, hne3⟩, Finset.mem_erase.mpr ⟨by simp [e₀], mem_parEdges.mpr ?_⟩, rfl⟩
          apply Sym2.map.injective Subtype.val_injective
          rw [← hends_old ⟨g, hne1, hne2, hne3⟩, hg_e, Sym2.map_mk]
      have hp2 : 2 ≤ (parEdges M w z).card := by
        have h1 := edgeWeight_add_par_add_one hL' hed_ends
        have hdz : M.degree z'.1 = M.degree z := rfl
        rw [hdeg_other' z' huw', hdz, hpar_wz] at h1; omega
      -- Bound `(M.cutEdges {v, w, z}).card + (parEdges M w z).card ≤ M'.edgeWeight ed ≤ 5`!
      let B : Finset V := {v, w, z}
      have hcut_le4 : (M.cutEdges B).card ≤ 4 := by
        let C := M.cutEdges B
        let P_ot := (parEdges M' w' z').erase ed
        have hC_map : ∀ f ∈ C, ∃ g : E_sub, g.1 = f ∧ (Sum.inl g : E') ≠ ed ∧
            ∃ y', y' ∈ M'.ends ed ∧ y' ∈ M'.ends (Sum.inl g) := by
          intro f hfC
          obtain ⟨a, b, hab, haB, hbB⟩ := mem_cutEdges.mp hfC
          have hne1 : f ≠ e₁ := fun h => by
            rw [h, he1] at hab
            rcases Sym2.eq_iff.mp hab with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hbB (by simp [B, ← h2])
            · exact hbB (by simp [B, ← h1])
          have hne2 : f ≠ e₂ := fun h => by
            rw [h, he2] at hab
            rcases Sym2.eq_iff.mp hab with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hbB (by simp [B, ← h2])
            · exact hbB (by simp [B, ← h1])
          have hne3 : f ≠ e₃ := fun h => by
            rw [h, he3] at hab
            rcases Sym2.eq_iff.mp hab with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hbB (by simp [B, ← h2])
            · exact hbB (by simp [B, ← h1])
          let g : E_sub := ⟨f, hne1, hne2, hne3⟩
          have hav : a ≠ v := he_no_v g a (by rw [hab]; exact Sym2.mem_mk_left _ _)
          have hawz : a = w ∨ a = z := by
            simp only [B, Finset.mem_insert, Finset.mem_singleton] at haB
            rcases haB with rfl | rfl | rfl; exact absurd rfl hav; exact Or.inl rfl; exact Or.inr rfl
          refine ⟨g, rfl, fun heq => ?_, ?_⟩
          · have hm : M.ends f = s(w, z) := by rw [hends_old g, heq, hed_ends, Sym2.map_mk]
            rcases Sym2.eq_iff.mp (hab.symm.trans hm) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hbB (by simp [B])
          · rcases hawz with rfl | rfl
            · exact ⟨w', by rw [hed_ends]; exact Sym2.mem_mk_left _ _,
                (mem_liftSym2Sub (he_no_v g) w').mpr (by rw [hab]; exact Sym2.mem_mk_left _ _)⟩
            · exact ⟨z', by rw [hed_ends]; exact Sym2.mem_mk_right _ _,
                (mem_liftSym2Sub (he_no_v g) z').mpr (by rw [hab]; exact Sym2.mem_mk_left _ _)⟩
        let fn : E → E' := fun f => if h : f ∈ C then Sum.inl (Classical.choose (hC_map f h)) else e₀
        let C' : Finset E' := C.image fn
        have hC'_card : C'.card = C.card := by
          refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
          have h1' : f₁ ∈ C := hf₁; have h2' : f₂ ∈ C := hf₂
          have e1q : fn f₁ = Sum.inl (Classical.choose (hC_map f₁ h1')) := dite_eq_left_of_eq_true (eq_true h1')
          have e2q : fn f₂ = Sum.inl (Classical.choose (hC_map f₂ h2')) := dite_eq_left_of_eq_true (eq_true h2')
          rw [e1q, e2q, Sum.inl.injEq] at heq
          have h1 := (Classical.choose_spec (hC_map f₁ h1')).1
          have h2 := (Classical.choose_spec (hC_map f₂ h2')).1
          rw [← h1, ← h2, heq]
        have hdisj_CP : Disjoint C' P_ot := by
          rw [Finset.disjoint_left]; intro f' hf1 hf2
          obtain ⟨f, hfC, rfl⟩ := Finset.mem_image.mp hf1
          have efq : fn f = Sum.inl (Classical.choose (hC_map f hfC)) := dite_eq_left_of_eq_true (eq_true hfC)
          rw [efq] at hf2
          have hsp := Classical.choose_spec (hC_map f hfC)
          have hfwz : M.ends f = s(w, z) := by
            rw [← hsp.1, hends_old, mem_parEdges.mp (Finset.mem_of_mem_erase hf2), Sym2.map_mk]
          obtain ⟨_, _, hab, _, hbB⟩ := mem_cutEdges.mp hfC
          rcases Sym2.eq_iff.mp (hab.symm.trans hfwz) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hbB (by simp [B])
        have hsub_nbr : C' ∪ P_ot ⊆ Finset.univ.filter fun f' : E' => f' ≠ ed ∧ ∃ y', y' ∈ M'.ends ed ∧ y' ∈ M'.ends f' := by
          intro f' hf'
          rcases Finset.mem_union.mp hf' with h1 | h2
          · obtain ⟨f, hfC, rfl⟩ := Finset.mem_image.mp h1
            have efq : fn f = Sum.inl (Classical.choose (hC_map f hfC)) := dite_eq_left_of_eq_true (eq_true hfC)
            rw [efq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (hC_map f hfC)).2⟩
          · obtain ⟨hne, hp'⟩ := Finset.mem_erase.mp h2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, w',
              by rw [hed_ends]; exact Sym2.mem_mk_left _ _, by rw [mem_parEdges.mp hp']; exact Sym2.mem_mk_left _ _⟩
        have hle := Finset.card_le_card hsub_nbr
        rw [← edgeWeight_eq_card ed, Finset.card_union_of_disjoint hdisj_CP, hC'_card,
          Finset.card_erase_of_mem (mem_parEdges.mpr hed_ends), hpar_wz] at hle
        change C.card ≤ 4; omega
      have hout_empty : M.outsideEdges B = ∅ := by
        by_contra hne
        have hind_B : (M.inducedEdges B).Nonempty :=
          ⟨e₁, mem_inducedEdges.mpr fun t ht => by rw [he1, Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> simp [B]⟩
        have h5 := hEss5.2 B hind_B (Finset.ne_empty_iff_nonempty.mp hne)
        change 5 ≤ (M.cutEdges B).card at h5; omega
      have hR'_empty : M.inducedEdges (Finset.univ \ (∅ ∪ {w, z})) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
        have hall := mem_inducedEdges.mp hf
        have hfv : v ∉ M.ends f := fun hvm => by
          have hm : f ∈ M.incEdges v := mem_incEdges.mpr hvm
          rw [hinc_v, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · have := hall w (by rw [he1]; exact Sym2.mem_mk_right _ _); simp at this
          · have := hall w (by rw [he2]; exact Sym2.mem_mk_right _ _); simp at this
          · have := hall z (by rw [he3]; exact Sym2.mem_mk_right _ _); simp at this
        have hm : f ∈ M.outsideEdges B := mem_outsideEdges.mpr fun t ht htB => by
          have ht' := hall t ht
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at htB
          rcases htB with rfl | rfl | rfl
          · exact hfv ht
          · simp at ht'
          · simp at ht'
        rw [hout_empty] at hm; exact Finset.notMem_empty _ hm
      have hdeg_w_out : 5 ≤ (M.incEdges w \ M.inducedEdges (∅ ∪ {w})).card := by
        have hind_w : M.inducedEdges ({w} : Finset V) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
          obtain ⟨a, b, hab⟩ : ∃ a b, M.ends f = s(a, b) := by
            induction M.ends f using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
          have ha := Finset.mem_singleton.mp (mem_inducedEdges.mp hf a (by rw [hab]; exact Sym2.mem_mk_left _ _))
          have hb := Finset.mem_singleton.mp (mem_inducedEdges.mp hf b (by rw [hab]; exact Sym2.mem_mk_right _ _))
          exact hL.ne_of_ends hab (ha.trans hb.symm)
        rw [Finset.empty_union, hind_w, Finset.sdiff_empty, M.card_incEdges w]; omega
      exact shortcut_two_hubs hL hEss5 w z hwz ∅ W X rfl hXW hEvenX (Finset.notMem_empty _)
        (Finset.notMem_empty _) (Finset.disjoint_empty_left _) (fun _ h => absurd h (Finset.notMem_empty _))
        hR'_empty hp2 hdeg_w_out (by omega) (fun u _ _ _ => hdeg3 u) D hD
    · -- **Subcase `u' ≠ z'`:** Contradiction with `5 ≤ M.degree z` via `B = {v, w, u'.1}`!
      exfalso
      have huz : u'.1 ≠ z := fun h => huz' (Subtype.ext h)
      have huw : u'.1 ≠ w := fun h => huw' (Subtype.ext h)
      have hpair_ne : s(w', u') ≠ s(w', z') := fun h => by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩; exact huz' h2; exact huw' h2
      have hpar_wu : (parEdges M' w' u').card = (parEdges M w u'.1).card := by
        refine Finset.card_bij
          (fun f _ => match f with | Sum.inl g => g.1 | Sum.inr _ => e₁)
          (fun f hf => ?_) (fun f₁ hf₁ f₂ hf₂ heq => ?_) (fun g hg => ?_)
        · cases f with
          | inl g => exact mem_parEdges.mpr (by rw [hends_old g, mem_parEdges.mp hf, Sym2.map_mk])
          | inr u_unit => cases u_unit; exact absurd (mem_parEdges.mp hf).symm hpair_ne
        · cases f₁ with
          | inr u1 => cases u1; exact absurd (mem_parEdges.mp hf₁).symm hpair_ne
          | inl g1 =>
            cases f₂ with
            | inr u2 => cases u2; exact absurd (mem_parEdges.mp hf₂).symm hpair_ne
            | inl g2 => exact congrArg Sum.inl (Subtype.ext heq)
        · have hg_e := mem_parEdges.mp hg
          have hne1 : g ≠ e₁ := fun h => by rw [h, he1] at hg_e; rcases Sym2.eq_iff.mp hg_e with ⟨h', _⟩ | ⟨h', _⟩; exact hwv h'.symm; exact u'.2 h'.symm
          have hne2 : g ≠ e₂ := fun h => by rw [h, he2] at hg_e; rcases Sym2.eq_iff.mp hg_e with ⟨h', _⟩ | ⟨h', _⟩; exact hwv h'.symm; exact u'.2 h'.symm
          have hne3 : g ≠ e₃ := fun h => by rw [h, he3] at hg_e; rcases Sym2.eq_iff.mp hg_e with ⟨h', _⟩ | ⟨h', _⟩; exact hwv h'.symm; exact u'.2 h'.symm
          refine ⟨Sum.inl ⟨g, hne1, hne2, hne3⟩, mem_parEdges.mpr ?_, rfl⟩
          apply Sym2.map.injective Subtype.val_injective
          rw [← hends_old ⟨g, hne1, hne2, hne3⟩, hg_e, Sym2.map_mk]
      have hq2 : 2 ≤ (parEdges M w u'.1).card := by
        have h1 := edgeWeight_add_par_add_one hL' hed_ends
        rw [hdeg_other' u' huw', hpar_wu] at h1
        have := hdeg3 u'.1; omega
      let B : Finset V := {v, w, u'.1}
      let C := M.cutEdges B
      let P_ot := (parEdges M' w' u').erase ed
      -- Map `C` injectively into neighbors of `ed` in `M'` (sending `e₃ ↦ e₀`, other `f ↦ Sum.inl f`), disjoint from `P_ot`!
      have hC_map : ∀ f ∈ C, ∃ f' : E',
          (f' = e₀ ∧ f = e₃ ∨ ∃ g : E_sub, f' = Sum.inl g ∧ g.1 = f) ∧
          f' ≠ ed ∧ ∃ y', y' ∈ M'.ends ed ∧ y' ∈ M'.ends f' := by
        intro f hfC
        obtain ⟨a, b, hab, haB, hbB⟩ := mem_cutEdges.mp hfC
        have hne1 : f ≠ e₁ := fun h => by
          rw [h, he1] at hab
          rcases Sym2.eq_iff.mp hab with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hbB (by simp [B, ← h2])
          · exact hbB (by simp [B, ← h1])
        have hne2 : f ≠ e₂ := fun h => by
          rw [h, he2] at hab
          rcases Sym2.eq_iff.mp hab with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hbB (by simp [B, ← h2])
          · exact hbB (by simp [B, ← h1])
        by_cases he_3 : f = e₃
        · refine ⟨e₀, Or.inl ⟨rfl, he_3⟩, fun heq => hpair_ne (by rw [← hed_ends, ← heq]),
            w', by rw [hed_ends]; exact Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        · let g : E_sub := ⟨f, hne1, hne2, he_3⟩
          have hav : a ≠ v := he_no_v g a (by rw [hab]; exact Sym2.mem_mk_left _ _)
          have hawu : a = w ∨ a = u'.1 := by
            simp only [B, Finset.mem_insert, Finset.mem_singleton] at haB
            rcases haB with rfl | rfl | rfl; exact absurd rfl hav; exact Or.inl rfl; exact Or.inr rfl
          refine ⟨Sum.inl g, Or.inr ⟨g, rfl, rfl⟩, fun heq => ?_, ?_⟩
          · have hm : M.ends f = s(w, u'.1) := by rw [hends_old g, heq, hed_ends, Sym2.map_mk]
            rcases Sym2.eq_iff.mp (hab.symm.trans hm) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hbB (by simp [B])
          · rcases hawu with rfl | hau
            · exact ⟨w', by rw [hed_ends]; exact Sym2.mem_mk_left _ _,
                (mem_liftSym2Sub (he_no_v g) w').mpr (by rw [hab]; exact Sym2.mem_mk_left _ _)⟩
            · exact ⟨u', by rw [hed_ends]; exact Sym2.mem_mk_right _ _,
                (mem_liftSym2Sub (he_no_v g) u').mpr (by rw [hab, hau]; exact Sym2.mem_mk_left _ _)⟩
      let fn : E → E' := fun f => if h : f ∈ C then Classical.choose (hC_map f h) else e₀
      let C' : Finset E' := C.image fn
      have hC'_card : C'.card = C.card := by
        refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
        have h1' : f₁ ∈ C := hf₁; have h2' : f₂ ∈ C := hf₂
        have e1q : fn f₁ = Classical.choose (hC_map f₁ h1') := dite_eq_left_of_eq_true (eq_true h1')
        have e2q : fn f₂ = Classical.choose (hC_map f₂ h2') := dite_eq_left_of_eq_true (eq_true h2')
        rw [e1q, e2q] at heq
        have h1 := (Classical.choose_spec (hC_map f₁ h1')).1
        have h2 := (Classical.choose_spec (hC_map f₂ h2')).1
        rcases h1 with ⟨ha1, rfl⟩ | ⟨g1, ha1, rfl⟩ <;> rcases h2 with ⟨ha2, rfl⟩ | ⟨g2, ha2, rfl⟩
        · rfl
        · rw [ha1, ha2] at heq; exact absurd heq (by simp [e₀])
        · rw [ha1, ha2] at heq; exact absurd heq (by simp [e₀])
        · rw [ha1, ha2] at heq; exact congrArg Subtype.val (Sum.inl.inj heq)
      have hdisj_CP : Disjoint C' P_ot := by
        rw [Finset.disjoint_left]; intro f' hf1 hf2
        obtain ⟨f, hfC, rfl⟩ := Finset.mem_image.mp hf1
        have efq : fn f = Classical.choose (hC_map f hfC) := dite_eq_left_of_eq_true (eq_true hfC)
        rw [efq] at hf2
        have hsp := (Classical.choose_spec (hC_map f hfC)).1
        have hfp' := mem_parEdges.mp (Finset.mem_of_mem_erase hf2)
        rcases hsp with ⟨ha, _⟩ | ⟨g, ha, rfl⟩
        · rw [ha] at hfp'; exact hpair_ne hfp'.symm
        · rw [ha] at hfp'
          have hfwu : M.ends g.1 = s(w, u'.1) := by rw [hends_old g, hfp', Sym2.map_mk]
          obtain ⟨_, _, hab, _, hbB⟩ := mem_cutEdges.mp hfC
          rcases Sym2.eq_iff.mp (hab.symm.trans hfwu) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hbB (by simp [B])
      have hsub_nbr : C' ∪ P_ot ⊆ Finset.univ.filter fun f' : E' => f' ≠ ed ∧ ∃ y', y' ∈ M'.ends ed ∧ y' ∈ M'.ends f' := by
        intro f' hf'
        rcases Finset.mem_union.mp hf' with h1 | h2
        · obtain ⟨f, hfC, rfl⟩ := Finset.mem_image.mp h1
          have efq : fn f = Classical.choose (hC_map f hfC) := dite_eq_left_of_eq_true (eq_true hfC)
          rw [efq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (hC_map f hfC)).2⟩
        · obtain ⟨hne, hp'⟩ := Finset.mem_erase.mp h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, w',
            by rw [hed_ends]; exact Sym2.mem_mk_left _ _, by rw [mem_parEdges.mp hp']; exact Sym2.mem_mk_left _ _⟩
      have hle := Finset.card_le_card hsub_nbr
      rw [← edgeWeight_eq_card ed, Finset.card_union_of_disjoint hdisj_CP, hC'_card,
        Finset.card_erase_of_mem (mem_parEdges.mpr hed_ends), hpar_wu] at hle
      have hC_le4 : C.card ≤ 4 := by omega
      have hout_empty : M.outsideEdges B = ∅ := by
        by_contra hne
        have hind_B : (M.inducedEdges B).Nonempty :=
          ⟨e₁, mem_inducedEdges.mpr fun t ht => by rw [he1, Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> simp [B]⟩
        have h5 := hEss5.2 B hind_B (Finset.ne_empty_iff_nonempty.mp hne)
        change 5 ≤ C.card at h5; omega
      have hz_nB : z ∉ B := by simp [B, hzv, hwz.symm, huz.symm]
      have hsub_z : M.incEdges z ⊆ C := by
        intro f hf
        obtain ⟨y, hfy, _⟩ := exists_other_end hL (mem_incEdges.mp hf)
        have hyB : y ∈ B := by
          by_contra hynB
          have hm : f ∈ M.outsideEdges B := mem_outsideEdges.mpr fun t ht => by
            rw [hfy, Sym2.mem_iff] at ht; rcases ht with rfl | rfl; exact hz_nB; exact hynB
          rw [hout_empty] at hm; exact Finset.notMem_empty _ hm
        exact mem_cutEdges.mpr ⟨y, z, hfy.trans Sym2.eq_swap, hyB, hz_nB⟩
      have := Finset.card_le_card hsub_z
      rw [M.card_incEdges z] at this
      omega

/-- **Unified Main Multigraph Theorem (Kaiser–Vrána 2012, Proposition 22 & Section 9):**
Let `M` be a finite loopless essentially `5`-edge-connected multigraph with minimum edge weight
at least `6`. For any set `D` of at most `2` edges and any even-cardinality subset `X` of
`V_{\ge 4} = {v | 4 ≤ M.degree v}`, `M - D` contains a connected `X`-join spanning `V_{\ge 4}`. -/
theorem kaiser_vrana_essential_X_join {V : Type u} {E : Type v}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
    (M : Multigraph V E) (hL : M.IsLoopless)
    (hEss5 : M.IsEssentiallyEdgeConnected 5) (hW6 : M.MinEdgeWeightGe 6)
    (D : Finset E) (hD : D.card ≤ 2)
    (X : Finset V) (hXW : X ⊆ Finset.univ.filter fun v : V => 4 ≤ M.degree v)
    (hEvenX : Even X.card) :
    ∃ (S : Finset V) (F : Finset E),
      Disjoint F D ∧ M.IsConnectedXJoin X (Finset.univ.filter fun v : V => 4 ≤ M.degree v) S F := by
  have hmain : ∀ n : ℕ, ∀ {V : Type u} {E : Type v}
      [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V],
      Fintype.card V = n →
      ∀ (M : Multigraph V E), M.IsLoopless →
      M.IsEssentiallyEdgeConnected 5 → M.MinEdgeWeightGe 6 →
      ∀ (D : Finset E), D.card ≤ 2 →
      ∀ (X : Finset V), X ⊆ (Finset.univ.filter fun v : V => 4 ≤ M.degree v) →
      Even X.card →
      ∃ (S : Finset V) (F : Finset E),
        Disjoint F D ∧ M.IsConnectedXJoin X (Finset.univ.filter fun v : V => 4 ≤ M.degree v) S F := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro V E _ _ _ _ _ hcard M hL hEss5 hW6 D hD X hXW hEvenX
      set W := Finset.univ.filter fun v : V => 4 ≤ M.degree v
      -- Trivial shortcut: `W.card ≤ 1`!
      by_cases hW1 : W.card ≤ 1
      · exact shortcut_card_le_one M W X hXW hEvenX hW1 D
      -- **Claim 0:** Isolated vertex (`M.degree v = 0`)!
      by_cases hC0 : ∃ v : V, M.degree v = 0
      · obtain ⟨v, hv0⟩ := hC0
        obtain ⟨w, hwW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
        have hwv : w ≠ v := fun h => by have := (Finset.mem_filter.mp hwW).2; subst h; omega
        have hlt : Fintype.card {u : V // u ≠ v} < n := by
          have hc : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
            rw [Fintype.card_subtype_compl, show Fintype.card {x : V // x = v} = 1 from Fintype.card_unique]
          have hpos : 0 < Fintype.card V := Fintype.card_pos
          omega
        exact reduce_deg0 hL hEss5 hW6 D hD X hXW hEvenX v hv0 ⟨⟨w, hwv⟩⟩
          (fun M' hL' hE' hW' D' hD' X' hX' hEv' =>
            @ih (Fintype.card {u : V // u ≠ v}) hlt {u : V // u ≠ v} E _ _ _ _ ⟨⟨w, hwv⟩⟩ rfl
              M' hL' hE' hW' D' hD' X' hX' hEv')
      push Not at hC0
      -- **Claim 1a:** Degree-`2` vertex with two distinct neighbors `w₁ ≠ w₂`!
      by_cases hC1a : ∃ v w₁ w₂ : V, w₁ ≠ w₂ ∧ ∃ e₁ e₂ : E,
          M.degree v = 2 ∧ M.ends e₁ = s(v, w₁) ∧ M.ends e₂ = s(v, w₂)
      · obtain ⟨v, w₁, w₂, hw12, e₁, e₂, hv2, he1, he2⟩ := hC1a
        have hw1v : w₁ ≠ v := (hL.ne_of_ends he1).symm
        have hlt : Fintype.card {u : V // u ≠ v} < n := by
          have hc : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
            rw [Fintype.card_subtype_compl, show Fintype.card {x : V // x = v} = 1 from Fintype.card_unique]
          have hpos : 0 < Fintype.card V := Fintype.card_pos
          omega
        exact reduce_deg2_split hL hEss5 hW6 D hD X hXW hEvenX v w₁ w₂ hw12 e₁ e₂ hv2 he1 he2
          (fun M' hL' hE' hW' D' hD' X' hX' hEv' =>
            @ih (Fintype.card {u : V // u ≠ v}) hlt {u : V // u ≠ v}
              ({e : E // e ≠ e₁ ∧ e ≠ e₂} ⊕ PUnit.{v + 1}) _ _ _ _ ⟨⟨w₁, hw1v⟩⟩ rfl
              M' hL' hE' hW' D' hD' X' hX' hEv')
      -- From `¬ Claim 1a`: any vertex with edges to two distinct neighbors has degree `≥ 3`!
      have hno_deg2_split : ∀ u w₁ w₂ : V, w₁ ≠ w₂ →
          (parEdges M u w₁).Nonempty → (parEdges M u w₂).Nonempty → 3 ≤ M.degree u := by
        intro u w₁ w₂ hw12 ⟨e₁, he1⟩ ⟨e₂, he2⟩
        have h1 := mem_parEdges.mp he1; have h2 := mem_parEdges.mp he2
        have hne12 : e₁ ≠ e₂ := fun h => by
          have h1' : M.ends e₁ = s(u, w₁) := h1
          rw [h, h2] at h1; rcases Sym2.eq_iff.mp h1 with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hw12 h'.symm
          · exact hL.ne_of_ends h1' h'
        have hge2 : 2 ≤ M.degree u := by
          rw [← M.card_incEdges u]
          have hsub : ({e₁, e₂} : Finset E) ⊆ M.incEdges u := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact mem_incEdges.mpr (by rw [h1]; exact Sym2.mem_mk_left _ _)
            · exact mem_incEdges.mpr (by rw [h2]; exact Sym2.mem_mk_left _ _)
          calc 2 = ({e₁, e₂} : Finset E).card := (Finset.card_pair hne12).symm
            _ ≤ _ := Finset.card_le_card hsub
        by_contra hlt3
        exact hC1a ⟨u, w₁, w₂, hw12, e₁, e₂, by omega, h1, h2⟩
      -- **Claim 1b:** Any vertex of degree `≤ 2` (all its edges go to a single neighbor `z`)!
      by_cases hC1b : ∃ v : V, M.degree v ≤ 2
      · obtain ⟨v, hv2⟩ := hC1b
        have hv_pos : 0 < (M.incEdges v).card := by rw [M.card_incEdges v]; have := hC0 v; omega
        obtain ⟨e₀, he0⟩ := Finset.card_pos.mp hv_pos
        obtain ⟨z, hze0, hzv⟩ := exists_other_end hL (mem_incEdges.mp he0)
        have hv_only_z : ∀ e : E, v ∈ M.ends e → z ∈ M.ends e := by
          intro e hve
          obtain ⟨y, hye, _⟩ := exists_other_end hL hve
          by_cases hyz : y = z
          · rw [hye, hyz]; exact Sym2.mem_mk_right _ _
          · exfalso
            have := hno_deg2_split v z y (Ne.symm hyz) ⟨e₀, mem_parEdges.mpr hze0⟩ ⟨e, mem_parEdges.mpr hye⟩
            omega
        let U : Finset V := Finset.univ.filter fun u : V => M.degree u ≤ 2 ∧ ∀ e : E, u ∈ M.ends e → z ∈ M.ends e
        have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, hv_only_z⟩
        have hzU : z ∉ U := fun h => by
          have := (Finset.mem_filter.mp h).1; have hdeg_z := (degree_add_ge_of_weight6 hL hW6 hze0).2
          have := (Finset.mem_filter.mp h).2.1; omega
        have hUW : Disjoint U W := by
          rw [Finset.disjoint_left]; intro u huU huW
          have := (Finset.mem_filter.mp huU).2.1; have := (Finset.mem_filter.mp huW).2; omega
        have hUz_ind : (M.inducedEdges (U ∪ {z})).Nonempty :=
          ⟨e₀, mem_inducedEdges.mpr fun t ht => by
            rw [hze0, Sym2.mem_iff] at ht
            rcases ht with rfl | rfl; exact Finset.mem_union_left _ hvU; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
        have hdeg_x3 : ∀ x ∉ U, x ≠ z → (parEdges M z x).Nonempty → 3 ≤ M.degree x := by
          intro x hxU hxz ⟨e, he⟩
          by_contra hlt3
          apply hxU; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, fun f hfx => ?_⟩
          obtain ⟨y, hfy, _⟩ := exists_other_end hL hfx
          by_cases hyz : y = z
          · rw [hfy, hyz]; exact Sym2.mem_mk_right _ _
          · exfalso
            have := hno_deg2_split x z y (Ne.symm hyz)
              ⟨e, mem_parEdges.mpr ((mem_parEdges.mp he).trans Sym2.eq_swap)⟩ ⟨f, mem_parEdges.mpr hfy⟩
            omega
        have hlt : Fintype.card {u : V // u ∉ U} < n := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard]
          have hpos : 0 < U.card := Finset.card_pos.mpr ⟨v, hvU⟩
          have hle : U.card ≤ Fintype.card V := Finset.card_le_univ U
          omega
        exact reduce_pendant hL hEss5 hW6 D hD X hXW hEvenX z U hzU hUW
          (fun u hu => (Finset.mem_filter.mp hu).2.2) hUz_ind hdeg_x3 hno_deg2_split
          (fun M' hL' hE' hW' D' hD' X' hX' hEv' =>
            @ih (Fintype.card {u : V // u ∉ U}) hlt {u : V // u ∉ U}
              {e : E // ∀ u ∈ M.ends e, u ∉ U} _ _ _ _ ⟨⟨z, hzU⟩⟩ rfl
              M' hL' hE' hW' D' hD' X' hX' hEv')
      -- From `¬ Claim 1b`: `∀ u : V, 3 ≤ M.degree u`!
      have hdeg3 : ∀ u : V, 3 ≤ M.degree u := by
        intro u; by_contra hlt3; exact hC1b ⟨u, by omega⟩
      -- **Claim 2a:** Degree-`3` vertex whose 3 edges all go to a single neighbor `z ≠ v`!
      by_cases hC2a : ∃ v z : V, z ≠ v ∧ M.degree v = 3 ∧ ∀ e : E, v ∈ M.ends e → z ∈ M.ends e
      · obtain ⟨v, z, hzv, hv3, hv_only_z⟩ := hC2a
        obtain ⟨e₀, he0⟩ := Finset.card_pos.mp (by rw [M.card_incEdges v]; omega : 0 < (M.incEdges v).card)
        let U : Finset V := {v}
        have hzU : z ∉ U := by simp [U, hzv]
        have hUW : Disjoint U W := by
          rw [Finset.disjoint_singleton_left]; intro hvW
          have := (Finset.mem_filter.mp hvW).2; omega
        have hU_only_z : ∀ u ∈ U, ∀ e : E, u ∈ M.ends e → z ∈ M.ends e := fun u hu => by
          rw [Finset.mem_singleton.mp hu]; exact hv_only_z
        have hUz_ind : (M.inducedEdges (U ∪ {z})).Nonempty := by
          have hv_in : v ∈ M.ends e₀ := mem_incEdges.mp he0
          have hz_in : z ∈ M.ends e₀ := hv_only_z e₀ hv_in
          have he0_ends := ends_eq_pair_of_mem hzv.symm hv_in hz_in
          exact ⟨e₀, mem_inducedEdges.mpr fun t ht => by
            rw [he0_ends, Sym2.mem_iff] at ht
            rcases ht with rfl | rfl <;> simp [U]⟩
        have hlt : Fintype.card {u : V // u ∉ U} < n := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard]
          have hpos : 0 < U.card := by simp [U]
          have hle : U.card ≤ Fintype.card V := Finset.card_le_univ U
          omega
        exact reduce_pendant hL hEss5 hW6 D hD X hXW hEvenX z U hzU hUW
          hU_only_z hUz_ind (fun x _ _ _ => hdeg3 x) hno_deg2_split
          (fun M' hL' hE' hW' D' hD' X' hX' hEv' =>
            @ih (Fintype.card {u : V // u ∉ U}) hlt {u : V // u ∉ U}
              {e : E // ∀ u ∈ M.ends e, u ∉ U} _ _ _ _ ⟨⟨z, hzU⟩⟩ rfl
              M' hL' hE' hW' D' hD' X' hX' hEv')
      -- **Claim 2b:** Degree-`3` vertex with `2 ≤ (parEdges M v w).card`!
      by_cases hC2b : ∃ v w : V, M.degree v = 3 ∧ 2 ≤ (parEdges M v w).card
      · obtain ⟨v, w, hv3, hpar2⟩ := hC2b
        obtain ⟨e₁, he1, e₂, he2, he12⟩ := Finset.one_lt_card.mp (by omega : 1 < (parEdges M v w).card)
        have he1_e := mem_parEdges.mp he1; have he2_e := mem_parEdges.mp he2
        have hwv : w ≠ v := (hL.ne_of_ends he1_e).symm
        -- Since `¬ Claim 2a`, `v` has an incident edge `e₃` NOT incident to `w`!
        have hex_e3 : ∃ e₃ : E, v ∈ M.ends e₃ ∧ w ∉ M.ends e₃ := by
          by_contra hall; push Not at hall
          exact hC2a ⟨v, w, hwv, hv3, hall⟩
        obtain ⟨e₃, hv_e3, hw_ne3⟩ := hex_e3
        obtain ⟨z, he3_e, hzv⟩ := exists_other_end hL hv_e3
        have hwz : w ≠ z := fun h => hw_ne3 (by rw [he3_e, h]; exact Sym2.mem_mk_right _ _)
        have hlt : Fintype.card {u : V // u ≠ v} < n := by
          have hc : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
            rw [Fintype.card_subtype_compl, show Fintype.card {x : V // x = v} = 1 from Fintype.card_unique]
          have hpos : 0 < Fintype.card V := Fintype.card_pos
          omega
        exact reduce_deg3_par2 hL hEss5 hW6 hdeg3 D hD X hXW hEvenX v w z hwz e₁ e₂ e₃ he12
          hv3 he1_e he2_e he3_e
          (fun M' hL' hE' hW' D' hD' X' hX' hEv' =>
            @ih (Fintype.card {u : V // u ≠ v}) hlt {u : V // u ≠ v}
              ({e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ e₃} ⊕ PUnit.{v + 1}) _ _ _ _ ⟨⟨w, hwv⟩⟩ rfl
              M' hL' hE' hW' D' hD' X' hX' hEv')
      -- **Base Case:** Every vertex has degree `≥ 3` AND no degree-`3` vertex has parallel edges!
      have hdeg3_simple : ∀ v : V, M.degree v = 3 → ∀ w : V, (parEdges M v w).card ≤ 1 := by
        intro v hv3 w; by_contra hgt; exact hC2b ⟨v, w, hv3, by omega⟩
      exact base_case_essential_X_join hL hEss5 hW6 hdeg3 hdeg3_simple D hD X hXW hEvenX
  exact hmain (Fintype.card V) rfl M hL hEss5 hW6 D hD X hXW hEvenX

/-- **Proposition 22 (`p:multigraph`, Kaiser–Vrána 2012):**
Every finite loopless essentially `5`-edge-connected multigraph `M` with minimum edge weight
at least `6` contains a connected Eulerian subgraph spanning `{v | 4 ≤ M.degree v}`. -/
theorem kaiser_vrana_dominating_eulerian {V : Type u} {E : Type v}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty V]
    (M : Multigraph V E) (hL : M.IsLoopless)
    (hEss5 : M.IsEssentiallyEdgeConnected 5) (hW6 : M.MinEdgeWeightGe 6) :
    ∃ (S : Finset V) (F : Finset E),
      M.IsConnectedEulerianSpanning (Finset.univ.filter fun v : V => 4 ≤ M.degree v) S F := by
  obtain ⟨S, F, _, hJoin⟩ := kaiser_vrana_essential_X_join M hL hEss5 hW6 ∅ (by simp)
    ∅ (Finset.empty_subset _) (by simp)
  exact ⟨S, F, hJoin⟩

end InductionStep

end KaiserVrana
