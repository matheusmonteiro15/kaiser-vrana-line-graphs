module

public import KaiserVrana.PlaneSeq

/-!
# The Skeletal Lemma (Kaiser–Vrána 2020)

Implements Section 5 of Kaiser–Vrána (2020), *Quasigraphs and skeletal partitions*
(`arXiv:2001.00037`):
- `quasicycle_other_path`: removing any edge `e` from a quasicycle `γ` leaves a path between its
  two endpoints using only hyperedges `h ≠ e` of `γ`.
- `qc_addition` (Lemma 9, `l:qc-addition`): if `γ` is a quasicycle in `overline(π / Q)` inside
  `X` with a redundant leading hyperedge `e`, then `π + (uv)_e` is anticonnected on `X` for
  vertices `u, v ∈ e` in the two classes of `γ(e)`.
- `sigLt_addEdge` (Lemma 13, `l:stable`): adding `(uv)_e` across `ptn H π i j` inside its
  predecessor class `X` strictly improves the signature (`SigLt H π (π + (uv)_e)`).
- `better_deleteEdge_of_cross` and `better_deleteEdge_of_part` (Lemma 14, `l:stable-cycle`):
  removing a non-bridge edge `e` from `π` yields `Better H π (π - e)`.
- `skeletal_enhancing` (Theorem 7, `t:enhancing`) and `exists_acyclic_skeletal` (Corollary 8,
  `cor:main`): every finite `3`-hypergraph admits an acyclic quasigraph `π` and a `π`-skeletal
  partition `P`.
-/

@[expose] public section

namespace KaiserVrana

variable {V E : Type*}

/-! ### Cycle Connectivity Helper for Quasicycles -/

section QuasicycleHelpers

/-- In any quasicycle `γ` on a `3`-hypergraph `H`, if `e` is used by `γ` with `γ.rep e = {a, b}`,
then `a` and `b` are joined by a chain of edges `h ≠ e` used by `γ`! -/
theorem quasicycle_other_path [DecidableEq V] [DecidableEq E] {H : Hypergraph3 V E}
    {γ : Quasigraph H} (hγ : γ.IsQuasicycle) {e : E} (he : γ.used e)
    {a b : V} (ha : a ∈ γ.rep e) (hb : b ∈ γ.rep e) (hab : a ≠ b) :
    Relation.ReflTransGen (fun x y : V => ∃ h : E, h ≠ e ∧ γ.used h ∧ x ∈ γ.rep h ∧ y ∈ γ.rep h)
      a b := by
  rcases hγ with ⟨e₁, e₂, hne, he₁, heq, honly⟩ | ⟨hinj, v₀, p, hp, hedges⟩
  · -- 2-cycle: parallel used hyperedges `e₁ ≠ e₂` with `γ.rep e₁ = γ.rep e₂`
    rcases honly e he with rfl | rfl
    · have he₂ : γ.used e₂ := by rw [Quasigraph.used, ← heq]; exact he₁
      exact Relation.ReflTransGen.single ⟨e₂, hne.symm, he₂, heq ▸ ha, heq ▸ hb⟩
    · exact Relation.ReflTransGen.single ⟨e₁, hne, he₁, heq.symm ▸ ha, heq.symm ▸ hb⟩
  · -- Simple cycle `p : γ.simpleGraph.Walk v₀ v₀` whose edges are precisely `{γ.toMultigraph.ends h}`
    have hcard_e : (γ.rep e).card = 2 := (γ.used_iff_card_eq_two e).mp he
    have hrep_e : γ.rep e = {a, b} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hab, hcard_e]
    have hend_e : γ.toMultigraph.ends ⟨e, he⟩ = s(a, b) := by
      simp only [Quasigraph.toMultigraph]
      exact finsetPairSym2_eq_mk hcard_e hrep_e
    have hsab : s(a, b) ∈ p.edges := (hedges s(a, b)).mpr ⟨⟨e, he⟩, hend_e⟩
    -- Rotate the cycle `p` to start at `a`, or extract the complementary path in `p` avoiding `s(a, b)`.
    -- Every edge `s(x, y) ∈ p.edges` with `s(x, y) ≠ s(a, b)` comes from some `h ≠ e`!
    have hedge_step : ∀ {x y : V}, s(x, y) ∈ p.edges → s(x, y) ≠ s(a, b) →
        ∃ h : E, h ≠ e ∧ γ.used h ∧ x ∈ γ.rep h ∧ y ∈ γ.rep h := by
      intro x y hmem hne_ab
      obtain ⟨⟨h, hh⟩, hhend⟩ := (hedges s(x, y)).mp hmem
      have hhe : h ≠ e := by
        intro hEq; subst hEq
        exact hne_ab (hhend.symm.trans hend_e)
      have hh2 := (γ.used_iff_card_eq_two h).mp hh
      have hx : x ∈ γ.rep h := (mem_finsetPairSym2 hh2 x).mp
        (by change x ∈ γ.toMultigraph.ends ⟨h, hh⟩; rw [hhend]; exact Sym2.mem_mk_left x y)
      have hy : y ∈ γ.rep h := (mem_finsetPairSym2 hh2 y).mp
        (by change y ∈ γ.toMultigraph.ends ⟨h, hh⟩; rw [hhend]; exact Sym2.mem_mk_right x y)
      exact ⟨h, hhe, hh, hx, hy⟩
    -- For any trail `q : G.Walk u w` with `q.edges.Nodup` and `s(a, b) ∈ q.edges`,
    -- `q` splits at `s(a, b)` into a prefix and suffix whose edges are all `≠ s(a, b)`.
    have hsplit : ∀ {u w : V} (q : γ.simpleGraph.Walk u w), q.edges.Nodup → s(a, b) ∈ q.edges →
        (Relation.ReflTransGen (fun x y => s(x, y) ∈ q.edges ∧ s(x, y) ≠ s(a, b)) u a ∧
         Relation.ReflTransGen (fun x y => s(x, y) ∈ q.edges ∧ s(x, y) ≠ s(a, b)) b w) ∨
        (Relation.ReflTransGen (fun x y => s(x, y) ∈ q.edges ∧ s(x, y) ≠ s(a, b)) u b ∧
         Relation.ReflTransGen (fun x y => s(x, y) ∈ q.edges ∧ s(x, y) ≠ s(a, b)) a w) := by
      intro u w q
      induction q with
      | nil => intro _ h; simp at h
      | @cons u₁ u₂ w hadj q' ih =>
        intro hnd hmem
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hmem
        rcases hmem with heq_ab | hmem'
        · -- The first edge `s(u₁, u₂)` is `s(a, b)`, so every edge of `q'` is `≠ s(a, b)`!
          have hall : ∀ {x y : V} (r : γ.simpleGraph.Walk x y),
              (∀ s ∈ r.edges, s ∈ q'.edges) →
              Relation.ReflTransGen
                (fun z₁ z₂ => s(z₁, z₂) ∈ s(u₁, u₂) :: q'.edges ∧ s(z₁, z₂) ≠ s(a, b)) x y := by
            intro x y r hr
            induction r with
            | nil => exact Relation.ReflTransGen.refl
            | @cons x₁ x₂ y _ r' ihr =>
              have h1 : s(x₁, x₂) ∈ q'.edges := hr _ (List.mem_cons_self ..)
              have hne1 : s(x₁, x₂) ≠ s(a, b) := by
                intro h'; rw [h', heq_ab] at h1; exact hnd.1 h1
              exact Relation.ReflTransGen.head ⟨List.mem_cons_of_mem _ h1, hne1⟩
                (ihr (fun s hs => hr s (List.mem_cons_of_mem _ hs)))
          have hq' := hall q' (fun _ h => h)
          rcases Sym2.eq_iff.mp heq_ab.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨Relation.ReflTransGen.refl, hq'⟩
          · exact Or.inr ⟨Relation.ReflTransGen.refl, hq'⟩
        · have hne1 : s(u₁, u₂) ≠ s(a, b) := fun h' => hnd.1 (h'.symm ▸ hmem')
          have hmono : ∀ {x y : V},
              Relation.ReflTransGen (fun z₁ z₂ => s(z₁, z₂) ∈ q'.edges ∧ s(z₁, z₂) ≠ s(a, b)) x y →
              Relation.ReflTransGen
                (fun z₁ z₂ => s(z₁, z₂) ∈ s(u₁, u₂) :: q'.edges ∧ s(z₁, z₂) ≠ s(a, b)) x y := by
            intro x y hr
            induction hr with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hs ihs => exact ihs.tail ⟨List.mem_cons_of_mem _ hs.1, hs.2⟩
          rcases ih hnd.2 hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Relation.ReflTransGen.head ⟨List.mem_cons_self .., hne1⟩ (hmono h1),
              hmono h2⟩
          · exact Or.inr ⟨Relation.ReflTransGen.head ⟨List.mem_cons_self .., hne1⟩ (hmono h1),
              hmono h2⟩
    have hsym : ∀ {x y : V},
        Relation.ReflTransGen (fun z₁ z₂ => s(z₁, z₂) ∈ p.edges ∧ s(z₁, z₂) ≠ s(a, b)) x y →
        Relation.ReflTransGen (fun z₁ z₂ => s(z₁, z₂) ∈ p.edges ∧ s(z₁, z₂) ≠ s(a, b)) y x := by
      intro x y hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        exact Relation.ReflTransGen.head
          ⟨by rw [Sym2.eq_swap]; exact hs.1, by rw [Sym2.eq_swap]; exact hs.2⟩ ih
    have hpath_ab :
        Relation.ReflTransGen (fun z₁ z₂ => s(z₁, z₂) ∈ p.edges ∧ s(z₁, z₂) ≠ s(a, b)) a b := by
      rcases hsplit p hp.edges_nodup hsab with ⟨hva, hbv⟩ | ⟨hvb, hav⟩
      · exact (hsym hva).trans (hsym hbv)
      · exact hav.trans hvb
    have hlift : ∀ {x y : V},
        Relation.ReflTransGen (fun z₁ z₂ => s(z₁, z₂) ∈ p.edges ∧ s(z₁, z₂) ≠ s(a, b)) x y →
        Relation.ReflTransGen (fun z₁ z₂ => ∃ h : E, h ≠ e ∧ γ.used h ∧ z₁ ∈ γ.rep h ∧ z₂ ∈ γ.rep h) x y := by
      intro x y hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih => exact ih.tail (hedge_step hs.1 hs.2)
    exact hlift hpath_ab

/-- Every vertex active in a quasicycle `γ` (i.e. appearing in `γ.rep f` for some used `f`)
is joined to any other active vertex of `γ` by a chain of edges used by `γ`. -/
theorem quasicycle_connected_active [DecidableEq V] [DecidableEq E] {H : Hypergraph3 V E}
    {γ : Quasigraph H} (hγ : γ.IsQuasicycle) {e₁ e₂ : E} (he₁ : γ.used e₁) (he₂ : γ.used e₂)
    {a b : V} (ha : a ∈ γ.rep e₁) (hb : b ∈ γ.rep e₂) :
    Relation.ReflTransGen (fun x y : V => ∃ h : E, γ.used h ∧ x ∈ γ.rep h ∧ y ∈ γ.rep h) a b := by
  rcases hγ with ⟨f₁, f₂, _, hf₁, heq, honly⟩ | ⟨_, v₀, p, _, hedges⟩
  · have ha' : a ∈ γ.rep f₁ := by
      rcases honly e₁ he₁ with rfl | rfl; exact ha; exact heq.symm ▸ ha
    have hb' : b ∈ γ.rep f₁ := by
      rcases honly e₂ he₂ with rfl | rfl; exact hb; exact heq.symm ▸ hb
    exact Relation.ReflTransGen.single ⟨f₁, hf₁, ha', hb'⟩
  · have hedge_mem : ∀ {e : E} (he : γ.used e) {x : V}, x ∈ γ.rep e →
        ∃ y : V, s(x, y) ∈ p.edges := by
      intro e he x hx
      have h2 := (γ.used_iff_card_eq_two e).mp he
      obtain ⟨u, w, huw, hrep⟩ := Finset.card_eq_two.mp h2
      have hs : s(u, w) ∈ p.edges := (hedges s(u, w)).mpr
        ⟨⟨e, he⟩, by simp only [Quasigraph.toMultigraph]; exact finsetPairSym2_eq_mk h2 hrep⟩
      rw [hrep, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨w, hs⟩
      · exact ⟨u, by rwa [Sym2.eq_swap]⟩
    obtain ⟨a', ha'⟩ := hedge_mem he₁ ha
    obtain ⟨b', hb'⟩ := hedge_mem he₂ hb
    have hmem_sup : ∀ {x y : V}, s(x, y) ∈ p.edges → x ∈ p.support := fun h =>
      SimpleGraph.Walk.fst_mem_support_of_mem_edges p h
    have hreach : ∀ {u w : V} (q : γ.simpleGraph.Walk u w) {x : V}, x ∈ q.support →
        Relation.ReflTransGen (fun z₁ z₂ => ∃ h : E, γ.used h ∧ z₁ ∈ γ.rep h ∧ z₂ ∈ γ.rep h)
          u x := by
      intro u w q
      induction q with
      | nil =>
        intro x hx
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst hx; exact Relation.ReflTransGen.refl
      | @cons u₁ u₂ w hadj q' ih =>
        intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Relation.ReflTransGen.refl
        · obtain ⟨_, h, hu₁, hu₂⟩ := hadj
          exact Relation.ReflTransGen.head ⟨h, ⟨u₁, hu₁⟩, hu₁, hu₂⟩ (ih hx')
    have hsym : ∀ {x y : V},
        Relation.ReflTransGen (fun z₁ z₂ => ∃ h : E, γ.used h ∧ z₁ ∈ γ.rep h ∧ z₂ ∈ γ.rep h) x y →
        Relation.ReflTransGen (fun z₁ z₂ => ∃ h : E, γ.used h ∧ z₁ ∈ γ.rep h ∧ z₂ ∈ γ.rep h) y x := by
      intro x y hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        obtain ⟨h, hh, hx, hy⟩ := hs
        exact Relation.ReflTransGen.head ⟨h, hh, hy, hx⟩ ih
    exact (hsym (hreach p (hmem_sup ha'))).trans (hreach p (hmem_sup hb'))

end QuasicycleHelpers

/-! ### Lemma 9 (`l:qc-addition`) -/

section Lemma9

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- Lemma 9 (`l:qc-addition`): let `Q` be a `π`-solid partition of `V`, `X ⊆ V` a subset on
which `π` is anticonnected such that every class of `Q` is either contained in `X` or disjoint
from `X`. Suppose `γ` is a quasicycle in `overline(π / Q)` whose active classes are all subsets
of `X`, and `e` is a redundant hyperedge used by `γ` with `γ(e) = {Q₁, Q₂}`. Then for any
`u ∈ H.verts e ∩ Q₁` and `v ∈ H.verts e ∩ Q₂`, `π + (uv)_e` is anticonnected on `X`. -/
theorem qc_addition {H : Hypergraph3 V E} {π : Quasigraph H} {Q : VPart V}
    (hQsolid : IsSolid H π Q) {X : Finset V} (hantiX : AnticonnectedOn H π X)
    {γ : Quasigraph (π.contract Q).complement} (hγ : γ.IsQuasicycle)
    (hγX : ∀ f, γ.used f → ∀ A ∈ γ.rep f, A.1 ⊆ X)
    {e : {e : {e : E // Crosses Q (H.verts e)} // ¬ (π.contract Q).used e}}
    (he_used : γ.used e) (hred : IsRedundant H π Q e.1.1)
    {Q₁ Q₂ : {A : Finset V // A ∈ Q.parts}}
    (hQ₁ : Q₁ ∈ γ.rep e) (hQ₂ : Q₂ ∈ γ.rep e) (hQne : Q₁ ≠ Q₂)
    {u v : V} (hu_e : u ∈ H.verts e.1.1) (hu_Q₁ : u ∈ Q₁.1)
    (hv_e : v ∈ H.verts e.1.1) (hv_Q₂ : v ∈ Q₂.1) :
    let huv : u ≠ v := fun h => hQne (Subtype.ext (Q.eq_of_mem_parts Q₁.2 Q₂.2 hu_Q₁ (h ▸ hv_Q₂)))
    AnticonnectedOn H (π.addEdge e.1.1 u v hu_e hv_e huv) X := by
  intro huv
  -- Step 1: Every `A ∈ Q.parts` is anticonnected for `π` in `H - e` (since `e` is not a `Q`-antibridge).
  have hQ_anti_del : ∀ A ∈ Q.parts,
      AnticonnectedOn (H.deleteEdge e.1.1) (π.restrictDeleteEdge e.1.1) A := by
    intro A hA
    by_cases hcard : (H.verts e.1.1 ∩ A).card ≤ 1
    · exact anticonnectedOn_deleteEdge hcard (hQsolid A hA).2
    · have hle2 : (H.verts e.1.1 ∩ A).card ≤ 2 := by
        have hcross : Crosses Q (H.verts e.1.1) := e.1.2
        obtain ⟨B₁, hB₁, B₂, hB₂, hBne, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := hcross
        simp only [Finset.mem_inter] at hw₁ hw₂
        have hex_out : ∃ w ∈ H.verts e.1.1, w ∉ A := by
          by_cases h1 : B₁ = A
          · exact ⟨w₂, hw₂.1, fun hw₂A => hBne (h1.trans (Q.eq_of_mem_parts hA hB₂ hw₂A hw₂.2))⟩
          · exact ⟨w₁, hw₁.1, fun hw₁A => h1 (Q.eq_of_mem_parts hB₁ hA hw₁.2 hw₁A)⟩
        obtain ⟨w, hwe, hwA⟩ := hex_out
        have hss : H.verts e.1.1 ∩ A ⊂ H.verts e.1.1 := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨Finset.inter_subset_left, fun heq => hwA (Finset.mem_inter.mp (heq.symm ▸ hwe)).2⟩
        have hlt := Finset.card_lt_card hss
        have hle3 := H.card_verts_le_three e.1.1
        omega
      have hcard2 : (H.verts e.1.1 ∩ A).card = 2 := by omega
      by_contra hnot
      exact hred.2.2 ⟨A, hA, hcard2, hred.2.1, hnot⟩
  -- Step 2: By `quasicycle_other_path`, there is a chain from `Q₁` to `Q₂` in `γ` avoiding `e`.
  have hchain := quasicycle_other_path hγ he_used hQ₁ hQ₂ hQne
  -- Step 3: Prove by induction along `hchain` that there is a subset `U ⊆ X` with `Q₁.1 ⊆ U`,
  -- `B.1 ⊆ U`, and `AnticonnectedOn (H - e) π U`.
  have hmerge : ∀ {B : {A : Finset V // A ∈ Q.parts}},
      Relation.ReflTransGen
        (fun A₁ A₂ => ∃ h, h ≠ e ∧ γ.used h ∧ A₁ ∈ γ.rep h ∧ A₂ ∈ γ.rep h) Q₁ B →
      ∃ U : Finset V, U ⊆ X ∧ Q₁.1 ⊆ U ∧ B.1 ⊆ U ∧
        AnticonnectedOn (H.deleteEdge e.1.1) (π.restrictDeleteEdge e.1.1) U := by
    intro B hr
    induction hr with
    | refl =>
      exact ⟨Q₁.1, hγX e he_used Q₁ hQ₁, Finset.Subset.refl _, Finset.Subset.refl _,
        hQ_anti_del Q₁.1 Q₁.2⟩
    | @tail B₁ B₂ _ hstep ih =>
      obtain ⟨U, hUX, hQ₁U, hB₁U, hUanti⟩ := ih
      by_cases hB₁B₂ : B₁ = B₂
      · exact ⟨U, hUX, hQ₁U, hB₁B₂ ▸ hB₁U, hUanti⟩
      obtain ⟨h, hne, hh_used, hB₁h, hB₂h⟩ := hstep
      have hB₂X : B₂.1 ⊆ X := hγX h hh_used B₂ hB₂h
      have hh_ne_e : h.1.1 ≠ e.1.1 := fun heq => hne (Subtype.ext (Subtype.ext heq))
      have hh_sub_B₁ : (H.verts h.1.1 ∩ B₁.1).Nonempty := by
        have hmem := γ.rep_sub h hB₁h
        simp only [Quasigraph.complement, Hypergraph3.contract, imageParts,
          Finset.mem_filter, Finset.mem_attach, true_and] at hmem
        exact hmem
      have hh_sub_B₂ : (H.verts h.1.1 ∩ B₂.1).Nonempty := by
        have hmem := γ.rep_sub h hB₂h
        simp only [Quasigraph.complement, Hypergraph3.contract, imageParts,
          Finset.mem_filter, Finset.mem_attach, true_and] at hmem
        exact hmem
      -- Since `h ∈ (π.contract Q).complement`, `π.rep h.1.1` does NOT cross `Q`!
      have hnc_h : ¬ Crosses Q (π.rep h.1.1) := by
        intro hc
        apply h.2
        simp only [Quasigraph.used, Quasigraph.contract, hc, ↓reduceIte]
        have h2 := (crosses_iff_two_le_card_imageParts Q (π.rep h.1.1)).mp hc
        exact Finset.card_pos.mp (by omega)
      -- Therefore `π.rep h.1.1 ⊆ B₁.1 ∨ π.rep h.1.1 ⊆ B₂.1` (if `π.rep h` were in a 3rd class `C`,
      -- `h` would have ≥ 2 vertices in `C` plus 1 in `B₁` and 1 in `B₂`, ≥ 4 > 3!).
      have hrep_in : π.rep h.1.1 ⊆ U ∨ π.rep h.1.1 ⊆ B₂.1 := by
        rcases (not_crosses_iff_exists_part_subset Q (π.rep h.1.1)).mp hnc_h with hemp | ⟨C, hC, hsubC⟩
        · left; rw [hemp]; exact Finset.empty_subset _
        · by_cases hCB₁ : C = B₁.1
          · left; exact (hCB₁ ▸ hsubC).trans hB₁U
          · by_cases hCB₂ : C = B₂.1
            · right; exact hCB₂ ▸ hsubC
            · by_cases hused_h : π.used h.1.1
              · exfalso
                refine False.elim ?_
                · obtain ⟨w₁, hw₁⟩ := hh_sub_B₁
                  obtain ⟨w₂, hw₂⟩ := hh_sub_B₂
                  simp only [Finset.mem_inter] at hw₁ hw₂
                  have hw₁C : w₁ ∉ C := fun hwC => hCB₁ (Q.eq_of_mem_parts hC B₁.2 hwC hw₁.2)
                  have hw₂C : w₂ ∉ C := fun hwC => hCB₂ (Q.eq_of_mem_parts hC B₂.2 hwC hw₂.2)
                  have hw₁₂ : w₁ ≠ w₂ := fun heq =>
                    hB₁B₂ (Subtype.ext (Q.eq_of_mem_parts B₁.2 B₂.2 hw₁.2 (heq ▸ hw₂.2)))
                  have hsub_all : π.rep h.1.1 ∪ {w₁, w₂} ⊆ H.verts h.1.1 := by
                    refine Finset.union_subset (π.rep_sub h.1.1) ?_
                    intro z hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact hw₁.1
                    · exact hw₂.1
                  have hdisj : Disjoint (π.rep h.1.1) {w₁, w₂} := by
                    rw [Finset.disjoint_right]
                    intro z hz hzrep
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact hw₁C (hsubC hzrep)
                    · exact hw₂C (hsubC hzrep)
                  have h4 : 4 ≤ (H.verts h.1.1).card := by
                    calc 4 = 2 + 2 := rfl
                      _ = (π.rep h.1.1).card + ({w₁, w₂} : Finset V).card := by
                            rw [(π.used_iff_card_eq_two h.1.1).mp hused_h, Finset.card_pair hw₁₂]
                      _ = (π.rep h.1.1 ∪ {w₁, w₂}).card := (Finset.card_union_of_disjoint hdisj).symm
                      _ ≤ (H.verts h.1.1).card := Finset.card_le_card hsub_all
                  have h3 := H.card_verts_le_three h.1.1
                  omega
              · left
                rw [(π.not_used_iff_eq_empty h.1.1).mp hused_h]
                exact Finset.empty_subset _
      by_cases hB₁B₂ : B₁ = B₂
      · exact ⟨U, hUX, hQ₁U, hB₁B₂ ▸ hB₁U, hUanti⟩
      · refine ⟨U ∪ B₂.1, Finset.union_subset hUX hB₂X, hQ₁U.trans Finset.subset_union_left,
          Finset.subset_union_right, ?_⟩
        refine anticonnectedOn_union hUanti (hQ_anti_del B₂.1 B₂.2) (Or.inr ⟨⟨h.1.1, hh_ne_e⟩, ?_, hh_sub_B₂, hrep_in⟩)
        obtain ⟨w, hw⟩ := hh_sub_B₁
        exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hB₁U (Finset.mem_inter.mp hw).2⟩⟩
  obtain ⟨U, hUX, hQ₁U, hQ₂U, hUanti⟩ := hmerge hchain
  -- Step 4: Since `π` is anticonnected on `U` in `H - e`, `ρ = π + (uv)_e` is ALSO anticonnected
  -- on `U` in `H` (since `π` and `ρ` agree on all edges of `H - e`, and `H - e ⊆ H`).
  set ρ := π.addEdge e.1.1 u v hu_e hv_e huv
  have hUanti_ρ : AnticonnectedOn H ρ U := by
    intro R hR
    obtain ⟨⟨f, hfe⟩, hcross, A, hA, hrep⟩ := hUanti R hR
    exact ⟨f, hcross, A, hA, by simpa [ρ, Quasigraph.restrictDeleteEdge, hfe] using hrep⟩
  -- Step 5 (Claim 2, `cl:rho-anti`): Since `π` is anticonnected on `X`, `u, v ∈ U ⊆ X`, and `ρ`
  -- is anticonnected on `U`, Lemma 5(i) (`anticonnectedOn_addEdge`) gives `AnticonnectedOn H ρ X`!
  exact anticonnectedOn_addEdge hUX e.1.1 u v hu_e hv_e huv (hQ₁U hu_Q₁) (hQ₂U hv_Q₂) hantiX hUanti_ρ

end Lemma9

/-- Helper: `leadingEdgesTable` depends on `π` only through `π.contract P` and `exposureCodeTable`. -/
private theorem leadingEdgesTable_congr {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {H : Hypergraph3 V E}
    {π ρ : Quasigraph H} {n : ℕ}
    {pπ pρ : Fin (n + 1) → VPart V} {P : VPart V}
    (hcon : ρ.contract P = π.contract P)
    (hexp : ∀ A B, exposureCodeTable H π pπ A B = exposureCodeTable H ρ pρ A B) :
    leadingEdgesTable H ρ pρ P = leadingEdgesTable H π pπ P := by
  have hexp' : exposureCodeTable H ρ pρ = exposureCodeTable H π pπ := by
    funext A B; exact (hexp A B).symm
  classical
  ext g
  dsimp only [leadingEdgesTable]
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and,
    IsLeadingEdgeTable, cycleExposureCodeTable, edgeExposureCodeTable]
  have hgen : ∀ (C₁ C₂ : Quasigraph (H.contract P)) (f₁ f₂ : Finset V → Finset V → ℕ),
      C₁ = C₂ → f₁ = f₂ →
      ((∃ γ : Quasigraph C₁.complement, γ.IsQuasicycle ∧
        ∃ e : {e // ¬ C₁.used e}, e.1.1 = g ∧ γ.used e ∧
          sInf {c | ∃ A ∈ γ.rep e, ∃ B ∈ γ.rep e, A ≠ B ∧ c = f₁ A.1 B.1} =
          sInf {c | ∃ e' : {e // ¬ C₁.used e}, γ.used e' ∧
            c = sInf {c | ∃ A ∈ γ.rep e', ∃ B ∈ γ.rep e', A ≠ B ∧ c = f₁ A.1 B.1}}) ↔
       (∃ γ : Quasigraph C₂.complement, γ.IsQuasicycle ∧
        ∃ e : {e // ¬ C₂.used e}, e.1.1 = g ∧ γ.used e ∧
          sInf {c | ∃ A ∈ γ.rep e, ∃ B ∈ γ.rep e, A ≠ B ∧ c = f₂ A.1 B.1} =
          sInf {c | ∃ e' : {e // ¬ C₂.used e}, γ.used e' ∧
            c = sInf {c | ∃ A ∈ γ.rep e', ∃ B ∈ γ.rep e', A ≠ B ∧ c = f₂ A.1 B.1}})) := by
    rintro _ _ _ _ rfl rfl; exact Iff.rfl
  exact hgen _ _ _ _ hcon hexp'

/-! ### Lemma 13 (`l:stable`) -/

section Lemma13

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

/-- Special case `(i, j) = (0, 1)` of Lemma 13: if `e` is unused by `π` and `u, v ∈ H.verts e`
lie in distinct connected components of `π*`, then `SigLt H π (π + (uv)_e)` immediately at `(0, 1)`
(no anticonnectivity hypothesis on `V` needed!). -/
theorem sigLt_addEdge_zero_one {H : Hypergraph3 V E} {π : Quasigraph H}
    {e : E} (hunused : ¬ π.used e)
    {u v : V} (hu : u ∈ H.verts e) (hv : v ∈ H.verts e) (huv : u ≠ v)
    (hsep : (ptn H π 0 1).part u ≠ (ptn H π 0 1).part v) :
    SigLt H π (π.addEdge e u v hu hv huv) := by
  set ρ := π.addEdge e u v hu hv huv
  have h1le : 1 ≤ rowWidth V := by
    have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    unfold rowWidth; omega
  have hidx_le : ptnIdx V 0 1 ≤ sigLen V := by
    unfold ptnIdx sigLen rowStride rowWidth
    have hpos : 0 < (Fintype.card V + 1) * (2 * Fintype.card V + 2) :=
      Nat.mul_pos (Nat.succ_pos _) (by omega)
    simp only [zero_mul, zero_add]
    exact hpos
  refine sigLt_of_prefixLt hidx_le ?_
  refine ⟨ptnIdx V 0 1, le_rfl, ?_, ?_⟩
  · intro m' hm'
    have hm0 : m' = 0 := by unfold ptnIdx at hm'; omega
    subst hm0
    have h0le : 0 ≤ rowWidth V := Nat.zero_le _
    rw [show (0 : ℕ) = ptnIdx V 0 0 by simp [ptnIdx]]
    exact (entryEq_ptnIdx H π ρ 0 0 h0le).mpr (by rw [ptn_zero_zero, ptn_zero_zero])
  · rw [entryLt_ptnIdx H π ρ 0 1 h1le]
    have hle : ptn H π 0 1 ≤ ptn H ρ 0 1 := by
      intro A hA
      rw [ptn_row_eq_rowStep] at hA ⊢
      simp only [rowStep, (by decide : Odd 1), ↓reduceIte, ptn_zero_zero] at hA ⊢
      rw [Finpartition.mem_bind] at hA
      obtain ⟨Y, hY, hAY⟩ := hA
      have hconn_ρ : ConnectedOn ρ A :=
        connectedOn_addEdge π e u v hu hv huv hunused (connectedOn_of_mem_componentsOn π hAY)
      obtain ⟨B, hB, hAB⟩ :=
        subset_part_componentsOn_of_connectedOn ρ ((componentsOn π Y).le hAY) hconn_ρ
      exact ⟨B, Finpartition.mem_bind.mpr ⟨Y, hY, hB⟩, hAB⟩
    refine lt_of_le_of_ne hle ?_
    intro heq
    apply hsep
    rw [heq]
    -- In `ptn H ρ 0 1`, `u` and `v` are adjacent via `e`, hence lie in the same component of `ρ` on `univ`!
    have huv_conn : ConnectedOn ρ {u, v} := by
      have hu_in : u ∈ ({u, v} : Finset V) := Finset.mem_insert_self u {v}
      have hv_in : v ∈ ({u, v} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hadj : ρ.simpleGraph.Adj u v := ⟨huv, e, by simp [ρ], by simp [ρ]⟩
      refine ⟨⟨u, hu_in⟩, fun a ha b hb => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨hu_in, hv_in, hadj⟩
      · exact Relation.ReflTransGen.single ⟨hv_in, hu_in, hadj.symm⟩
      · exact Relation.ReflTransGen.refl
    have htop_mem : (Finset.univ : Finset V) ∈ (⊤ : VPart V).parts :=
      Finpartition.mem_parts_top.mpr ⟨rfl, (Finset.univ_nonempty_iff.mpr ⟨u⟩).ne_empty⟩
    obtain ⟨B, hB, huvB⟩ := subset_part_componentsOn_of_connectedOn ρ (Finset.subset_univ _) huv_conn
    have hBmem : B ∈ (ptn H ρ 0 1).parts := by
      rw [ptn_row_eq_rowStep]
      simp only [rowStep, (by decide : Odd 1), ↓reduceIte, ptn_zero_zero]
      exact Finpartition.mem_bind.mpr ⟨Finset.univ, htop_mem, hB⟩
    have huB : u ∈ B := huvB (Finset.mem_insert_self u {v})
    have hvB : v ∈ B := huvB (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    rw [(ptn H ρ 0 1).part_eq_of_mem hBmem huB, (ptn H ρ 0 1).part_eq_of_mem hBmem hvB]

/-- Lemma 13 (`l:stable`): let `e` be unused by `π`, `(i, j) ≠ (0, 0)` with `i ≤ |V|` and
`j ≤ rowWidth V`, `u, v ∈ H.verts e` separated at `ptn H π i j` but lying in the same class `X`
of `predPtn H π i j`, and `∀ s < i, ∃ f, decisive H π s = .edge f`. If `π + (uv)_e` is
anticonnected on `X`, then `SigLt H π (π + (uv)_e)`. -/
theorem sigLt_addEdge {H : Hypergraph3 V E} {π : Quasigraph H}
    {e : E} (hunused : ¬ π.used e)
    {i j : ℕ} (hi : i ≤ Fintype.card V) (hj : j ≤ rowWidth V) (h0 : i ≠ 0 ∨ j ≠ 0)
    {X : Finset V} (hX : X ∈ (predPtn H π i j).parts)
    {u v : V} (hu : u ∈ H.verts e) (hv : v ∈ H.verts e) (huv : u ≠ v)
    (huX : u ∈ X) (hvX : v ∈ X)
    (hsep : (ptn H π i j).part u ≠ (ptn H π i j).part v)
    (hprev_edge : ∀ s < i, ∃ f : E, decisive H π s = DecisiveEdge.edge f)
    (hantiX : AnticonnectedOn H (π.addEdge e u v hu hv huv) X) :
    SigLt H π (π.addEdge e u v hu hv huv) := by
  set ρ := π.addEdge e u v hu hv huv
  have htarget_le : ptnIdx V i j ≤ sigLen V := by
    unfold ptnIdx sigLen rowStride
    have hmul : i * (rowWidth V + 2) ≤ Fintype.card V * (rowWidth V + 2) :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul]
    omega
  -- Helper: for any `(s, r)` strictly before `(i, j)`, `predPtn H π i j ≤ ptn H π s r`, so `X`
  -- is contained in a single class of `ptn H π s r`.
  have hpred_le_before : ∀ s r, r ≤ rowWidth V → ptnIdx V s r < ptnIdx V i j →
      predPtn H π i j ≤ ptn H π s r := by
    intro s r hr hlt
    have hpair : s < i ∨ (s = i ∧ r < j) := by
      unfold ptnIdx rowStride at hlt
      by_cases hsi : s < i
      · exact Or.inl hsi
      · by_cases heq : s = i
        · exact Or.inr ⟨heq, by subst heq; omega⟩
        · exfalso
          have hgt : i + 1 ≤ s := by omega
          have hmul := Nat.mul_le_mul_right (rowWidth V + 2) hgt
          rw [Nat.add_mul, one_mul] at hmul
          omega
    unfold predPtn
    split_ifs with hj0
    · subst hj0
      have hs_lt : s < i := by rcases hpair with h | ⟨_, h⟩; exact h; omega
      have hs_le : s ≤ i - 1 := by omega
      rcases lt_or_eq_of_le hs_le with hlt' | rfl
      · exact ptn_antitone H π (Or.inl hlt')
      · exact ptn_antitone_j H π (i - 1) hr
    · rcases hpair with hsi | ⟨rfl, hrj⟩
      · exact ptn_antitone H π (Or.inl hsi)
      · exact ptn_antitone_j H π s (by omega)
  -- Helper: if `u, v ∈ X ⊆ A_X` and `A ∈ P.parts` with `A ≠ A_X`, then `|e ∩ A| ≤ 1`.
  have hcard_other : ∀ {P : VPart V} {A_X A : Finset V},
      A_X ∈ P.parts → A ∈ P.parts → A ≠ A_X → X ⊆ A_X → (H.verts e ∩ A).card ≤ 1 := by
    intro P A_X A hAX hA hne hXsub
    by_contra hgt
    push Not at hgt
    have hdisj : Disjoint (H.verts e ∩ A) ({u, v} : Finset V) := by
      rw [Finset.disjoint_right]
      intro w hw hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      have hwAX : w ∈ A_X := by rcases hw with rfl | rfl <;> exact hXsub ‹_›
      exact hne (P.eq_of_mem_parts hA hAX (Finset.mem_inter.mp hmem).2 hwAX)
    have hsub : (H.verts e ∩ A) ∪ {u, v} ⊆ H.verts e := by
      refine Finset.union_subset Finset.inter_subset_left ?_
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have h4 : 4 ≤ (H.verts e).card := by
      calc 4 ≤ (H.verts e ∩ A).card + ({u, v} : Finset V).card := by rw [Finset.card_pair huv]; omega
        _ = ((H.verts e ∩ A) ∪ {u, v}).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (H.verts e).card := Finset.card_le_card hsub
    have h3 := H.card_verts_le_three e
    omega
  -- Prove `PrefixLe H π ρ k` for all `k < ptnIdx V i j` by induction on `k`!
  have hprefix_le : ∀ k < ptnIdx V i j, PrefixLe H π ρ k := by
    intro k
    induction k with
    | zero =>
      intro _
      left
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      rw [show (0 : ℕ) = ptnIdx V 0 0 by simp [ptnIdx]]
      exact (entryEq_ptnIdx H π ρ 0 0 (Nat.zero_le _)).mpr (by rw [ptn_zero_zero, ptn_zero_zero])
    | succ m ih =>
      intro hm_lt
      refine prefixLe_succ_of_le (ih (Nat.lt_of_succ_lt hm_lt)) ?_
      intro heq_m
      obtain ⟨s, r, hm1_eq, hr_lt⟩ : ∃ s r, m + 1 = s * rowStride V + r ∧ r < rowStride V :=
        ⟨(m + 1) / rowStride V, (m + 1) % rowStride V,
          by simpa [Nat.mul_comm] using (Nat.div_add_mod (m + 1) (rowStride V)).symm,
          Nat.mod_lt _ (by unfold rowStride; omega)⟩
      by_cases hr_le : r ≤ rowWidth V
      · -- Coordinate `m + 1 = ptnIdx V s r`
        have hm1_ptn : m + 1 = ptnIdx V s r := hm1_eq
        rw [hm1_ptn, entryLe_ptnIdx H π ρ s r hr_le]
        by_cases hr0 : r = 0
        · -- Case `t = 0`: `ptn s 0` comes from `decisive (s - 1)` and `ptnInf (s - 1)`.
          subst hr0
          have hs_pos : 1 ≤ s := by
            rcases Nat.eq_zero_or_pos s with rfl | h
            · simp [ptnIdx] at hm1_ptn
            · exact h
          have hseq : s = (s - 1) + 1 := by omega
          have hdec_idx : decIdx V (s - 1) = m := by
            unfold decIdx rowStride
            unfold ptnIdx rowStride at hm1_ptn
            have : s * (rowWidth V + 2) = (s - 1) * (rowWidth V + 2) + (rowWidth V + 2) := by
              rw [← Nat.succ_mul, show (s - 1).succ = s by omega]
            omega
          have hinf_idx : ptnIdx V (s - 1) (rowWidth V) ≤ m := by
            simp only [ptnIdx, decIdx] at hdec_idx ⊢; omega
          have hS_eq : ptnInf H π (s - 1) = ptnInf H ρ (s - 1) :=
            (entryEq_ptnIdx H π ρ (s - 1) (rowWidth V) le_rfl).mp (heq_m _ hinf_idx)
          have hd_eq : decisive H π (s - 1) = decisive H ρ (s - 1) :=
            (entryEq_decIdx H π ρ (s - 1)).mp (heq_m _ (hdec_idx ▸ le_rfl))
          have hs_le_i : s - 1 < i := by
            have : ptnIdx V s 0 < ptnIdx V i j := hm1_ptn ▸ hm_lt
            unfold ptnIdx rowStride at this
            by_contra hge
            have hmul : i * (rowWidth V + 2) ≤ s * (rowWidth V + 2) :=
              Nat.mul_le_mul_right _ (by omega)
            by_cases hsi : s = i
            · subst hsi; omega
            · have : i + 1 ≤ s := by omega
              have hmul2 := Nat.mul_le_mul_right (rowWidth V + 2) this
              rw [Nat.add_mul, one_mul] at hmul2
              omega
          obtain ⟨f, hdf⟩ := hprev_edge (s - 1) hs_le_i
          have hdf_ρ : decisive H ρ (s - 1) = DecisiveEdge.edge f := hd_eq.symm.trans hdf
          rw [hseq, ptn_succ_zero, ptn_succ_zero, hdf, hdf_ρ, ← hS_eq]
          set S := ptnInf H π (s - 1)
          -- `X` is contained in a single class `A_X ∈ (ptn π s 0).parts` (since `(s, 0) < (i, j)`!)
          have hle_s0 : predPtn H π i j ≤ ptn H π s 0 :=
            hpred_le_before s 0 (Nat.zero_le _) (hm1_ptn ▸ hm_lt)
          obtain ⟨AX, hAX, hXsubAX⟩ := hle_s0 hX
          -- Case (a): `f = e` is impossible because `X ⊆ AX ⊆ S_X` and `e` would be an `S_X`-antibridge,
          -- giving `|e ∩ AX| ≤ 1`, contradicting `u, v ∈ X ⊆ AX`!
          have hfe : f ≠ e := by
            intro hEq; subst hEq
            obtain ⟨_, _, _, habr⟩ := decisive_edge_spec H π hdf
            obtain ⟨SX, hSX, hSXabr⟩ := habr hunused
            -- `f` is unused, so `ptn π s 0` consists of anticomponents of `π` in `H - f`!
            have hAX_in : AX ∈ (S.bind fun Z _ =>
                anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) Z).parts := by
              rw [hseq, ptn_succ_zero, hdf] at hAX
              simpa [nextRowStart, hunused] using hAX
            rw [Finpartition.mem_bind] at hAX_in
            obtain ⟨SZ, hSZ, hAX_anti⟩ := hAX_in
            have h2_AX : 2 ≤ (H.verts f ∩ AX).card := by
              have hsub : {u, v} ⊆ H.verts f ∩ AX := by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hu, hXsubAX huX⟩
                · exact Finset.mem_inter.mpr ⟨hv, hXsubAX hvX⟩
              calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
                _ ≤ (H.verts f ∩ AX).card := Finset.card_le_card hsub
            have hSZeqSX : SZ = SX := by
              by_contra hne_S
              -- `f` has `≥ 2` vertices in `SZ` and `2` vertices in `SX`, impossible since `|f| ≤ 3`!
              have hdisj := S.disjoint hSZ hSX hne_S
              have hdisj2 : Disjoint (H.verts f ∩ SZ) (H.verts f ∩ SX) :=
                hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
              have h4 : 4 ≤ (H.verts f).card := by
                have h2_SZ : 2 ≤ (H.verts f ∩ SZ).card := h2_AX.trans
                  (Finset.card_le_card (Finset.inter_subset_inter_left
                    ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) SZ).le hAX_anti)))
                calc 4 ≤ (H.verts f ∩ SZ).card + (H.verts f ∩ SX).card := by rw [hSXabr.1]; omega
                  _ = ((H.verts f ∩ SZ) ∪ (H.verts f ∩ SX)).card :=
                        (Finset.card_union_of_disjoint hdisj2).symm
                  _ ≤ (H.verts f).card :=
                        Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
                          Finset.inter_subset_left)
              have h3 := H.card_verts_le_three f
              omega
            subst hSZeqSX
            have hle1 := card_inter_le_one_of_mem_anticomponents_antibridge
              (ptnInf_isSolid H π (s - 1) SZ hSZ).2 hSXabr hAX_anti
            omega
          -- Now `f ≠ e`, so `π.used f ↔ ρ.used f`!
          have hused_iff : π.used f ↔ ρ.used f := by
            simp [ρ, Quasigraph.used, hfe]
          by_cases husedf : π.used f
          · -- Case (c): `f` used by `π` (and `ρ`)
            have husedf_ρ : ρ.used f := hused_iff.mp husedf
            simp only [nextRowStart, husedf, husedf_ρ, ↓reduceIte]
            intro A hA
            rw [Finpartition.mem_bind] at hA
            obtain ⟨Z, hZ, hAZ⟩ := hA
            have hconn_πf : ConnectedOn (π.deleteEdge f) A :=
              connectedOn_of_mem_componentsOn (π.deleteEdge f) hAZ
            have hdel_comm : ρ.deleteEdge f = (π.deleteEdge f).addEdge e u v hu hv huv := by
              ext g x
              by_cases hgf : g = f
              · subst hgf; simp [ρ, hfe]
              · by_cases hge : g = e
                · subst hge; simp [ρ, hgf]
                · simp [ρ, hgf, hge]
            have hconn_ρf : ConnectedOn (ρ.deleteEdge f) A := by
              rw [hdel_comm]
              exact connectedOn_addEdge (π.deleteEdge f) e u v hu hv huv
                (by simp [Quasigraph.used, hfe.symm, (π.not_used_iff_eq_empty e).mp hunused])
                hconn_πf
            obtain ⟨B, hB, hAB⟩ := subset_part_componentsOn_of_connectedOn (ρ.deleteEdge f)
              ((componentsOn (π.deleteEdge f) Z).le hAZ) hconn_ρf
            exact ⟨B, Finpartition.mem_bind.mpr ⟨Z, hZ, hB⟩, hAB⟩
          · -- Case (b): `f` unused by `π` (and `ρ`)
            have husedf_ρ : ¬ ρ.used f := mt hused_iff.mpr husedf
            simp only [nextRowStart, husedf, husedf_ρ, ↓reduceIte]
            intro A hA
            rw [Finpartition.mem_bind] at hA
            obtain ⟨Z, hZ, hAZ⟩ := hA
            have hA_in_s0 : A ∈ (ptn H π s 0).parts := by
              rw [hseq, ptn_succ_zero, hdf]
              simp only [nextRowStart, husedf, ↓reduceIte]
              exact Finpartition.mem_bind.mpr ⟨Z, hZ, hAZ⟩
            have hanti_πf : AnticonnectedOn (H.deleteEdge f) (π.restrictDeleteEdge f) A :=
              anticonnectedOn_of_mem_anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) hAZ
            have hanti_ρf : AnticonnectedOn (H.deleteEdge f) (ρ.restrictDeleteEdge f) A := by
              by_cases hA_eq : A = AX
              · subst hA_eq
                -- `X ⊆ A`. Show `|f ∩ A| ≤ 1` so `|f ∩ X| ≤ 1`, then Lemma 4 + Lemma 5(i) in `H - f`!
                have hfA_le1 : (H.verts f ∩ A).card ≤ 1 := by
                  by_cases hZabr : IsAntibridgeOn H π Z f
                  · exact card_inter_le_one_of_mem_anticomponents_antibridge
                      (ptnInf_isSolid H π (s - 1) Z hZ).2 hZabr hAZ
                  · -- If `f` is not a `Z`-antibridge, either `|f ∩ Z| ≤ 1` (done!) or `π` is
                    -- anticonnected on `Z` in `H - f` — wait: if `|f ∩ Z| = 2`, could `f` NOT be
                    -- a `Z`-antibridge? No, since `f` is a `S`-antibridge, `f` has 2 vertices in some
                    -- `SX ∈ S`, so for any `Z ≠ SX`, `|f ∩ Z| ≤ 1`!
                    obtain ⟨_, _, _, habr⟩ := decisive_edge_spec H π hdf
                    obtain ⟨SX, hSX, hSXabr⟩ := habr husedf
                    by_cases hZSX : Z = SX
                    · exact absurd (hZSX ▸ hSXabr) hZabr
                    · have hdisj : Disjoint (H.verts f ∩ Z) (H.verts f ∩ SX) :=
                        (S.disjoint hZ hSX hZSX).mono Finset.inter_subset_right
                          Finset.inter_subset_right
                      have hle1Z : (H.verts f ∩ Z).card ≤ 1 := by
                        by_contra hgt1
                        push Not at hgt1
                        have h4 : 4 ≤ (H.verts f).card := by
                          calc 4 ≤ (H.verts f ∩ Z).card + (H.verts f ∩ SX).card := by
                                rw [hSXabr.1]; omega
                            _ = ((H.verts f ∩ Z) ∪ (H.verts f ∩ SX)).card :=
                                  (Finset.card_union_of_disjoint hdisj).symm
                            _ ≤ (H.verts f).card :=
                                  Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
                                    Finset.inter_subset_left)
                        have h3 := H.card_verts_le_three f
                        omega
                      exact (Finset.card_le_card (Finset.inter_subset_inter_left
                        ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) Z).le hAZ))).trans
                        hle1Z
                have hfX_le1 : (H.verts f ∩ X).card ≤ 1 :=
                  (Finset.card_le_card (Finset.inter_subset_inter_left hXsubAX)).trans hfA_le1
                have hρX_del : AnticonnectedOn (H.deleteEdge f) (ρ.restrictDeleteEdge f) X :=
                  anticonnectedOn_deleteEdge hfX_le1 hantiX
                have hrestrict_add : ρ.restrictDeleteEdge f =
                    (π.restrictDeleteEdge f).addEdge ⟨e, hfe.symm⟩ u v hu hv huv := by
                  ext ⟨g, hgf⟩ x
                  dsimp only [Quasigraph.restrictDeleteEdge, Quasigraph.addEdge, ρ]
                  by_cases hge : g = e
                  · subst hge; simp
                  · have hne' : (⟨g, hgf⟩ : {g : E // g ≠ f}) ≠ ⟨e, hfe.symm⟩ :=
                      fun h => hge (congrArg Subtype.val h)
                    simp [hge, hne']
                rw [hrestrict_add] at hρX_del ⊢
                exact anticonnectedOn_addEdge hXsubAX ⟨e, hfe.symm⟩ u v hu hv huv huX hvX
                  hanti_πf hρX_del
              · -- `A ≠ AX`: by `hcard_other`, `|e ∩ A| ≤ 1`, so Lemma 3 applies in `H - f`!
                have heA_le1 : (H.verts e ∩ A).card ≤ 1 := hcard_other hAX hA_in_s0 hA_eq hXsubAX
                refine anticonnectedOn_of_eq_on_pairs ?_ hanti_πf
                intro ⟨g, hgf⟩ h2
                have hge : g ≠ e := by
                  intro h; subst h; simp only [Hypergraph3.deleteEdge] at h2; omega
                simp [ρ, Quasigraph.restrictDeleteEdge, hge]
            have hAne : A.Nonempty := (anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) Z).nonempty_of_mem_parts hAZ
            obtain ⟨B, hB, hAB⟩ := subset_part_anticomponentsOn_of_anticonnectedOn
              (H.deleteEdge f) (ρ.restrictDeleteEdge f)
              ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) Z).le hAZ) hAne hanti_ρf
            exact ⟨B, Finpartition.mem_bind.mpr ⟨Z, hZ, hB⟩, hAB⟩
        · -- Case `0 < r ≤ rowWidth V`: `ptn s r` comes from `ptn s (r - 1)`.
          have hr_pos : 1 ≤ r := by omega
          have hr_eq : r = (r - 1) + 1 := by omega
          have hprev_idx : ptnIdx V s (r - 1) = m := by
            unfold ptnIdx at hm1_ptn ⊢; omega
          have hP_eq : ptn H π s (r - 1) = ptn H ρ s (r - 1) :=
            (entryEq_ptnIdx H π ρ s (r - 1) (by omega)).mp (heq_m _ (hprev_idx ▸ le_rfl))
          rw [ptn_row_eq_rowStep H π, ptn_row_eq_rowStep H ρ, hr_eq]
          simp only [rowStep]
          have hbase_eq : rowStep H π (ptn H π s 0) (r - 1) = rowStep H ρ (ptn H ρ s 0) (r - 1) := by
            rw [← ptn_row_eq_rowStep H π, ← ptn_row_eq_rowStep H ρ, hP_eq]
          rw [← hbase_eq]
          by_cases hodd : Odd (r - 1 + 1)
          · simp only [hodd, ↓reduceIte]
            intro A hA
            rw [Finpartition.mem_bind] at hA
            obtain ⟨Z, hZ, hAZ⟩ := hA
            have hconn_ρ := connectedOn_addEdge π e u v hu hv huv hunused
              (connectedOn_of_mem_componentsOn π hAZ)
            obtain ⟨B, hB, hAB⟩ := subset_part_componentsOn_of_connectedOn ρ
              ((componentsOn π Z).le hAZ) hconn_ρ
            exact ⟨B, Finpartition.mem_bind.mpr ⟨Z, hZ, hB⟩, hAB⟩
          · simp only [hodd, ↓reduceIte]
            have hle_sr : predPtn H π i j ≤ ptn H π s r :=
              hpred_le_before s r hr_le (hm1_ptn ▸ hm_lt)
            obtain ⟨AX, hAX, hXsubAX⟩ := hle_sr hX
            intro A hA
            rw [Finpartition.mem_bind] at hA
            obtain ⟨Z, hZ, hAZ⟩ := hA
            have hA_in_sr : A ∈ (ptn H π s r).parts := by
              rw [ptn_row_eq_rowStep, hr_eq]
              simp only [rowStep, hodd, ↓reduceIte]
              exact Finpartition.mem_bind.mpr ⟨Z, hZ, hAZ⟩
            have hanti_π := anticonnectedOn_of_mem_anticomponentsOn H π hAZ
            have hanti_ρ : AnticonnectedOn H ρ A := by
              by_cases hA_eq : A = AX
              · subst hA_eq
                exact anticonnectedOn_addEdge hXsubAX e u v hu hv huv huX hvX hanti_π hantiX
              · have heA_le1 := hcard_other hAX hA_in_sr hA_eq hXsubAX
                refine anticonnectedOn_of_eq_on_pairs ?_ hanti_π
                intro g h2
                have hge : g ≠ e := by intro h; subst h; omega
                simp [ρ, hge]
            have hAne := (anticomponentsOn H π Z).nonempty_of_mem_parts hAZ
            obtain ⟨B, hB, hAB⟩ := subset_part_anticomponentsOn_of_anticonnectedOn H ρ
              ((anticomponentsOn H π Z).le hAZ) hAne hanti_ρ
            exact ⟨B, Finpartition.mem_bind.mpr ⟨Z, hZ, hB⟩, hAB⟩
      · -- Coordinate `m + 1 = decIdx V s` (so `r = rowWidth V + 1` and `s < i`)
        have hr_eq : r = rowWidth V + 1 := by unfold rowStride at hr_lt; omega
        have hm1_dec : m + 1 = decIdx V s := by unfold decIdx; rw [← hr_eq]; exact hm1_eq
        rw [hm1_dec, entryLe_decIdx H π ρ s]
        have hinf_idx : ptnIdx V s (rowWidth V) = m := by
          simp only [ptnIdx, decIdx] at hm1_dec ⊢; omega
        have hS_eq : ptnInf H π s = ptnInf H ρ s :=
          (entryEq_ptnIdx H π ρ s (rowWidth V) le_rfl).mp (heq_m _ (hinf_idx ▸ le_rfl))
        have hs_lt_i : s < i := by
          have : decIdx V s < ptnIdx V i j := hm1_dec ▸ hm_lt
          unfold decIdx ptnIdx rowStride at this
          by_contra hge
          have hmul : i * (rowWidth V + 2) ≤ s * (rowWidth V + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨f, hdf⟩ := hprev_edge s hs_lt_i
        have hle_S : predPtn H π i j ≤ ptnInf H π s :=
          hpred_le_before s (rowWidth V) le_rfl (by omega)
        obtain ⟨SX, hSX, hXsubSX⟩ := hle_S hX
        -- By Lemma 10 (`contract_addEdge_eq`), `ρ.contract S = π.contract S`!
        have hcon_eq : ρ.contract (ptnInf H π s) = π.contract (ptnInf H π s) :=
          contract_addEdge_eq π (ptnInf H π s) hunused u v hu hv huv ⟨SX, hSX, hXsubSX huX, hXsubSX hvX⟩
        -- And `exposureCodeTable` coincides on `0..s` by `heq_m`!
        have hexp_eq : ∀ A B,
            exposureCodeTable H π (buildPlanePrefix H π s).p0 A B =
            exposureCodeTable H ρ (buildPlanePrefix H ρ s).p0 A B :=
          exposureCodeTable_eq_of_prefixEq (hinf_idx ▸ heq_m)
        -- Hence `leadingEdgesTable` coincides for `π` and `ρ` at row `s`, and `IsHyperAcyclic` coincides!
        have hAcyc_iff : (ρ.contract (ptnInf H ρ s)).complement.IsHyperAcyclic ↔
            (π.contract (ptnInf H π s)).complement.IsHyperAcyclic := by
          rw [← hS_eq, hcon_eq]
        have hL_eq : leadingEdgesTable H ρ (buildPlanePrefix H ρ s).p0 (ptnInf H ρ s) =
            leadingEdgesTable H π (buildPlanePrefix H π s).p0 (ptnInf H π s) := by
          rw [← hS_eq]
          exact leadingEdgesTable_congr hcon_eq hexp_eq
        -- Compare `decisive H π s = .edge f` with `decisive H ρ s`:
        rw [hdf]
        have hd_π : computeDecisive H π (buildPlanePrefix H π s).p0 = DecisiveEdge.edge f :=
          (decisive_eq_computeDecisive H π s).symm.trans hdf
        rw [decisive_eq_computeDecisive H ρ s]
        simp only [computeDecisive] at hd_π ⊢
        set Pπ := rowInf H π ((buildPlanePrefix H π s).p0 ⟨s, Nat.lt_succ_self s⟩)
        set Pρ := rowInf H ρ ((buildPlanePrefix H ρ s).p0 ⟨s, Nat.lt_succ_self s⟩)
        have hPπ : Pπ = ptnInf H π s := rfl
        have hPρ : Pρ = ptnInf H ρ s := rfl
        split_ifs at hd_π with h1 h2 h3
        injection hd_π with hf_eq
        subst hf_eq
        have h1ρ : ¬ (ρ.contract Pρ).complement.IsHyperAcyclic := by
          rw [hPρ, hAcyc_iff, ← hPπ]; exact h1
        have h3ρ : (leadingEdgesTable H ρ (buildPlanePrefix H ρ s).p0 Pρ).Nonempty := by
          rw [hPρ, hL_eq, ← hPπ]; exact h3
        by_cases h2ρ : ∃ g ∈ leadingEdgesTable H ρ (buildPlanePrefix H ρ s).p0 Pρ,
            IsWeaklyRedundant H ρ Pρ g
        · simp only [h1ρ, h2ρ, ↓reduceIte]
          exact DecisiveEdge.le_stop _
        · simp only [h1ρ, h2ρ, ↓reduceIte, dite_eq_left_of_eq_true (eq_true h3ρ)]
          have hL_eq' : leadingEdgesTable H ρ (buildPlanePrefix H ρ s).p0 Pρ =
              leadingEdgesTable H π (buildPlanePrefix H π s).p0 Pπ := by
            rw [hPρ, hPπ]; exact hL_eq
          have hmax_eq : (leadingEdgesTable H ρ (buildPlanePrefix H ρ s).p0 Pρ).max' h3ρ =
              (leadingEdgesTable H π (buildPlanePrefix H π s).p0 Pπ).max' h3 := by
            congr 1
          rw [hmax_eq]
  -- Now finish with strict inequality at `ptnIdx V i j`!
  have hpos_idx : 1 ≤ ptnIdx V i j := by
    unfold ptnIdx rowStride
    rcases h0 with hi0 | hj0
    · have : 1 * (rowWidth V + 2) ≤ i * (rowWidth V + 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    · omega
  have hprev_le : PrefixLe H π ρ (ptnIdx V i j - 1) := hprefix_le _ (by omega)
  refine sigLt_of_prefixLt htarget_le ?_
  have hidx_succ : ptnIdx V i j = (ptnIdx V i j - 1) + 1 := by omega
  rw [hidx_succ]
  refine prefixLt_succ_of_lt hprev_le ?_
  intro heq_prev
  rw [← hidx_succ, entryLt_ptnIdx H π ρ i j hj]
  by_cases hj0 : j = 0
  · -- Case `j = 0` (`i ≥ 1`): `f = d_{i-1}` must be used (otherwise `f = e` violates Obs 12,
    -- or `f ≠ e` unused lets `e` link two anticomponents of `X` in `H - f`, contradicting Lemma 2!).
    subst hj0
    have hi_pos : 1 ≤ i := by rcases h0 with h | h; omega; exact absurd rfl h
    have hieq : i = (i - 1) + 1 := by omega
    have hdec_idx : decIdx V (i - 1) = ptnIdx V i 0 - 1 := by
      unfold decIdx ptnIdx rowStride
      have : i * (rowWidth V + 2) = (i - 1) * (rowWidth V + 2) + (rowWidth V + 2) := by
        rw [← Nat.succ_mul, show (i - 1).succ = i by omega]
      omega
    have hinf_idx : ptnIdx V (i - 1) (rowWidth V) ≤ ptnIdx V i 0 - 1 := by
      simp only [ptnIdx, decIdx] at hdec_idx ⊢; omega
    have hS_eq : ptnInf H π (i - 1) = ptnInf H ρ (i - 1) :=
      (entryEq_ptnIdx H π ρ (i - 1) (rowWidth V) le_rfl).mp (heq_prev _ hinf_idx)
    have hd_eq : decisive H π (i - 1) = decisive H ρ (i - 1) :=
      (entryEq_decIdx H π ρ (i - 1)).mp (heq_prev _ (hdec_idx ▸ le_rfl))
    obtain ⟨f, hdf⟩ := hprev_edge (i - 1) (by omega)
    have hdf_ρ : decisive H ρ (i - 1) = DecisiveEdge.edge f := hd_eq.symm.trans hdf
    have hX_in_S : X ∈ (ptnInf H π (i - 1)).parts := by simpa [predPtn] using hX
    have hfe : f ≠ e := by
      intro hEq; subst hEq
      obtain ⟨_, _, _, habr⟩ := decisive_edge_spec H π hdf
      obtain ⟨SX, hSX, hSXabr⟩ := habr hunused
      have h2_X : 2 ≤ (H.verts f ∩ X).card := by
        have hsub : {u, v} ⊆ H.verts f ∩ X := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hu, huX⟩
          · exact Finset.mem_inter.mpr ⟨hv, hvX⟩
        calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
          _ ≤ (H.verts f ∩ X).card := Finset.card_le_card hsub
      have hXeqSX : X = SX := by
        by_contra hne_S
        have hdisj : Disjoint (H.verts f ∩ X) (H.verts f ∩ SX) :=
          ((ptnInf H π (i - 1)).disjoint hX_in_S hSX hne_S).mono
            Finset.inter_subset_right Finset.inter_subset_right
        have h4 : 4 ≤ (H.verts f).card := by
          calc 4 ≤ (H.verts f ∩ X).card + (H.verts f ∩ SX).card := by rw [hSXabr.1]; omega
            _ = ((H.verts f ∩ X) ∪ (H.verts f ∩ SX)).card :=
                  (Finset.card_union_of_disjoint hdisj).symm
            _ ≤ (H.verts f).card :=
                  Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
                    Finset.inter_subset_left)
        have h3 := H.card_verts_le_three f
        omega
      subst hXeqSX
      have heX : H.verts f ∩ X = {u, v} :=
        (Finset.eq_of_subset_of_card_le
          (fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hu, huX⟩
            · exact Finset.mem_inter.mpr ⟨hv, hvX⟩)
          (by rw [Finset.card_pair huv, hSXabr.1])).symm
      exact not_isAntibridgeOn_of_addEdge hu hv huv heX hantiX hSXabr
    by_cases husedf : π.used f
    · -- `f` is used by `π` and `ρ`, and `f ≠ e`: `ptn π i 0 < ptn ρ i 0` because `u, v` get merged!
      have husedf_ρ : ρ.used f := by simpa [ρ, Quasigraph.used, hfe] using husedf
      have hdel_comm : ρ.deleteEdge f = (π.deleteEdge f).addEdge e u v hu hv huv := by
        ext g x
        by_cases hgf : g = f
        · subst hgf; simp [ρ, hfe]
        · by_cases hge : g = e
          · subst hge; simp [ρ, hgf]
          · simp [ρ, hgf, hge]
      have hle_i0 : ptn H π i 0 ≤ ptn H ρ i 0 := by
        rw [hieq, ptn_succ_zero, ptn_succ_zero, hdf, hdf_ρ, ← hS_eq]
        simp only [nextRowStart, husedf, husedf_ρ, ↓reduceIte]
        intro A hA
        rw [Finpartition.mem_bind] at hA
        obtain ⟨Z, hZ, hAZ⟩ := hA
        have hconn_ρf : ConnectedOn (ρ.deleteEdge f) A := by
          rw [hdel_comm]
          exact connectedOn_addEdge (π.deleteEdge f) e u v hu hv huv
            (by simp [Quasigraph.used, hfe.symm, (π.not_used_iff_eq_empty e).mp hunused])
            (connectedOn_of_mem_componentsOn (π.deleteEdge f) hAZ)
        obtain ⟨B, hB, hAB⟩ := subset_part_componentsOn_of_connectedOn (ρ.deleteEdge f)
          ((componentsOn (π.deleteEdge f) Z).le hAZ) hconn_ρf
        exact ⟨B, Finpartition.mem_bind.mpr ⟨Z, hZ, hB⟩, hAB⟩
      refine lt_of_le_of_ne hle_i0 ?_
      intro heq_i0
      apply hsep
      rw [heq_i0]
      -- In `ptn H ρ i 0`, `u` and `v` are joined by `e` inside `X` in `ρ - f`!
      have huv_conn : ConnectedOn (ρ.deleteEdge f) {u, v} := by
        have hu_in : u ∈ ({u, v} : Finset V) := Finset.mem_insert_self u {v}
        have hv_in : v ∈ ({u, v} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        have hadj : (ρ.deleteEdge f).simpleGraph.Adj u v :=
          ⟨huv, e, by simp [ρ, hfe.symm], by simp [ρ, hfe.symm]⟩
        refine ⟨⟨u, hu_in⟩, fun a ha b hb => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨hu_in, hv_in, hadj⟩
        · exact Relation.ReflTransGen.single ⟨hv_in, hu_in, hadj.symm⟩
        · exact Relation.ReflTransGen.refl
      have huvX : {u, v} ⊆ X := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      obtain ⟨B, hB, huvB⟩ := subset_part_componentsOn_of_connectedOn (ρ.deleteEdge f) huvX huv_conn
      have hBmem : B ∈ (ptn H ρ i 0).parts := by
        rw [hieq, ptn_succ_zero, hdf_ρ, ← hS_eq]
        simp only [nextRowStart, husedf_ρ, ↓reduceIte]
        exact Finpartition.mem_bind.mpr ⟨X, hX_in_S, hB⟩
      rw [(ptn H ρ i 0).part_eq_of_mem hBmem (huvB (Finset.mem_insert_self u {v})),
          (ptn H ρ i 0).part_eq_of_mem hBmem (huvB (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))]
    · -- `f` unused and `f ≠ e`: impossible because `e` links the distinct anticomponents of `u` and `v` in `H - f`!
      exfalso
      set Pu := (ptn H π i 0).part u
      set Pv := (ptn H π i 0).part v
      have hpu_mem : Pu ∈ (ptn H π i 0).parts := (ptn H π i 0).part_mem.mpr (Finset.mem_univ u)
      have hpv_mem : Pv ∈ (ptn H π i 0).parts := (ptn H π i 0).part_mem.mpr (Finset.mem_univ v)
      have hu_part : u ∈ Pu := (ptn H π i 0).mem_part_self.mpr (Finset.mem_univ u)
      have hv_part : v ∈ Pv := (ptn H π i 0).mem_part_self.mpr (Finset.mem_univ v)
      rw [hieq, ptn_succ_zero, hdf] at hpu_mem hpv_mem
      simp only [nextRowStart, husedf, ↓reduceIte] at hpu_mem hpv_mem
      rw [Finpartition.mem_bind] at hpu_mem hpv_mem
      obtain ⟨Zu, hZu, hAu⟩ := hpu_mem
      obtain ⟨Zv, hZv, hAv⟩ := hpv_mem
      have hZuX : Zu = X := (ptnInf H π (i - 1)).eq_of_mem_parts hZu hX_in_S
        ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) Zu).le hAu hu_part) huX
      have hZvX : Zv = X := (ptnInf H π (i - 1)).eq_of_mem_parts hZv hX_in_S
        ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) Zv).le hAv hv_part) hvX
      subst Zu; subst Zv
      exact not_link_of_ne_anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f)
        hAu hAv hsep ⟨e, hfe.symm⟩
        ⟨u, Finset.mem_inter.mpr ⟨hu, hu_part⟩⟩
        ⟨v, Finset.mem_inter.mpr ⟨hv, hv_part⟩⟩
        (Or.inl (by simp [Quasigraph.restrictDeleteEdge, (π.not_used_iff_eq_empty e).mp hunused]))
  · -- Case `j > 0`:
    have hj_pos : 1 ≤ j := by omega
    have hjeq : j = (j - 1) + 1 := by omega
    have hprev_idx : ptnIdx V i (j - 1) = ptnIdx V i j - 1 := by
      unfold ptnIdx; omega
    have hP_eq : ptn H π i (j - 1) = ptn H ρ i (j - 1) :=
      (entryEq_ptnIdx H π ρ i (j - 1) (by omega)).mp (heq_prev _ (hprev_idx ▸ le_rfl))
    have hX_in_P : X ∈ (ptn H π i (j - 1)).parts := by simpa [predPtn, hj0] using hX
    by_cases hodd : Odd j
    · -- `j` odd: `ptn π i j < ptn ρ i j` because `u, v` get merged into one component of `ρ` on `X`!
      have hle_ij : ptn H π i j ≤ ptn H ρ i j := by
        rw [ptn_row_eq_rowStep H π, ptn_row_eq_rowStep H ρ, hjeq]
        simp only [rowStep, hjeq ▸ hodd, ↓reduceIte]
        have hbase_eq : rowStep H π (ptn H π i 0) (j - 1) = rowStep H ρ (ptn H ρ i 0) (j - 1) := by
          rw [← ptn_row_eq_rowStep H π, ← ptn_row_eq_rowStep H ρ, hP_eq]
        rw [← hbase_eq]
        intro A hA
        rw [Finpartition.mem_bind] at hA
        obtain ⟨Z, hZ, hAZ⟩ := hA
        have hconn_ρ := connectedOn_addEdge π e u v hu hv huv hunused
          (connectedOn_of_mem_componentsOn π hAZ)
        obtain ⟨B, hB, hAB⟩ := subset_part_componentsOn_of_connectedOn ρ
          ((componentsOn π Z).le hAZ) hconn_ρ
        exact ⟨B, Finpartition.mem_bind.mpr ⟨Z, hZ, hB⟩, hAB⟩
      refine lt_of_le_of_ne hle_ij ?_
      intro heq_ij
      apply hsep
      rw [heq_ij]
      have huv_conn : ConnectedOn ρ {u, v} := by
        have hu_in : u ∈ ({u, v} : Finset V) := Finset.mem_insert_self u {v}
        have hv_in : v ∈ ({u, v} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        have hadj : ρ.simpleGraph.Adj u v := ⟨huv, e, by simp [ρ], by simp [ρ]⟩
        refine ⟨⟨u, hu_in⟩, fun a ha b hb => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨hu_in, hv_in, hadj⟩
        · exact Relation.ReflTransGen.single ⟨hv_in, hu_in, hadj.symm⟩
        · exact Relation.ReflTransGen.refl
      have huvX : {u, v} ⊆ X := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      obtain ⟨B, hB, huvB⟩ := subset_part_componentsOn_of_connectedOn ρ huvX huv_conn
      have hBmem : B ∈ (ptn H ρ i j).parts := by
        rw [ptn_row_eq_rowStep, hjeq]
        simp only [rowStep, hjeq ▸ hodd, ↓reduceIte]
        rw [← ptn_row_eq_rowStep, ← hP_eq]
        exact Finpartition.mem_bind.mpr ⟨X, hX_in_P, hB⟩
      rw [(ptn H ρ i j).part_eq_of_mem hBmem (huvB (Finset.mem_insert_self u {v})),
          (ptn H ρ i j).part_eq_of_mem hBmem (huvB (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))]
    · -- `j > 0` even: impossible because `e` is unused and links distinct anticomponents of `X`!
      exfalso
      set Pu := (ptn H π i j).part u
      set Pv := (ptn H π i j).part v
      have hpu_mem : Pu ∈ (ptn H π i j).parts := (ptn H π i j).part_mem.mpr (Finset.mem_univ u)
      have hpv_mem : Pv ∈ (ptn H π i j).parts := (ptn H π i j).part_mem.mpr (Finset.mem_univ v)
      have hu_part : u ∈ Pu := (ptn H π i j).mem_part_self.mpr (Finset.mem_univ u)
      have hv_part : v ∈ Pv := (ptn H π i j).mem_part_self.mpr (Finset.mem_univ v)
      rw [ptn_row_eq_rowStep, hjeq] at hpu_mem hpv_mem
      simp only [rowStep, hjeq ▸ hodd, ↓reduceIte] at hpu_mem hpv_mem
      rw [← ptn_row_eq_rowStep] at hpu_mem hpv_mem
      rw [Finpartition.mem_bind] at hpu_mem hpv_mem
      obtain ⟨Zu, hZu, hAu⟩ := hpu_mem
      obtain ⟨Zv, hZv, hAv⟩ := hpv_mem
      have hZuX : Zu = X := (ptn H π i (j - 1)).eq_of_mem_parts hZu hX_in_P
        ((anticomponentsOn H π Zu).le hAu hu_part) huX
      have hZvX : Zv = X := (ptn H π i (j - 1)).eq_of_mem_parts hZv hX_in_P
        ((anticomponentsOn H π Zv).le hAv hv_part) hvX
      subst Zu; subst Zv
      exact not_link_of_ne_anticomponentsOn H π hAu hAv hsep e
        ⟨u, Finset.mem_inter.mpr ⟨hu, hu_part⟩⟩
        ⟨v, Finset.mem_inter.mpr ⟨hv, hv_part⟩⟩
        (Or.inl (by simp [(π.not_used_iff_eq_empty e).mp hunused]))

end Lemma13

/-! ### Lemma 14 (`l:stable-cycle`) -/

section Lemma14

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

omit [Fintype V] [DecidableEq V] [LinearOrder E] in
/-- Helper: deleting a used edge decreases `usedCount` strictly. -/
theorem usedCount_deleteEdge_lt {H : Hypergraph3 V E} (π : Quasigraph H) {e : E}
    (he : π.used e) : (π.deleteEdge e).usedCount < π.usedCount := by
  classical
  unfold Quasigraph.usedCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun f hf => ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    by_cases hfe : f = e
    · subst hfe; simp at hf
    · simpa [hfe] using hf
  · intro heq
    have hmem : e ∈ Finset.univ.filter fun f : E => ((π.deleteEdge e).rep f).Nonempty := by
      rw [heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    simp at hmem

/-- Core step lemma for Lemma 14: if `e` is used by `π`, `π.rep e ⊆ X`, `π - e` is connected
on `X`, and `X` is contained in a single class of `ptn H π s r`, then coordinate `m + 1`
satisfies `EntryLe H π (π - e) (m + 1)` whenever `PrefixEq H π (π - e) m` holds. -/
private theorem deleteEdge_entryLe_step {H : Hypergraph3 V E} {π : Quasigraph H}
    {e : E} (he_used : π.used e) {X : Finset V} (heX : π.rep e ⊆ X)
    (hconnX : ConnectedOn (π.deleteEdge e) X)
    {m : ℕ} (heq_m : PrefixEq H π (π.deleteEdge e) m)
    (hX_in_prev : ∀ s r, r ≤ rowWidth V → ptnIdx V s r ≤ m →
      ∃ A ∈ (ptn H π s r).parts, X ⊆ A)
    (hdec_step : ∀ s, decIdx V s = m + 1 →
      decisive H π s ≤ decisive H (π.deleteEdge e) s)
    (hX_in_s0 : ∀ s, ptnIdx V s 0 = m + 1 → s ≥ 1 →
      ∃ A ∈ (ptn H π s 0).parts, X ⊆ A)
    (hs0_edge : ∀ s, ptnIdx V s 0 = m + 1 → s ≥ 1 →
      ∃ f : E, decisive H π (s - 1) = DecisiveEdge.edge f) :
    EntryLe H π (π.deleteEdge e) (m + 1) := by
  set σ := π.deleteEdge e
  obtain ⟨s, r, hm1_eq, hr_lt⟩ : ∃ s r, m + 1 = s * rowStride V + r ∧ r < rowStride V :=
    ⟨(m + 1) / rowStride V, (m + 1) % rowStride V,
      by simpa [Nat.mul_comm] using (Nat.div_add_mod (m + 1) (rowStride V)).symm,
      Nat.mod_lt _ (by unfold rowStride; omega)⟩
  by_cases hr_le : r ≤ rowWidth V
  · have hm1_ptn : m + 1 = ptnIdx V s r := hm1_eq
    rw [hm1_ptn, entryLe_ptnIdx H π σ s r hr_le]
    by_cases hr0 : r = 0
    · subst hr0
      have hs_pos : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with rfl | h
        · simp [ptnIdx] at hm1_ptn
        · exact h
      have hseq : s = (s - 1) + 1 := by omega
      have hdec_idx : decIdx V (s - 1) = m := by
        unfold decIdx rowStride
        unfold ptnIdx rowStride at hm1_ptn
        have : s * (rowWidth V + 2) = (s - 1) * (rowWidth V + 2) + (rowWidth V + 2) := by
          rw [← Nat.succ_mul, show (s - 1).succ = s by omega]
        omega
      have hinf_idx : ptnIdx V (s - 1) (rowWidth V) ≤ m := by
        simp only [ptnIdx, decIdx] at hdec_idx ⊢; omega
      have hS_eq : ptnInf H π (s - 1) = ptnInf H σ (s - 1) :=
        (entryEq_ptnIdx H π σ (s - 1) (rowWidth V) le_rfl).mp (heq_m _ hinf_idx)
      have hd_eq : decisive H π (s - 1) = decisive H σ (s - 1) :=
        (entryEq_decIdx H π σ (s - 1)).mp (heq_m _ (hdec_idx ▸ le_rfl))
      obtain ⟨f, hdf⟩ := hs0_edge s hm1_ptn.symm hs_pos
      have hdf_σ : decisive H σ (s - 1) = DecisiveEdge.edge f := hd_eq.symm.trans hdf
      obtain ⟨AX, hAX, hXsubAX⟩ := hX_in_s0 s hm1_ptn.symm hs_pos
      rw [hseq, ptn_succ_zero, ptn_succ_zero, hdf, hdf_σ, ← hS_eq]
      -- `f ≠ e`: if `f = e`, `e` is a `ptnInf (s - 1)`-bridge, contradicting `π.rep e ⊆ X ⊆ AX`!
      have hfe : f ≠ e := by
        intro hEq; subst hEq
        obtain ⟨_, _, hbr, _⟩ := decisive_edge_spec H π hdf
        obtain ⟨SF, hSF, hSFbr⟩ := hbr he_used
        have hAX_in : AX ∈ ((ptnInf H π (s - 1)).bind fun Z _ =>
            componentsOn (π.deleteEdge f) Z).parts := by
          rw [hseq, ptn_succ_zero, hdf] at hAX
          simpa [nextRowStart, he_used] using hAX
        rw [Finpartition.mem_bind] at hAX_in
        obtain ⟨SZ, hSZ, hAX_comp⟩ := hAX_in
        have hsub_SZ : π.rep f ⊆ SZ :=
          (heX.trans hXsubAX).trans ((componentsOn (π.deleteEdge f) SZ).le hAX_comp)
        have hSZeqSF : SZ = SF := by
          obtain ⟨w, hw⟩ := he_used
          exact (ptnInf H π (s - 1)).eq_of_mem_parts hSZ hSF (hsub_SZ hw) (hSFbr.2.2.1 hw)
        subst hSZeqSF
        exact not_rep_subset_of_mem_components_bridge
          (ptnInf_isSolid H π (s - 1) SZ hSZ).1 hSFbr hAX_comp (heX.trans hXsubAX)
      have hused_iff : π.used f ↔ σ.used f := by simp [σ, Quasigraph.used, hfe]
      by_cases husedf : π.used f
      · have husedf_σ : σ.used f := hused_iff.mp husedf
        simp only [nextRowStart, husedf, husedf_σ, ↓reduceIte]
        have hdel_comm : σ.deleteEdge f = (π.deleteEdge f).deleteEdge e := by
          ext g x
          by_cases hgf : g = f
          · subst hgf; simp [σ, hfe]
          · by_cases hge : g = e
            · subst hge; simp [σ, hgf]
            · simp [σ, hgf, hge]
        intro A hA
        rw [Finpartition.mem_bind] at hA
        obtain ⟨Z, hZ, hAZ⟩ := hA
        have hconn_πf := connectedOn_of_mem_componentsOn (π.deleteEdge f) hAZ
        have hconn_σf : ConnectedOn (σ.deleteEdge f) A := by
          rw [hdel_comm]
          by_cases heA : (π.deleteEdge f).rep e ⊆ A
          · have heA' : π.rep e ⊆ A := by simpa [hfe.symm] using heA
            have hA_in_s0 : A ∈ (ptn H π s 0).parts := by
              rw [hseq, ptn_succ_zero, hdf]
              simp only [nextRowStart, husedf, ↓reduceIte]
              exact Finpartition.mem_bind.mpr ⟨Z, hZ, hAZ⟩
            have hAeqAX : A = AX := by
              obtain ⟨w, hw⟩ := he_used
              exact (ptn H π s 0).eq_of_mem_parts hA_in_s0 hAX (heA' hw) (hXsubAX (heX hw))
            subst hAeqAX
            -- Show `π.rep f` is NOT a subset of `A`, so `(π - f) - e` agrees with `π - e` on `X ⊆ A`!
            have hf_not_sub_A : ¬ π.rep f ⊆ A := by
              obtain ⟨_, _, hbr, _⟩ := decisive_edge_spec H π hdf
              obtain ⟨SF, hSF, hSFbr⟩ := hbr husedf
              intro hsub
              obtain ⟨w, hw⟩ := husedf
              have hZSF : Z = SF := (ptnInf H π (s - 1)).eq_of_mem_parts hZ hSF
                ((componentsOn (π.deleteEdge f) Z).le hAZ (hsub hw)) (hSFbr.2.2.1 hw)
              subst hZSF
              exact not_rep_subset_of_mem_components_bridge
                (ptnInf_isSolid H π (s - 1) Z hZ).1 hSFbr hAZ hsub
            have hconnX_f : ConnectedOn ((π.deleteEdge f).deleteEdge e) X := by
              refine ⟨hconnX.1, fun a ha b hb => ?_⟩
              have hp := hconnX.2 a ha b hb
              clear hb
              induction hp with
              | refl => exact Relation.ReflTransGen.refl
              | @tail x y _ hs ih =>
                refine ih.tail ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
                obtain ⟨g, hgx, hgy⟩ := hs.2.2.2
                have hge : g ≠ e := by intro h; subst h; simp [σ] at hgx
                have hgx_π : x ∈ π.rep g := by simpa [σ, hge] using hgx
                have hgy_π : y ∈ π.rep g := by simpa [σ, hge] using hgy
                have hgf : g ≠ f := by
                  intro h; subst h
                  apply hf_not_sub_A
                  have h2 := (π.used_iff_card_eq_two g).mp husedf
                  have hsub2 : ({x, y} : Finset V) ⊆ π.rep g := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact hgx_π
                    · exact hgy_π
                  have heq2 := Finset.eq_of_subset_of_card_le hsub2
                    (by rw [Finset.card_pair hs.2.2.1, h2])
                  rw [← heq2]
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact hXsubAX hs.1
                  · exact hXsubAX hs.2.1
                exact ⟨g, by simp [hge, hgf, hgx_π], by simp [hge, hgf, hgy_π]⟩
            exact connectedOn_deleteEdge_rep (π.deleteEdge f) e hXsubAX
              (by simpa [hfe.symm] using heX) hconn_πf hconnX_f
          · refine ⟨hconn_πf.1, fun a ha b hb => ?_⟩
            have hp := hconn_πf.2 a ha b hb
            clear hb
            induction hp with
            | refl => exact Relation.ReflTransGen.refl
            | @tail x y _ hs ih =>
              refine ih.tail ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
              obtain ⟨g, hgx, hgy⟩ := hs.2.2.2
              have hge : g ≠ e := by
                intro h; subst h
                apply heA
                have h2 : ((π.deleteEdge f).rep g).card = 2 := by
                  simpa [hfe.symm] using (π.used_iff_card_eq_two g).mp he_used
                have hsub2 : ({x, y} : Finset V) ⊆ (π.deleteEdge f).rep g := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                have heq2 := Finset.eq_of_subset_of_card_le hsub2
                  (by rw [Finset.card_pair hs.2.2.1, h2])
                rw [← heq2]
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hs.1
                · exact hs.2.1
              exact ⟨g, by simp [hge, hgx], by simp [hge, hgy]⟩
        obtain ⟨B, hB, hAB⟩ := subset_part_componentsOn_of_connectedOn (σ.deleteEdge f)
          ((componentsOn (π.deleteEdge f) Z).le hAZ) hconn_σf
        exact ⟨B, Finpartition.mem_bind.mpr ⟨Z, hZ, hB⟩, hAB⟩
      · have husedf_σ : ¬ σ.used f := mt hused_iff.mpr husedf
        simp only [nextRowStart, husedf, husedf_σ, ↓reduceIte]
        have hrestrict_del : σ.restrictDeleteEdge f =
            (π.restrictDeleteEdge f).deleteEdge ⟨e, hfe.symm⟩ := by
          ext ⟨g, hgf⟩ x
          by_cases hge : g = e
          · subst hge; simp [σ, Quasigraph.restrictDeleteEdge]
          · have hne' : (⟨g, hgf⟩ : {g : E // g ≠ f}) ≠ ⟨e, hfe.symm⟩ :=
              fun h => hge (congrArg Subtype.val h)
            simp [σ, Quasigraph.restrictDeleteEdge, hge, hne']
        intro A hA
        rw [Finpartition.mem_bind] at hA
        obtain ⟨Z, hZ, hAZ⟩ := hA
        have hanti_σf : AnticonnectedOn (H.deleteEdge f) (σ.restrictDeleteEdge f) A := by
          rw [hrestrict_del]
          exact anticonnectedOn_deleteEdge_rep ⟨e, hfe.symm⟩
            (anticonnectedOn_of_mem_anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) hAZ)
        have hAne := (anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) Z).nonempty_of_mem_parts hAZ
        obtain ⟨B, hB, hAB⟩ := subset_part_anticomponentsOn_of_anticonnectedOn
          (H.deleteEdge f) (σ.restrictDeleteEdge f)
          ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) Z).le hAZ) hAne hanti_σf
        exact ⟨B, Finpartition.mem_bind.mpr ⟨Z, hZ, hB⟩, hAB⟩
    · -- `0 < r ≤ rowWidth V`:
      have hr_pos : 1 ≤ r := by omega
      have hreq : r = (r - 1) + 1 := by omega
      have hprev_idx : ptnIdx V s (r - 1) = m := by unfold ptnIdx at hm1_ptn ⊢; omega
      have hP_eq : ptn H π s (r - 1) = ptn H σ s (r - 1) :=
        (entryEq_ptnIdx H π σ s (r - 1) (by omega)).mp (heq_m _ (hprev_idx ▸ le_rfl))
      obtain ⟨AX, hAX, hXsubAX⟩ := hX_in_prev s (r - 1) (by omega) (hprev_idx ▸ le_rfl)
      rw [ptn_row_eq_rowStep H π, ptn_row_eq_rowStep H σ, hreq]
      simp only [rowStep]
      have hbase_eq : rowStep H π (ptn H π s 0) (r - 1) = rowStep H σ (ptn H σ s 0) (r - 1) := by
        rw [← ptn_row_eq_rowStep H π, ← ptn_row_eq_rowStep H σ, hP_eq]
      rw [← hbase_eq]
      by_cases hodd : Odd (r - 1 + 1)
      · simp only [hodd, ↓reduceIte]
        intro A hA
        rw [Finpartition.mem_bind] at hA
        obtain ⟨Z, hZ, hAZ⟩ := hA
        have hconn_π := connectedOn_of_mem_componentsOn π hAZ
        have hconn_σ : ConnectedOn σ A := by
          by_cases heA : π.rep e ⊆ A
          · obtain ⟨w, hw⟩ := he_used
            have hZAX : Z = AX := (ptn H π s (r - 1)).eq_of_mem_parts hZ hAX
              ((componentsOn π Z).le hAZ (heA hw)) (hXsubAX (heX hw))
            subst hZAX
            have hconn_X_π : ConnectedOn π X := by
              refine ⟨hconnX.1, fun a ha b hb => ?_⟩
              have hp := hconnX.2 a ha b hb
              clear hb
              induction hp with
              | refl => exact Relation.ReflTransGen.refl
              | tail _ hs ih =>
                refine ih.tail ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
                obtain ⟨g, hgx, hgy⟩ := hs.2.2.2
                by_cases hge : g = e
                · subst hge; simp [σ] at hgx
                · exact ⟨g, by simpa [σ, hge] using hgx, by simpa [σ, hge] using hgy⟩
            obtain ⟨A', hA', hXA'⟩ := subset_part_componentsOn_of_connectedOn π hXsubAX hconn_X_π
            have hAA' : A = A' := (componentsOn π Z).eq_of_mem_parts hAZ hA' (heA hw) (hXA' (heX hw))
            exact connectedOn_deleteEdge_rep π e (hAA' ▸ hXA') heX hconn_π hconnX
          · refine ⟨hconn_π.1, fun a ha b hb => ?_⟩
            have hp := hconn_π.2 a ha b hb
            clear hb
            induction hp with
            | refl => exact Relation.ReflTransGen.refl
            | @tail x y _ hs ih =>
              refine ih.tail ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
              obtain ⟨g, hgx, hgy⟩ := hs.2.2.2
              have hge : g ≠ e := by
                intro h; subst h
                apply heA
                have h2 := (π.used_iff_card_eq_two g).mp he_used
                have hsub : ({x, y} : Finset V) ⊆ π.rep g := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hs.2.2.1, h2])
                rw [← heq]
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hs.1
                · exact hs.2.1
              exact ⟨g, by simp [σ, hge, hgx], by simp [σ, hge, hgy]⟩
        obtain ⟨B, hB, hAB⟩ := subset_part_componentsOn_of_connectedOn σ
          ((componentsOn π Z).le hAZ) hconn_σ
        exact ⟨B, Finpartition.mem_bind.mpr ⟨Z, hZ, hB⟩, hAB⟩
      · simp only [hodd, ↓reduceIte]
        intro A hA
        rw [Finpartition.mem_bind] at hA
        obtain ⟨Z, hZ, hAZ⟩ := hA
        have hanti_σ := anticonnectedOn_deleteEdge_rep e
          (anticonnectedOn_of_mem_anticomponentsOn H π hAZ)
        have hAne := (anticomponentsOn H π Z).nonempty_of_mem_parts hAZ
        obtain ⟨B, hB, hAB⟩ := subset_part_anticomponentsOn_of_anticonnectedOn H σ
          ((anticomponentsOn H π Z).le hAZ) hAne hanti_σ
        exact ⟨B, Finpartition.mem_bind.mpr ⟨Z, hZ, hB⟩, hAB⟩
  · have hr_eq : r = rowWidth V + 1 := by unfold rowStride at hr_lt; omega
    have hm1_dec : m + 1 = decIdx V s := by unfold decIdx; rw [← hr_eq]; exact hm1_eq
    rw [hm1_dec, entryLe_decIdx H π σ s]
    exact hdec_step s hm1_dec.symm

/-- Helper for `decIdx` step in Lemma 14: when `decisive H π s = .edge f`, `PrefixEq` up to
`(s, rowWidth V)`, and `π.rep e ⊆ S_X ∈ (ptnInf H π s).parts`, we get `decisive π s ≤ decisive (π - e) s`. -/
private theorem deleteEdge_decLe_of_edge {H : Hypergraph3 V E} {π : Quasigraph H}
    {e : E} {s : ℕ} {f : E} (hdf : decisive H π s = DecisiveEdge.edge f)
    (heq_inf : PrefixEq H π (π.deleteEdge e) (ptnIdx V s (rowWidth V)))
    (hsub : ∃ S ∈ (ptnInf H π s).parts, π.rep e ⊆ S) :
    decisive H π s ≤ decisive H (π.deleteEdge e) s := by
  set σ := π.deleteEdge e
  have hS_eq : ptnInf H π s = ptnInf H σ s :=
    (entryEq_ptnIdx H π σ s (rowWidth V) le_rfl).mp (heq_inf _ le_rfl)
  obtain ⟨SX, hSX, heSX⟩ := hsub
  have hcon_eq : σ.contract (ptnInf H π s) = π.contract (ptnInf H π s) :=
    contract_deleteEdge_eq π (ptnInf H π s) (not_crosses_of_subset_part (ptnInf H π s) hSX heSX)
  have hexp_eq := exposureCodeTable_eq_of_prefixEq heq_inf
  have hAcyc_iff : (σ.contract (ptnInf H σ s)).complement.IsHyperAcyclic ↔
      (π.contract (ptnInf H π s)).complement.IsHyperAcyclic := by
    rw [← hS_eq, hcon_eq]
  have hL_eq : leadingEdgesTable H σ (buildPlanePrefix H σ s).p0 (ptnInf H σ s) =
      leadingEdgesTable H π (buildPlanePrefix H π s).p0 (ptnInf H π s) := by
    rw [← hS_eq]
    exact leadingEdgesTable_congr hcon_eq hexp_eq
  rw [hdf]
  have hd_π : computeDecisive H π (buildPlanePrefix H π s).p0 = DecisiveEdge.edge f :=
    (decisive_eq_computeDecisive H π s).symm.trans hdf
  rw [decisive_eq_computeDecisive H σ s]
  simp only [computeDecisive] at hd_π ⊢
  set Pπ := rowInf H π ((buildPlanePrefix H π s).p0 ⟨s, Nat.lt_succ_self s⟩)
  set Pσ := rowInf H σ ((buildPlanePrefix H σ s).p0 ⟨s, Nat.lt_succ_self s⟩)
  have hPπ : Pπ = ptnInf H π s := rfl
  have hPσ : Pσ = ptnInf H σ s := rfl
  split_ifs at hd_π with h1 h2 h3
  injection hd_π with hf_eq
  subst hf_eq
  have h1σ : ¬ (σ.contract Pσ).complement.IsHyperAcyclic := by
    rw [hPσ, hAcyc_iff, ← hPπ]; exact h1
  have h3σ : (leadingEdgesTable H σ (buildPlanePrefix H σ s).p0 Pσ).Nonempty := by
    rw [hPσ, hL_eq, ← hPπ]; exact h3
  by_cases h2σ : ∃ g ∈ leadingEdgesTable H σ (buildPlanePrefix H σ s).p0 Pσ,
      IsWeaklyRedundant H σ Pσ g
  · simp only [h1σ, h2σ, ↓reduceIte]
    exact DecisiveEdge.le_stop _
  · simp only [h1σ, h2σ, ↓reduceIte, dite_eq_left_of_eq_true (eq_true h3σ)]
    have hL_eq' : leadingEdgesTable H σ (buildPlanePrefix H σ s).p0 Pσ =
        leadingEdgesTable H π (buildPlanePrefix H π s).p0 Pπ := by
      rw [hPσ, hPπ]; exact hL_eq
    have hmax_eq : (leadingEdgesTable H σ (buildPlanePrefix H σ s).p0 Pσ).max' h3σ =
        (leadingEdgesTable H π (buildPlanePrefix H π s).p0 Pπ).max' h3 := by
      congr 1
    rw [hmax_eq]

/-- Lemma 14(a) (`l:stable-cycle`, crossing case): if `e` is used by `π`, `π(e)` crosses
`ptn H π i j` (`i ≤ |V|, j ≤ rowWidth V, (i, j) ≠ (0, 0)`), `π(e) ⊆ X ∈ (predPtn H π i j).parts`,
`π - e` is connected on `X`, and `∀ s < i, ∃ f, decisive H π s = .edge f`, then
`SigLt H π (π - e)`. -/
theorem sigLt_deleteEdge_of_cross {H : Hypergraph3 V E} {π : Quasigraph H}
    {e : E} (he_used : π.used e)
    {i j : ℕ} (hi : i ≤ Fintype.card V) (hj : j ≤ rowWidth V) (h0 : i ≠ 0 ∨ j ≠ 0)
    {X : Finset V} (hX : X ∈ (predPtn H π i j).parts) (heX : π.rep e ⊆ X)
    (hcross : Crosses (ptn H π i j) (π.rep e))
    (hprev_edge : ∀ s < i, ∃ f : E, decisive H π s = DecisiveEdge.edge f)
    (hconnX : ConnectedOn (π.deleteEdge e) X) :
    SigLt H π (π.deleteEdge e) := by
  set σ := π.deleteEdge e
  have htarget_le : ptnIdx V i j ≤ sigLen V := by
    unfold ptnIdx sigLen rowStride
    have hmul := Nat.mul_le_mul_right (rowWidth V + 2) hi
    rw [Nat.add_mul, one_mul]; omega
  have hpred_le_before : ∀ s r, r ≤ rowWidth V → ptnIdx V s r < ptnIdx V i j →
      predPtn H π i j ≤ ptn H π s r := by
    intro s r hr hlt
    have hpair : s < i ∨ (s = i ∧ r < j) := by
      unfold ptnIdx rowStride at hlt
      by_cases hsi : s < i
      · exact Or.inl hsi
      · by_cases heq : s = i
        · exact Or.inr ⟨heq, by subst heq; omega⟩
        · exfalso
          have hmul := Nat.mul_le_mul_right (rowWidth V + 2) (show i + 1 ≤ s by omega)
          rw [Nat.add_mul, one_mul] at hmul; omega
    unfold predPtn
    split_ifs with hj0
    · subst hj0
      have hs_lt : s < i := by rcases hpair with h | ⟨_, h⟩; exact h; omega
      rcases lt_or_eq_of_le (show s ≤ i - 1 by omega) with hlt' | rfl
      · exact ptn_antitone H π (Or.inl hlt')
      · exact ptn_antitone_j H π (i - 1) hr
    · rcases hpair with hsi | ⟨rfl, hrj⟩
      · exact ptn_antitone H π (Or.inl hsi)
      · exact ptn_antitone_j H π s (by omega)
  have hprefix_le : ∀ k < ptnIdx V i j, PrefixLe H π σ k := by
    intro k
    induction k with
    | zero =>
      intro _
      left
      intro m hm
      have hm0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      rw [show (0 : ℕ) = ptnIdx V 0 0 by simp [ptnIdx]]
      exact (entryEq_ptnIdx H π σ 0 0 (Nat.zero_le _)).mpr (by rw [ptn_zero_zero, ptn_zero_zero])
    | succ m ih =>
      intro hm_lt
      refine prefixLe_succ_of_le (ih (Nat.lt_of_succ_lt hm_lt)) ?_
      intro heq_m
      refine deleteEdge_entryLe_step he_used heX hconnX heq_m ?_ ?_ ?_ ?_
      · intro s r hr hle
        exact hpred_le_before s r hr (lt_of_le_of_lt hle (Nat.lt_of_succ_lt hm_lt)) hX
      · intro s hs_eq
        have hs_lt : s < i := by
          have : decIdx V s < ptnIdx V i j := hs_eq ▸ hm_lt
          unfold decIdx ptnIdx rowStride at this
          by_contra hge
          have hmul := Nat.mul_le_mul_right (rowWidth V + 2) (show i ≤ s by omega)
          omega
        obtain ⟨f, hdf⟩ := hprev_edge s hs_lt
        have hinf_le : ptnIdx V s (rowWidth V) ≤ m := by
          simp only [ptnIdx, decIdx] at hs_eq ⊢; omega
        obtain ⟨SX, hSX, hXsubSX⟩ := hpred_le_before s (rowWidth V) le_rfl (by omega) hX
        exact deleteEdge_decLe_of_edge hdf (fun t ht => heq_m t (ht.trans hinf_le))
          ⟨SX, hSX, heX.trans hXsubSX⟩
      · intro s hs_eq _
        exact hpred_le_before s 0 (Nat.zero_le _) (hs_eq ▸ hm_lt) hX
      · intro s hs_eq hs_pos
        have hs_lt : s - 1 < i := by
          have : ptnIdx V s 0 < ptnIdx V i j := hs_eq ▸ hm_lt
          unfold ptnIdx rowStride at this
          by_contra hge
          have hmul := Nat.mul_le_mul_right (rowWidth V + 2) (show i ≤ s - 1 by omega)
          have hmul2 : s * (rowWidth V + 2) = (s - 1) * (rowWidth V + 2) + (rowWidth V + 2) := by
            rw [← Nat.succ_mul, show (s - 1).succ = s by omega]
          omega
        exact hprev_edge (s - 1) hs_lt
  -- Now finish with strict inequality at `ptnIdx V i j`!
  have hpos_idx : 1 ≤ ptnIdx V i j := by
    unfold ptnIdx rowStride
    rcases h0 with hi0 | hj0
    · have := Nat.mul_le_mul_right (rowWidth V + 2) (show 1 ≤ i by omega); omega
    · omega
  have hprev_le := hprefix_le (ptnIdx V i j - 1) (by omega)
  refine sigLt_of_prefixLt htarget_le ?_
  have hidx_succ : ptnIdx V i j = (ptnIdx V i j - 1) + 1 := by omega
  rw [hidx_succ]
  refine prefixLt_succ_of_lt hprev_le ?_
  intro heq_prev
  rw [← hidx_succ, entryLt_ptnIdx H π σ i j hj]
  -- Extract the two distinct vertices `u, v ∈ π.rep e` separated at `ptn H π i j`!
  obtain ⟨Y₁, hY₁, Y₂, hY₂, hYne, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hcross
  simp only [Finset.mem_inter] at hu hv
  have huv : u ≠ v := fun h => hYne ((ptn H π i j).eq_of_mem_parts hY₁ hY₂ hu.2 (h ▸ hv.2))
  have hsep : (ptn H π i j).part u ≠ (ptn H π i j).part v := by
    rw [(ptn H π i j).part_eq_of_mem hY₁ hu.2, (ptn H π i j).part_eq_of_mem hY₂ hv.2]
    exact hYne
  by_cases hj0 : j = 0
  · subst hj0
    have hi_pos : 1 ≤ i := by rcases h0 with h | h; omega; exact absurd rfl h
    have hieq : i = (i - 1) + 1 := by omega
    have hdec_idx : decIdx V (i - 1) = ptnIdx V i 0 - 1 := by
      unfold decIdx ptnIdx rowStride
      have : i * (rowWidth V + 2) = (i - 1) * (rowWidth V + 2) + (rowWidth V + 2) := by
        rw [← Nat.succ_mul, show (i - 1).succ = i by omega]
      omega
    have hinf_idx : ptnIdx V (i - 1) (rowWidth V) ≤ ptnIdx V i 0 - 1 := by
      simp only [ptnIdx, decIdx] at hdec_idx ⊢; omega
    have hS_eq : ptnInf H π (i - 1) = ptnInf H σ (i - 1) :=
      (entryEq_ptnIdx H π σ (i - 1) (rowWidth V) le_rfl).mp (heq_prev _ hinf_idx)
    have hd_eq : decisive H π (i - 1) = decisive H σ (i - 1) :=
      (entryEq_decIdx H π σ (i - 1)).mp (heq_prev _ (hdec_idx ▸ le_rfl))
    obtain ⟨f, hdf⟩ := hprev_edge (i - 1) (by omega)
    have hdf_σ : decisive H σ (i - 1) = DecisiveEdge.edge f := hd_eq.symm.trans hdf
    have hX_in_S : X ∈ (ptnInf H π (i - 1)).parts := by simpa [predPtn] using hX
    -- `f ≠ e` because `π - e` is connected on `X`, so `e` is not an `X`-bridge (nor any `S`-bridge)!
    have hfe : f ≠ e := by
      intro hEq; subst hEq
      obtain ⟨_, _, hbr, _⟩ := decisive_edge_spec H π hdf
      obtain ⟨SF, hSF, hSFbr⟩ := hbr he_used
      have hXeqSF : X = SF := (ptnInf H π (i - 1)).eq_of_mem_parts hX_in_S hSF
        (heX hu.1) (hSFbr.2.2.1 hu.1)
      exact hSFbr.2.2.2 (hXeqSF ▸ hconnX)
    by_cases husedf : π.used f
    · -- Impossible! If `f` is used and `f ≠ e`, then `e` is an edge of `(π - f)*` inside `X`
      -- linking two distinct components `Y₁ ≠ Y₂` of `π - f` on `X`!
      exfalso
      rw [hieq, ptn_succ_zero, hdf] at hY₁ hY₂
      simp only [nextRowStart, husedf, ↓reduceIte] at hY₁ hY₂
      rw [Finpartition.mem_bind] at hY₁ hY₂
      obtain ⟨Z₁, hZ₁, hY₁c⟩ := hY₁
      obtain ⟨Z₂, hZ₂, hY₂c⟩ := hY₂
      have hZ₁X : Z₁ = X := (ptnInf H π (i - 1)).eq_of_mem_parts hZ₁ hX_in_S
        ((componentsOn (π.deleteEdge f) Z₁).le hY₁c hu.2) (heX hu.1)
      have hZ₂X : Z₂ = X := (ptnInf H π (i - 1)).eq_of_mem_parts hZ₂ hX_in_S
        ((componentsOn (π.deleteEdge f) Z₂).le hY₂c hv.2) (heX hv.1)
      subst hZ₁X; subst hZ₂X
      have hadj : (π.deleteEdge f).simpleGraph.Adj u v :=
        ⟨huv, e, by simp [hfe.symm, hu.1], by simp [hfe.symm, hv.1]⟩
      exact not_adj_of_ne_componentsOn (π.deleteEdge f) hY₁c hY₂c hYne hu.2 hv.2 hadj
    · -- `f` is unused (and `f ≠ e`): in `H - f`, every anticomponent of `π` stays anticonnected
      -- for `σ = π - e`, AND `Y₁ ∪ Y₂` becomes anticonnected for `σ` in `H - f` via `e`!
      -- Hence `ptn H π i 0 < ptn H σ i 0` (even if `X` had ≥ 3 anticomponents in `H - f`!).
      have husedf_σ : ¬ σ.used f := by simpa [σ, Quasigraph.used, hfe] using husedf
      have hrestrict_del : σ.restrictDeleteEdge f =
          (π.restrictDeleteEdge f).deleteEdge ⟨e, hfe.symm⟩ := by
        ext ⟨g, hgf⟩ x
        by_cases hge : g = e
        · subst hge; simp [σ, Quasigraph.restrictDeleteEdge]
        · have hne' : (⟨g, hgf⟩ : {g : E // g ≠ f}) ≠ ⟨e, hfe.symm⟩ :=
            fun h => hge (congrArg Subtype.val h)
          simp [σ, Quasigraph.restrictDeleteEdge, hge, hne']
      have hle_i0 : ptn H π i 0 ≤ ptn H σ i 0 := by
        rw [hieq, ptn_succ_zero, ptn_succ_zero, hdf, hdf_σ, ← hS_eq]
        simp only [nextRowStart, husedf, husedf_σ, ↓reduceIte]
        intro A hA
        rw [Finpartition.mem_bind] at hA
        obtain ⟨Z, hZ, hAZ⟩ := hA
        have hanti_σf : AnticonnectedOn (H.deleteEdge f) (σ.restrictDeleteEdge f) A := by
          rw [hrestrict_del]
          exact anticonnectedOn_deleteEdge_rep ⟨e, hfe.symm⟩
            (anticonnectedOn_of_mem_anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) hAZ)
        have hAne := (anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) Z).nonempty_of_mem_parts hAZ
        obtain ⟨B, hB, hAB⟩ := subset_part_anticomponentsOn_of_anticonnectedOn
          (H.deleteEdge f) (σ.restrictDeleteEdge f)
          ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) Z).le hAZ) hAne hanti_σf
        exact ⟨B, Finpartition.mem_bind.mpr ⟨Z, hZ, hB⟩, hAB⟩
      refine lt_of_le_of_ne hle_i0 ?_
      intro heq_i0
      apply hsep
      rw [heq_i0]
      rw [hieq, ptn_succ_zero, hdf] at hY₁ hY₂
      simp only [nextRowStart, husedf, ↓reduceIte] at hY₁ hY₂
      rw [Finpartition.mem_bind] at hY₁ hY₂
      obtain ⟨Z₁, hZ₁, hY₁a⟩ := hY₁
      obtain ⟨Z₂, hZ₂, hY₂a⟩ := hY₂
      have hZ₁X : Z₁ = X := (ptnInf H π (i - 1)).eq_of_mem_parts hZ₁ hX_in_S
        ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) Z₁).le hY₁a hu.2) (heX hu.1)
      have hZ₂X : Z₂ = X := (ptnInf H π (i - 1)).eq_of_mem_parts hZ₂ hX_in_S
        ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) Z₂).le hY₂a hv.2) (heX hv.1)
      subst Z₁; subst Z₂
      have hY₁_σ : AnticonnectedOn (H.deleteEdge f) (σ.restrictDeleteEdge f) Y₁ := by
        rw [hrestrict_del]
        exact anticonnectedOn_deleteEdge_rep ⟨e, hfe.symm⟩
          (anticonnectedOn_of_mem_anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) hY₁a)
      have hY₂_σ : AnticonnectedOn (H.deleteEdge f) (σ.restrictDeleteEdge f) Y₂ := by
        rw [hrestrict_del]
        exact anticonnectedOn_deleteEdge_rep ⟨e, hfe.symm⟩
          (anticonnectedOn_of_mem_anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) hY₂a)
      have hY12_σ : AnticonnectedOn (H.deleteEdge f) (σ.restrictDeleteEdge f) (Y₁ ∪ Y₂) :=
        anticonnectedOn_union hY₁_σ hY₂_σ (Or.inr ⟨⟨e, hfe.symm⟩,
          ⟨u, Finset.mem_inter.mpr ⟨π.rep_sub e hu.1, hu.2⟩⟩,
          ⟨v, Finset.mem_inter.mpr ⟨π.rep_sub e hv.1, hv.2⟩⟩,
          Or.inl (by simp [σ, Quasigraph.restrictDeleteEdge])⟩)
      have hsubX : Y₁ ∪ Y₂ ⊆ X := Finset.union_subset
        ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) X).le hY₁a)
        ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) X).le hY₂a)
      obtain ⟨B, hB, h12B⟩ := subset_part_anticomponentsOn_of_anticonnectedOn
        (H.deleteEdge f) (σ.restrictDeleteEdge f) hsubX ⟨u, Finset.mem_union_left _ hu.2⟩ hY12_σ
      have hBmem : B ∈ (ptn H σ i 0).parts := by
        rw [hieq, ptn_succ_zero, hdf_σ, ← hS_eq]
        simp only [nextRowStart, husedf_σ, ↓reduceIte]
        exact Finpartition.mem_bind.mpr ⟨X, hX_in_S, hB⟩
      rw [(ptn H σ i 0).part_eq_of_mem hBmem (h12B (Finset.mem_union_left _ hu.2)),
          (ptn H σ i 0).part_eq_of_mem hBmem (h12B (Finset.mem_union_right _ hv.2))]
  · -- Case `j > 0`:
    have hj_pos : 1 ≤ j := by omega
    have hjeq : j = (j - 1) + 1 := by omega
    have hprev_idx : ptnIdx V i (j - 1) = ptnIdx V i j - 1 := by unfold ptnIdx; omega
    have hP_eq : ptn H π i (j - 1) = ptn H σ i (j - 1) :=
      (entryEq_ptnIdx H π σ i (j - 1) (by omega)).mp (heq_prev _ (hprev_idx ▸ le_rfl))
    have hX_in_P : X ∈ (ptn H π i (j - 1)).parts := by simpa [predPtn, hj0] using hX
    by_cases hodd : Odd j
    · -- Impossible! `u` and `v` are adjacent in `π*` inside `X`, so cannot be in different components!
      exfalso
      rw [ptn_row_eq_rowStep, hjeq] at hY₁ hY₂
      simp only [rowStep, hjeq ▸ hodd, ↓reduceIte] at hY₁ hY₂
      rw [← ptn_row_eq_rowStep] at hY₁ hY₂
      rw [Finpartition.mem_bind] at hY₁ hY₂
      obtain ⟨Z₁, hZ₁, hY₁c⟩ := hY₁
      obtain ⟨Z₂, hZ₂, hY₂c⟩ := hY₂
      have hZ₁X : Z₁ = X := (ptn H π i (j - 1)).eq_of_mem_parts hZ₁ hX_in_P
        ((componentsOn π Z₁).le hY₁c hu.2) (heX hu.1)
      have hZ₂X : Z₂ = X := (ptn H π i (j - 1)).eq_of_mem_parts hZ₂ hX_in_P
        ((componentsOn π Z₂).le hY₂c hv.2) (heX hv.1)
      subst Z₁; subst Z₂
      exact not_adj_of_ne_componentsOn π hY₁c hY₂c hYne hu.2 hv.2 ⟨huv, e, hu.1, hv.1⟩
    · -- `j > 0` even: `Y₁ ∪ Y₂` becomes anticonnected in `σ = π - e`, so `ptn π i j < ptn σ i j`!
      have hle_ij : ptn H π i j ≤ ptn H σ i j := by
        rw [ptn_row_eq_rowStep H π, ptn_row_eq_rowStep H σ, hjeq]
        simp only [rowStep, hjeq ▸ hodd, ↓reduceIte]
        have hbase_eq : rowStep H π (ptn H π i 0) (j - 1) = rowStep H σ (ptn H σ i 0) (j - 1) := by
          rw [← ptn_row_eq_rowStep H π, ← ptn_row_eq_rowStep H σ, hP_eq]
        rw [← hbase_eq]
        intro A hA
        rw [Finpartition.mem_bind] at hA
        obtain ⟨Z, hZ, hAZ⟩ := hA
        have hanti_σ := anticonnectedOn_deleteEdge_rep e
          (anticonnectedOn_of_mem_anticomponentsOn H π hAZ)
        have hAne := (anticomponentsOn H π Z).nonempty_of_mem_parts hAZ
        obtain ⟨B, hB, hAB⟩ := subset_part_anticomponentsOn_of_anticonnectedOn H σ
          ((anticomponentsOn H π Z).le hAZ) hAne hanti_σ
        exact ⟨B, Finpartition.mem_bind.mpr ⟨Z, hZ, hB⟩, hAB⟩
      refine lt_of_le_of_ne hle_ij ?_
      intro heq_ij
      apply hsep
      rw [heq_ij]
      rw [ptn_row_eq_rowStep, hjeq] at hY₁ hY₂
      simp only [rowStep, hjeq ▸ hodd, ↓reduceIte] at hY₁ hY₂
      rw [← ptn_row_eq_rowStep] at hY₁ hY₂
      rw [Finpartition.mem_bind] at hY₁ hY₂
      obtain ⟨Z₁, hZ₁, hY₁a⟩ := hY₁
      obtain ⟨Z₂, hZ₂, hY₂a⟩ := hY₂
      have hZ₁X : Z₁ = X := (ptn H π i (j - 1)).eq_of_mem_parts hZ₁ hX_in_P
        ((anticomponentsOn H π Z₁).le hY₁a hu.2) (heX hu.1)
      have hZ₂X : Z₂ = X := (ptn H π i (j - 1)).eq_of_mem_parts hZ₂ hX_in_P
        ((anticomponentsOn H π Z₂).le hY₂a hv.2) (heX hv.1)
      subst Z₁; subst Z₂
      have hY12_σ : AnticonnectedOn H σ (Y₁ ∪ Y₂) :=
        anticonnectedOn_union
          (anticonnectedOn_deleteEdge_rep e (anticonnectedOn_of_mem_anticomponentsOn H π hY₁a))
          (anticonnectedOn_deleteEdge_rep e (anticonnectedOn_of_mem_anticomponentsOn H π hY₂a))
          (Or.inr ⟨e, ⟨u, Finset.mem_inter.mpr ⟨π.rep_sub e hu.1, hu.2⟩⟩,
            ⟨v, Finset.mem_inter.mpr ⟨π.rep_sub e hv.1, hv.2⟩⟩, Or.inl (by simp [σ])⟩)
      have hsubX : Y₁ ∪ Y₂ ⊆ X := Finset.union_subset
        ((anticomponentsOn H π X).le hY₁a) ((anticomponentsOn H π X).le hY₂a)
      obtain ⟨B, hB, h12B⟩ := subset_part_anticomponentsOn_of_anticonnectedOn H σ
        hsubX ⟨u, Finset.mem_union_left _ hu.2⟩ hY12_σ
      have hBmem : B ∈ (ptn H σ i j).parts := by
        rw [ptn_row_eq_rowStep, hjeq]
        simp only [rowStep, hjeq ▸ hodd, ↓reduceIte]
        rw [← ptn_row_eq_rowStep, ← hP_eq]
        exact Finpartition.mem_bind.mpr ⟨X, hX_in_P, hB⟩
      rw [(ptn H σ i j).part_eq_of_mem hBmem (h12B (Finset.mem_union_left _ hu.2)),
          (ptn H σ i j).part_eq_of_mem hBmem (h12B (Finset.mem_union_right _ hv.2))]

/-- Lemma 14(b) (`l:stable-cycle`, limit-class case): if `e` is used by `π`, `π(e) ⊆ X ∈ (ptnLim H π).parts`,
`π - e` is connected on `X`, and `π` stops/terminates at row `s₀ ≤ |V|` such that whenever
`PrefixEq H π (π - e) (ptnIdx V s₀ (rowWidth V))` holds, `decisive H π s₀ ≤ decisive H (π - e) s₀`,
then `Better H π (π - e)`. -/
theorem better_deleteEdge_of_lim {H : Hypergraph3 V E} {π : Quasigraph H}
    {e : E} (he_used : π.used e)
    {X : Finset V} (hX : X ∈ (ptnLim H π).parts) (heX : π.rep e ⊆ X)
    (hconnX : ConnectedOn (π.deleteEdge e) X)
    {s₀ : ℕ} (hs₀_le : s₀ ≤ Fintype.card V)
    (hs₀_lim : ptnInf H π s₀ = ptnLim H π)
    (hs₀_end : decisive H π s₀ = DecisiveEdge.term ∨ decisive H π s₀ = DecisiveEdge.stop)
    (hs₀_prev : ∀ s < s₀, ∃ f : E, decisive H π s = DecisiveEdge.edge f)
    (hs₀_dec_le : PrefixEq H π (π.deleteEdge e) (ptnIdx V s₀ (rowWidth V)) →
      decisive H π s₀ ≤ decisive H (π.deleteEdge e) s₀) :
    Better H π (π.deleteEdge e) := by
  set σ := π.deleteEdge e
  have hX_le_all : ∀ s r, r ≤ rowWidth V → s ≤ s₀ →
      ∃ A ∈ (ptn H π s r).parts, X ⊆ A := by
    intro s r hr hs
    have hle : ptnInf H π s₀ ≤ ptn H π s r := by
      rcases lt_or_eq_of_le hs with hlt | rfl
      · exact ptn_antitone H π (Or.inl hlt)
      · exact ptn_antitone_j H π s hr
    exact hle (hs₀_lim.symm ▸ hX)
  -- Induction up to `decIdx V s₀`:
  have hprefix_s₀ : ∀ k ≤ decIdx V s₀, PrefixLe H π σ k := by
    intro k
    induction k with
    | zero =>
      intro _
      left
      intro m hm
      have hm0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      rw [show (0 : ℕ) = ptnIdx V 0 0 by simp [ptnIdx]]
      exact (entryEq_ptnIdx H π σ 0 0 (Nat.zero_le _)).mpr (by rw [ptn_zero_zero, ptn_zero_zero])
    | succ m ih =>
      intro hm_le
      refine prefixLe_succ_of_le (ih (Nat.le_of_succ_le hm_le)) ?_
      intro heq_m
      refine deleteEdge_entryLe_step he_used heX hconnX heq_m ?_ ?_ ?_ ?_
      · intro s r hr hle
        have hs : s ≤ s₀ := by
          have : ptnIdx V s r ≤ decIdx V s₀ := hle.trans (Nat.le_of_succ_le hm_le)
          unfold ptnIdx decIdx rowStride at this
          by_contra hgt
          have hmul := Nat.mul_le_mul_right (rowWidth V + 2) (show s₀ + 1 ≤ s by omega)
          rw [Nat.add_mul, one_mul] at hmul; omega
        exact hX_le_all s r hr hs
      · intro s hs_eq
        have hs_le : s ≤ s₀ := by
          have : decIdx V s ≤ decIdx V s₀ := hs_eq ▸ hm_le
          unfold decIdx rowStride at this
          by_contra hgt
          have hmul := Nat.mul_le_mul_right (rowWidth V + 2) (show s₀ + 1 ≤ s by omega)
          rw [Nat.add_mul, one_mul] at hmul; omega
        have hinf_le : ptnIdx V s (rowWidth V) ≤ m := by
          simp only [ptnIdx, decIdx] at hs_eq ⊢; omega
        rcases lt_or_eq_of_le hs_le with hs_lt | rfl
        · obtain ⟨f, hdf⟩ := hs₀_prev s hs_lt
          obtain ⟨SX, hSX, hXsubSX⟩ := hX_le_all s (rowWidth V) le_rfl hs_le
          exact deleteEdge_decLe_of_edge hdf (fun t ht => heq_m t (ht.trans hinf_le))
            ⟨SX, hSX, heX.trans hXsubSX⟩
        · exact hs₀_dec_le (fun t ht => heq_m t (ht.trans hinf_le))
      · intro s hs_eq _
        have hs_le : s ≤ s₀ := by
          have : ptnIdx V s 0 ≤ decIdx V s₀ := hs_eq ▸ hm_le
          unfold ptnIdx decIdx rowStride at this
          by_contra hgt
          have hmul := Nat.mul_le_mul_right (rowWidth V + 2) (show s₀ + 1 ≤ s by omega)
          rw [Nat.add_mul, one_mul] at hmul; omega
        exact hX_le_all s 0 (Nat.zero_le _) hs_le
      · intro s hs_eq hs_pos
        have hs_lt : s - 1 < s₀ := by
          have : ptnIdx V s 0 ≤ decIdx V s₀ := hs_eq ▸ hm_le
          unfold ptnIdx decIdx rowStride at this
          by_contra hge
          have hmul := Nat.mul_le_mul_right (rowWidth V + 2) (show s₀ + 1 ≤ s by omega)
          rw [Nat.add_mul, one_mul] at hmul; omega
        exact hs₀_prev (s - 1) hs_lt
  have hdec_le_sig : decIdx V s₀ ≤ sigLen V := by
    unfold decIdx sigLen rowStride
    have hmul := Nat.mul_le_mul_right (rowWidth V + 2) hs₀_le
    rw [Nat.add_mul, one_mul]; omega
  rcases hprefix_s₀ (decIdx V s₀) le_rfl with heq_s₀ | hlt_s₀
  · -- Both `π` and `σ` agree through `decIdx V s₀`, where both are frozen at `.term` or `.stop`!
    -- Therefore `SigEq H π σ`, and since `σ.usedCount < π.usedCount`, `Better H π σ`!
    right
    refine ⟨?_, usedCount_deleteEdge_lt π he_used⟩
    have hS_eq : ptnInf H π s₀ = ptnInf H σ s₀ :=
      (entryEq_ptnIdx H π σ s₀ (rowWidth V) le_rfl).mp (heq_s₀ _ (by unfold ptnIdx decIdx; omega))
    have hd_eq : decisive H π s₀ = decisive H σ s₀ :=
      (entryEq_decIdx H π σ s₀).mp (heq_s₀ _ le_rfl)
    have hσ_end : decisive H σ s₀ = DecisiveEdge.term ∨ decisive H σ s₀ = DecisiveEdge.stop :=
      hd_eq ▸ hs₀_end
    have hfr_π : ∀ d, (∀ j, ptn H π (s₀ + d + 1) j = ptnInf H π s₀) ∧
        decisive H π (s₀ + d + 1) = decisive H π s₀ := by
      intro d
      induction d with
      | zero =>
        have hf := frozen_of_decisive_term_or_stop H π hs₀_end
        exact ⟨hf.2.1, hf.2.2.2⟩
      | succ k ih =>
        have hf := frozen_of_decisive_term_or_stop H π (ih.2.symm ▸ hs₀_end)
        exact ⟨fun j => (hf.2.1 j).trans (ih.1 (rowWidth V)), hf.2.2.2.trans ih.2⟩
    have hfr_σ : ∀ d, (∀ j, ptn H σ (s₀ + d + 1) j = ptnInf H σ s₀) ∧
        decisive H σ (s₀ + d + 1) = decisive H σ s₀ := by
      intro d
      induction d with
      | zero =>
        have hf := frozen_of_decisive_term_or_stop H σ hσ_end
        exact ⟨hf.2.1, hf.2.2.2⟩
      | succ k ih =>
        have hf := frozen_of_decisive_term_or_stop H σ (ih.2.symm ▸ hσ_end)
        exact ⟨fun j => (hf.2.1 j).trans (ih.1 (rowWidth V)), hf.2.2.2.trans ih.2⟩
    intro m _
    by_cases hm : m ≤ decIdx V s₀
    · exact heq_s₀ m hm
    · set s := m / rowStride V
      set r := m % rowStride V
      have hs_gt : s₀ < s := by
        have hm_eq : m = s * rowStride V + r := by
          simpa [s, r, Nat.mul_comm] using (Nat.div_add_mod m (rowStride V)).symm
        have hr_lt : r < rowStride V := Nat.mod_lt _ (by unfold rowStride; omega)
        simp only [decIdx, rowStride] at hm hm_eq hr_lt
        by_contra hle
        have hmul := Nat.mul_le_mul_right (rowWidth V + 2) (show s ≤ s₀ by omega)
        omega
      have hs_eq : s = s₀ + (s - s₀ - 1) + 1 := by omega
      simp only [EntryEq]
      split_ifs
      · change ptn H π s r = ptn H σ s r
        rw [hs_eq, (hfr_π _).1 r, (hfr_σ _).1 r, hS_eq]
      · change decisive H π s = decisive H σ s
        rw [hs_eq, (hfr_π _).2, (hfr_σ _).2, hd_eq]
  · exact Or.inl (sigLt_of_prefixLt hdec_le_sig hlt_s₀)

end Lemma14

/-! ### Theorem 7 (`t:enhancing`) and Corollary 8 (`cor:main`) -/

section SkeletalTheorem

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

/-- Helper: in any quasigraph `π`, if `ptnLim H π` is `π`-skeletal, then there is a least row
`s₀ ≤ |V|` where `decisive H π s₀ = .term` and `ptnInf H π s₀ = ptnLim H π`. -/
private theorem exists_term_of_isSkeletal {H : Hypergraph3 V E} {π : Quasigraph H}
    (hsk : IsSkeletal H π (ptnLim H π)) :
    ∃ s₀ ≤ Fintype.card V,
      ptnInf H π s₀ = ptnLim H π ∧
      decisive H π s₀ = DecisiveEdge.term ∧
      (∀ s < s₀, ∃ f : E, decisive H π s = DecisiveEdge.edge f) := by
  have hnotStop : ∀ s ≤ Fintype.card V, decisive H π s ≠ DecisiveEdge.stop := by
    intro s hs hst
    have hfr : ∀ k, ptnInf H π (s + k) = ptnInf H π s ∧ decisive H π (s + k) = DecisiveEdge.stop := by
      intro k
      induction k with
      | zero => exact ⟨rfl, hst⟩
      | succ m ih =>
        have hf := frozen_of_decisive_term_or_stop H π (Or.inr ih.2)
        exact ⟨hf.2.2.1.trans ih.1, hf.2.2.2.trans ih.2⟩
    have hlim := hfr (Fintype.card V - s)
    rw [Nat.add_sub_of_le hs] at hlim
    have hd_s : computeDecisive H π (buildPlanePrefix H π s).p0 = DecisiveEdge.stop :=
      (decisive_eq_computeDecisive H π s).symm.trans hst
    simp only [computeDecisive] at hd_s
    have hPs : rowInf H π ((buildPlanePrefix H π s).p0 ⟨s, Nat.lt_succ_self s⟩) = ptnLim H π :=
      hlim.1.symm
    rw [hPs] at hd_s
    simp only [hsk.2, ↓reduceIte] at hd_s
    cases hd_s
  have htermCard : decisive H π (Fintype.card V) = DecisiveEdge.term := by
    rcases decisive_at_card_term_or_stop H π with h | h
    · exact h
    · exact absurd h (hnotStop _ le_rfl)
  classical
  have hex : ∃ s, decisive H π s = DecisiveEdge.term := ⟨Fintype.card V, htermCard⟩
  let s₀ := Nat.find hex
  have hs₀_term : decisive H π s₀ = DecisiveEdge.term := Nat.find_spec hex
  have hs₀_le : s₀ ≤ Fintype.card V := Nat.find_min' hex htermCard
  have hs₀_prev : ∀ s < s₀, ∃ f : E, decisive H π s = DecisiveEdge.edge f := by
    intro s hs
    have hnt : decisive H π s ≠ DecisiveEdge.term := Nat.find_min hex hs
    have hns : decisive H π s ≠ DecisiveEdge.stop := hnotStop s (by omega)
    cases hds : decisive H π s with
    | term => exact absurd hds hnt
    | stop => exact absurd hds hns
    | edge f => exact ⟨f, rfl⟩
  have hfr_lim : ptnInf H π s₀ = ptnLim H π := by
    have hfr : ∀ k, ptnInf H π (s₀ + k) = ptnInf H π s₀ ∧
        decisive H π (s₀ + k) = DecisiveEdge.term := by
      intro k
      induction k with
      | zero => exact ⟨rfl, hs₀_term⟩
      | succ m ih =>
        have hf := frozen_of_decisive_term_or_stop H π (Or.inl ih.2)
        exact ⟨hf.2.2.1.trans ih.1, hf.2.2.2.trans ih.2⟩
    have := (hfr (Fintype.card V - s₀)).1
    rw [Nat.add_sub_of_le hs₀_le] at this
    exact this.symm
  exact ⟨s₀, hs₀_le, hfr_lim, hs₀_term, hs₀_prev⟩

/-- Helper: if `e` is used by `π`, `π.rep e = {u, v}` crosses `ptn H π i j` (`i ≤ |V|, j ≤ rowWidth V`),
and `X ∈ (predPtn H π i j).parts` contains `u` and `v`, then `ConnectedOn π X`. -/
private theorem connectedOn_predPtn_of_used_cross {H : Hypergraph3 V E} {π : Quasigraph H}
    {e : E} {i j : ℕ} (_h0 : i ≠ 0 ∨ j ≠ 0)
    {X : Finset V} (hX : X ∈ (predPtn H π i j).parts) (heX : π.rep e ⊆ X)
    (hcross : Crosses (ptn H π i j) (π.rep e)) :
    ConnectedOn π X := by
  by_cases hj0 : j = 0
  · simp only [predPtn, hj0, ↓reduceIte] at hX
    exact (ptnInf_isSolid H π (i - 1) X hX).1
  · have hj_pos : 1 ≤ j := by omega
    have hjeq : j = (j - 1) + 1 := by omega
    simp only [predPtn, hj0, ↓reduceIte] at hX
    by_cases hodd : Odd j
    · -- Impossible: adjacent vertices `u, v` of `π*` cannot lie in different components of `π` on `X`!
      exfalso
      obtain ⟨Y₁, hY₁, Y₂, hY₂, hYne, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hcross
      simp only [Finset.mem_inter] at hu hv
      have huv : u ≠ v := fun h => hYne ((ptn H π i j).eq_of_mem_parts hY₁ hY₂ hu.2 (h ▸ hv.2))
      rw [ptn_row_eq_rowStep, hjeq] at hY₁ hY₂
      simp only [rowStep, hjeq ▸ hodd, ↓reduceIte] at hY₁ hY₂
      rw [← ptn_row_eq_rowStep] at hY₁ hY₂
      rw [Finpartition.mem_bind] at hY₁ hY₂
      obtain ⟨Z₁, hZ₁, hY₁c⟩ := hY₁
      obtain ⟨Z₂, hZ₂, hY₂c⟩ := hY₂
      have hZ₁X : Z₁ = X := (ptn H π i (j - 1)).eq_of_mem_parts hZ₁ hX
        ((componentsOn π Z₁).le hY₁c hu.2) (heX hu.1)
      have hZ₂X : Z₂ = X := (ptn H π i (j - 1)).eq_of_mem_parts hZ₂ hX
        ((componentsOn π Z₂).le hY₂c hv.2) (heX hv.1)
      subst hZ₁X; subst hZ₂X
      exact not_adj_of_ne_componentsOn π hY₁c hY₂c hYne hu.2 hv.2 ⟨huv, e, hu.1, hv.1⟩
    · -- `j ≥ 2` is even, so `j - 1` is odd, so `ptn H π i (j - 1)` consists of components of `π`!
      have hodd_prev : Odd (j - 1) := by
        rcases Nat.even_or_odd j with ⟨m, hm⟩ | ho
        · exact ⟨m - 1, by omega⟩
        · exact absurd ho hodd
      have hj2 : j - 1 = (j - 2) + 1 := by rcases hodd_prev with ⟨m, hm⟩; omega
      rw [ptn_row_eq_rowStep, hj2] at hX
      simp only [rowStep, hj2 ▸ hodd_prev, ↓reduceIte] at hX
      rw [Finpartition.mem_bind] at hX
      obtain ⟨Z, _, hXZ⟩ := hX
      exact connectedOn_of_mem_componentsOn π hXZ

/-- **Theorem 7 (`t:enhancing`, Kaiser–Vrána 2020):**
For any quasigraph `π` in a finite `3`-hypergraph `H`, if `ptnLim H π` is not `π`-skeletal or
`π` is not acyclic, then there exists a quasigraph `ρ` in `H` with `Better H π ρ` (either
`SigLt H π ρ`, or `SigEq H π ρ` and `ρ.usedCount < π.usedCount`). -/
theorem skeletal_enhancing {H : Hypergraph3 V E} (π : Quasigraph H)
    (h : ¬ IsSkeletal H π (ptnLim H π) ∨ ¬ π.IsAcyclic) :
    ∃ ρ : Quasigraph H, Better H π ρ := by
  by_cases hsk : IsSkeletal H π (ptnLim H π)
  · -- Case 2: `ptnLim H π` IS `π`-skeletal, so `¬ π.IsAcyclic`!
    have hnotAcyc : ¬ π.IsAcyclic := by
      rcases h with h1 | h2
      · exact absurd hsk h1
      · exact h2
    obtain ⟨s₀, hs₀_le, hs₀_lim, hs₀_term, hs₀_prev⟩ := exists_term_of_isSkeletal hsk
    -- Helper: if `e` is used, `π.rep e ⊆ Q ∈ (ptnLim H π).parts`, and `ConnectedOn (π - e) Q`,
    -- then Lemma 14(b) gives `Better H π (π - e)`!
    have hlim_better : ∀ {e : E} {Q : Finset V}, π.used e → Q ∈ (ptnLim H π).parts →
        π.rep e ⊆ Q → ConnectedOn (π.deleteEdge e) Q → ∃ ρ, Better H π ρ := by
      intro e Q he_used hQ heQ hconnQ
      exact ⟨π.deleteEdge e, better_deleteEdge_of_lim he_used hQ heQ hconnQ hs₀_le hs₀_lim
        (Or.inl hs₀_term) hs₀_prev (fun _ => hs₀_term ▸ DecisiveEdge.term_le _)⟩
    -- Helper: if `π.toMultigraph.ends` is NOT injective, we have two parallel hyperedges `e₁ ≠ e₂`!
    by_cases hinj : Function.Injective π.toMultigraph.ends
    · -- Subcase 2B: `π.toMultigraph.ends` is injective, so `π.simpleGraph` contains a simple cycle `p`!
      have hnotSGAcyc : ¬ π.simpleGraph.IsAcyclic := by
        intro ha
        apply hnotAcyc
        refine ⟨hinj, ?_⟩
        rw [π.toMultigraph_toSimpleGraph]
        exact ha
      simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hnotSGAcyc
      obtain ⟨v₀, p, hp⟩ := hnotSGAcyc
      -- Every edge `s(a, b) ∈ p.edges` comes from a unique used hyperedge `e` with `π.rep e = {a, b}`.
      have hedge_of_mem : ∀ {a b : V}, s(a, b) ∈ p.edges →
          ∃ e : E, π.used e ∧ π.rep e = {a, b} := by
        intro a b hmem
        have hadj : π.simpleGraph.Adj a b := p.adj_of_mem_edges hmem
        obtain ⟨hab, e, ha, hb⟩ := hadj
        have he_used : π.used e := ⟨a, ha⟩
        have h2 := (π.used_iff_card_eq_two e).mp he_used
        have hsub : ({a, b} : Finset V) ⊆ π.rep e := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact ⟨e, he_used, (Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hab, h2])).symm⟩
      -- Helper: for any edge `s(a, b) ∈ p.edges` with `π.rep e = {a, b}`, if all vertices of `p`
      -- lie in `Y : Finset V` and `ConnectedOn π Y`, then `ConnectedOn (π - e) Y`!
      have hconn_minus_cycle_edge : ∀ {a b : V} {e : E} {Y : Finset V},
          s(a, b) ∈ p.edges → π.rep e = {a, b} → (∀ w ∈ p.support, w ∈ Y) →
          ConnectedOn π Y → ConnectedOn (π.deleteEdge e) Y := by
        intro a b e Y hsab hrep hpY hconnY
        have hab : a ≠ b := (p.adj_of_mem_edges hsab).1
        -- The complementary path of `p` avoiding `s(a, b)` connects `a` to `b` in `(π - e)*` inside `Y`!
        have hsplit : ∀ {u w : V} (q : π.simpleGraph.Walk u w), q.edges.Nodup →
            (∀ z ∈ q.support, z ∈ Y) → s(a, b) ∈ q.edges →
            (Relation.ReflTransGen (StepOn (π.deleteEdge e) Y) u a ∧
             Relation.ReflTransGen (StepOn (π.deleteEdge e) Y) b w) ∨
            (Relation.ReflTransGen (StepOn (π.deleteEdge e) Y) u b ∧
             Relation.ReflTransGen (StepOn (π.deleteEdge e) Y) a w) := by
          intro u w q
          induction q with
          | nil => intro _ _ h; simp at h
          | @cons u₁ u₂ w hadj q' ih =>
            intro hnd hqY hmem
            simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hmem
            have hu₁Y : u₁ ∈ Y := hqY u₁ (SimpleGraph.Walk.start_mem_support _)
            have hq'Y : ∀ z ∈ q'.support, z ∈ Y := fun z hz =>
              hqY z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
            have hstep_ne : ∀ {x y : V}, x ∈ Y → y ∈ Y → π.simpleGraph.Adj x y →
                s(x, y) ≠ s(a, b) → StepOn (π.deleteEdge e) Y x y := by
              intro x y hxY hyY hxy hne
              obtain ⟨hxy_ne, g, hgx, hgy⟩ := hxy
              have hge : g ≠ e := by
                intro h; subst h
                apply hne
                have h2 := (π.used_iff_card_eq_two g).mp ⟨x, hgx⟩
                have hsub : ({x, y} : Finset V) ⊆ {a, b} := by
                  rw [← hrep]
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                have heq := Finset.eq_of_subset_of_card_le hsub
                  (by rw [Finset.card_pair hxy_ne, Finset.card_pair hab])
                apply Sym2.ext
                intro z
                have hz_iff : z ∈ ({x, y} : Finset V) ↔ z ∈ ({a, b} : Finset V) := by rw [heq]
                simpa [Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton] using hz_iff
              exact ⟨hxY, hyY, hxy_ne, g, by simp [hge, hgx], by simp [hge, hgy]⟩
            rcases hmem with heq_ab | hmem'
            · have hall : ∀ {x y : V} (r : π.simpleGraph.Walk x y),
                  (∀ z ∈ r.support, z ∈ Y) → (∀ s ∈ r.edges, s ∈ q'.edges) →
                  Relation.ReflTransGen (StepOn (π.deleteEdge e) Y) x y := by
                intro x y r hrY hred
                induction r with
                | nil => exact Relation.ReflTransGen.refl
                | @cons x₁ x₂ y hxy r' ihr =>
                  have hx₁Y := hrY x₁ (SimpleGraph.Walk.start_mem_support _)
                  have hx₂Y := hrY x₂ (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
                  have h1 : s(x₁, x₂) ∈ q'.edges := hred _ (List.mem_cons_self ..)
                  have hne1 : s(x₁, x₂) ≠ s(a, b) := fun h' => hnd.1 (by rw [← heq_ab, ← h']; exact h1)
                  exact Relation.ReflTransGen.head (hstep_ne hx₁Y hx₂Y hxy hne1)
                    (ihr (fun z hz => hrY z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz))
                         (fun s hs => hred s (List.mem_cons_of_mem _ hs)))
              have hq' := hall q' hq'Y (fun _ h => h)
              rcases Sym2.eq_iff.mp heq_ab.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨Relation.ReflTransGen.refl, hq'⟩
              · exact Or.inr ⟨Relation.ReflTransGen.refl, hq'⟩
            · have hne1 : s(u₁, u₂) ≠ s(a, b) := fun h' => hnd.1 (h'.symm ▸ hmem')
              have hu₂Y := hq'Y u₂ (SimpleGraph.Walk.start_mem_support _)
              have hst1 := hstep_ne hu₁Y hu₂Y hadj hne1
              rcases ih hnd.2 hq'Y hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Relation.ReflTransGen.head hst1 h1, h2⟩
              · exact Or.inr ⟨Relation.ReflTransGen.head hst1 h1, h2⟩
        have hpath_ab : Relation.ReflTransGen (StepOn (π.deleteEdge e) Y) a b := by
          rcases hsplit p hp.edges_nodup hpY hsab with ⟨hva, hbv⟩ | ⟨hvb, hav⟩
          · exact (reflTransGen_stepOn_symm _ Y hva).trans (reflTransGen_stepOn_symm _ Y hbv)
          · exact hav.trans hvb
        -- Now replace any use of `e = {a, b}` in `hconnY` by `hpath_ab`!
        refine ⟨hconnY.1, fun x hx y hy => ?_⟩
        have hxy := hconnY.2 x hx y hy
        clear hy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail z₁ z₂ _ hs ih =>
          refine ih.trans ?_
          obtain ⟨hz₁, hz₂, hne, g, hgz₁, hgz₂⟩ := hs
          by_cases hge : g = e
          · subst hge
            rw [hrep, Finset.mem_insert, Finset.mem_singleton] at hgz₁ hgz₂
            rcases hgz₁ with rfl | rfl <;> rcases hgz₂ with rfl | rfl
            · exact Relation.ReflTransGen.refl
            · exact hpath_ab
            · exact reflTransGen_stepOn_symm _ Y hpath_ab
            · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨hz₁, hz₂, hne, g, by simp [hge, hgz₁], by simp [hge, hgz₂]⟩
      -- Now check whether `p` crosses `ptnLim H π` or stays inside one class `Q ∈ (ptnLim H π).parts`!
      by_cases hcross_lim : ∃ a b : V, s(a, b) ∈ p.edges ∧ (ptnLim H π).part a ≠ (ptnLim H π).part b
      · -- Choose a `ptnLim`-crossing edge of `p` minimizing `exposureCodeTable`!
        classical
        let crossSet : Finset (V × V) := Finset.univ.filter fun ab =>
          s(ab.1, ab.2) ∈ p.edges ∧ (ptnLim H π).part ab.1 ≠ (ptnLim H π).part ab.2
        have hcross_ne : crossSet.Nonempty := by
          obtain ⟨a, b, hab, hne⟩ := hcross_lim
          exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hne⟩⟩
        let score : V × V → ℕ := fun ab =>
          exposureCodeTable H π (buildPlanePrefix H π s₀).p0
            ((ptnLim H π).part ab.1) ((ptnLim H π).part ab.2)
        obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ := Finset.exists_min_image crossSet score hcross_ne
        simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab_mem
        obtain ⟨hsab, hne_ab⟩ := hab_mem
        obtain ⟨e, he_used, hrep_e⟩ := hedge_of_mem hsab
        have hQa : (ptnLim H π).part a ∈ (ptnInf H π s₀).parts :=
          hs₀_lim.symm ▸ (ptnLim H π).part_mem.mpr (Finset.mem_univ a)
        have hQb : (ptnLim H π).part b ∈ (ptnInf H π s₀).parts :=
          hs₀_lim.symm ▸ (ptnLim H π).part_mem.mpr (Finset.mem_univ b)
        obtain ⟨i, j, hi_s₀, hj_w, hcode, h0, hsep_ab, ⟨X, hX, haX, hbX⟩, hprev_i, _⟩ :=
          exposure_spec H π hQa hQb hne_ab
        have ha_in_Qa : a ∈ (ptnLim H π).part a := (ptnLim H π).mem_part_self.mpr (Finset.mem_univ a)
        have hb_in_Qb : b ∈ (ptnLim H π).part b := (ptnLim H π).mem_part_self.mpr (Finset.mem_univ b)
        have heX : π.rep e ⊆ X := by
          rw [hrep_e]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact haX ha_in_Qa
          · exact hbX hb_in_Qb
        -- Show `Crosses (ptn H π i j) (π.rep e)`: since `ptnInf s₀ ≤ ptn i j` and `SeparatedAt (ptn i j) Qa Qb`!
        have hcross_e : Crosses (ptn H π i j) (π.rep e) := by
          have hle_ij : ptnLim H π ≤ ptn H π i j := by
            rw [← hs₀_lim]
            rcases lt_or_eq_of_le hi_s₀ with hlt | rfl
            · exact ptn_antitone H π (Or.inl hlt)
            · exact ptn_antitone_j H π i hj_w
          obtain ⟨Pa, hPa, hQaPa⟩ := hle_ij (hs₀_lim ▸ hQa)
          obtain ⟨Pb, hPb, hQbPb⟩ := hle_ij (hs₀_lim ▸ hQb)
          have hneP : Pa ≠ Pb := by
            intro hEq; subst hEq
            obtain ⟨x, hx, y, hy, hxy_ne⟩ := hsep_ab
            rw [(ptn H π i j).part_eq_of_mem hPa (hQaPa hx),
                (ptn H π i j).part_eq_of_mem hPa (hQbPb hy)] at hxy_ne
            exact hxy_ne rfl
          refine ⟨Pa, hPa, Pb, hPb, hneP,
            ⟨a, Finset.mem_inter.mpr ⟨by rw [hrep_e]; exact Finset.mem_insert_self a {b}, hQaPa ha_in_Qa⟩⟩,
            ⟨b, Finset.mem_inter.mpr ⟨by rw [hrep_e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hQbPb hb_in_Qb⟩⟩⟩
        -- Show every edge `s(x, y) ∈ p.edges` has `predPtn.part x = predPtn.part y` (by minimality of `(a, b)`!),
        -- hence every vertex `w ∈ p.support` lies in `X`!
        have hedge_same_pred : ∀ {x y : V}, s(x, y) ∈ p.edges →
            (predPtn H π i j).part x = (predPtn H π i j).part y := by
          intro x y hsxy
          have hle_pred : ptnLim H π ≤ predPtn H π i j := by
            rw [← hs₀_lim]
            unfold predPtn
            split_ifs with hj0
            · subst hj0
              have hi_pos : 1 ≤ i := by rcases h0 with h | h; omega; exact absurd rfl h
              exact ptn_antitone H π (Or.inl (by omega))
            · rcases lt_or_eq_of_le hi_s₀ with hlt | rfl
              · exact ptn_antitone H π (Or.inl hlt)
              · exact ptn_antitone_j H π i (by omega)
          by_cases hxy_lim : (ptnLim H π).part x = (ptnLim H π).part y
          · obtain ⟨Pxy, hPxy, hsub⟩ := hle_pred ((ptnLim H π).part_mem.mpr (Finset.mem_univ x))
            rw [(predPtn H π i j).part_eq_of_mem hPxy (hsub ((ptnLim H π).mem_part_self.mpr (Finset.mem_univ x))),
                (predPtn H π i j).part_eq_of_mem hPxy (hsub (hxy_lim ▸ (ptnLim H π).mem_part_self.mpr (Finset.mem_univ y)))]
          · -- `x, y` are separated at `ptnLim`, so `score (a, b) ≤ score (x, y)`!
            have hge : pairCode V i j ≤
                exposureCodeTable H π (buildPlanePrefix H π s₀).p0
                  ((ptnLim H π).part x) ((ptnLim H π).part y) := by
              rw [hcode]
              exact hab_min (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsxy, hxy_lim⟩)
            by_contra hne_pred
            -- Then `SeparatedAt (predPtn H π i j) (part x) (part y)`, giving exposure `< pairCode V i j`!
            have hsep_pred : SeparatedAt (predPtn H π i j) ((ptnLim H π).part x) ((ptnLim H π).part y) :=
              ⟨x, (ptnLim H π).mem_part_self.mpr (Finset.mem_univ x),
               y, (ptnLim H π).mem_part_self.mpr (Finset.mem_univ y), hne_pred⟩
            unfold predPtn at hsep_pred
            split_ifs at hsep_pred with hj0
            · subst hj0
              have hi_pos : 1 ≤ i := by rcases h0 with h | h; omega; exact absurd rfl h
              have hle_inf : exposureCodeTable H π (buildPlanePrefix H π s₀).p0
                  ((ptnLim H π).part x) ((ptnLim H π).part y) ≤ pairCode V (i - 1) (rowWidth V) :=
                Nat.sInf_le ⟨⟨i - 1, by omega⟩, rowWidth V, le_rfl, rfl,
                  by rw [tablePtn_eq_ptn]; exact hsep_pred⟩
              have hlt_c : pairCode V (i - 1) (rowWidth V) < pairCode V i 0 :=
                (pairCode_lt_iff le_rfl (Nat.zero_le _)).mpr (Or.inl (show i - 1 < i by omega))
              omega
            · have hle_inf : exposureCodeTable H π (buildPlanePrefix H π s₀).p0
                  ((ptnLim H π).part x) ((ptnLim H π).part y) ≤ pairCode V i (j - 1) :=
                Nat.sInf_le ⟨⟨i, by omega⟩, j - 1, by omega, rfl,
                  by rw [tablePtn_eq_ptn]; exact hsep_pred⟩
              have hlt_c : pairCode V i (j - 1) < pairCode V i j :=
                (pairCode_lt_iff (by omega) hj_w).mpr (Or.inr ⟨rfl, by omega⟩)
              omega
        have hpX : ∀ w ∈ p.support, w ∈ X := by
          have ha_sup : a ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p hsab
          have hall_same : ∀ {u w : V} (q : π.simpleGraph.Walk u w),
              (∀ s ∈ q.edges, s ∈ p.edges) →
              ∀ z ∈ q.support, (predPtn H π i j).part z = (predPtn H π i j).part u := by
            intro u w q
            induction q with
            | nil =>
              intro _ z hz; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
              rw [hz]
            | @cons u₁ u₂ w _ q' ih =>
              intro hq z hz
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              have h1 := hedge_same_pred (hq _ (List.mem_cons_self ..))
              rcases hz with rfl | hz'
              · rfl
              · exact (ih (fun s hs => hq s (List.mem_cons_of_mem _ hs)) z hz').trans h1.symm
          intro w hw
          have hw_eq := (hall_same p (fun _ h => h) w hw).trans
            (hall_same p (fun _ h => h) a ha_sup).symm
          have ha_part : (predPtn H π i j).part a = X :=
            (predPtn H π i j).part_eq_of_mem hX (haX ha_in_Qa)
          rw [← ha_part, ← hw_eq]
          exact (predPtn H π i j).mem_part_self.mpr (Finset.mem_univ w)
        have hconnX_π : ConnectedOn π X := connectedOn_predPtn_of_used_cross h0 hX heX hcross_e
        have hconnX_del : ConnectedOn (π.deleteEdge e) X :=
          hconn_minus_cycle_edge hsab hrep_e hpX hconnX_π
        exact ⟨π.deleteEdge e, Or.inl (sigLt_deleteEdge_of_cross he_used (hi_s₀.trans hs₀_le) hj_w
          h0 hX heX hcross_e hprev_i hconnX_del)⟩
      · -- Every edge of `p` stays in the same class `Q := (ptnLim H π).part v₀`!
        push Not at hcross_lim
        set Q := (ptnLim H π).part v₀
        have hQ : Q ∈ (ptnLim H π).parts := (ptnLim H π).part_mem.mpr (Finset.mem_univ v₀)
        have hpQ : ∀ w ∈ p.support, w ∈ Q := by
          have hall : ∀ {u w : V} (q : π.simpleGraph.Walk u w),
              (∀ s ∈ q.edges, s ∈ p.edges) →
              ∀ z ∈ q.support, (ptnLim H π).part z = (ptnLim H π).part u := by
            intro u w q
            induction q with
            | nil =>
              intro _ z hz; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]
            | @cons u₁ u₂ w _ q' ih =>
              intro hq z hz
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              have h1 := hcross_lim u₁ u₂ (hq _ (List.mem_cons_self ..))
              rcases hz with rfl | hz'
              · rfl
              · exact (ih (fun s hs => hq s (List.mem_cons_of_mem _ hs)) z hz').trans h1.symm
          intro w hw
          dsimp only [Q]
          rw [← hall p (fun _ h => h) w hw]
          exact (ptnLim H π).mem_part_self.mpr (Finset.mem_univ w)
        have hplen : 0 < p.edges.length := by
          rw [SimpleGraph.Walk.length_edges]; exact Nat.lt_of_lt_of_le (by omega) hp.three_le_length
        obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil p.edges (List.ne_nil_of_length_pos hplen)
        induction s using Sym2.ind with
        | _ a b =>
          obtain ⟨e, he_used, hrep_e⟩ := hedge_of_mem hs
          have heQ : π.rep e ⊆ Q := by
            rw [hrep_e]
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hpQ _ (SimpleGraph.Walk.fst_mem_support_of_mem_edges p hs)
            · exact hpQ _ (SimpleGraph.Walk.snd_mem_support_of_mem_edges p hs)
          exact hlim_better he_used hQ heQ
            (hconn_minus_cycle_edge hs hrep_e hpQ (hsk.1 Q hQ).1)
    · -- Subcase 2A: two parallel used hyperedges `e₁ ≠ e₂` with `π.rep e₁ = π.rep e₂`!
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, hend_eq, hne_sub⟩ := hinj
      have hne : e₁ ≠ e₂ := fun h => hne_sub (Subtype.ext h)
      have hrep_eq : π.rep e₁ = π.rep e₂ := by
        simp only [Quasigraph.toMultigraph] at hend_eq
        exact (finsetPairSym2_eq_iff _ _).mp hend_eq
      have h2 := (π.used_iff_card_eq_two e₁).mp he₁
      obtain ⟨a, b, hab, hrep₁⟩ := Finset.card_eq_two.mp h2
      -- Removing `e₁` preserves `simpleGraph` completely because `e₂` has the exact same `{a, b}`!
      have hsg_eq : (π.deleteEdge e₁).simpleGraph = π.simpleGraph := by
        ext x y
        simp only [Quasigraph.simpleGraph]
        constructor
        · rintro ⟨hxy, g, hgx, hgy⟩
          by_cases hg : g = e₁
          · subst hg; simp at hgx
          · exact ⟨hxy, g, by simpa [hg] using hgx, by simpa [hg] using hgy⟩
        · rintro ⟨hxy, g, hgx, hgy⟩
          by_cases hg : g = e₁
          · subst hg
            exact ⟨hxy, e₂, by simp [hne.symm, ← hrep_eq, hgx], by simp [hne.symm, ← hrep_eq, hgy]⟩
          · exact ⟨hxy, g, by simp [hg, hgx], by simp [hg, hgy]⟩
      have hconn_same : ∀ Y : Finset V, ConnectedOn π Y → ConnectedOn (π.deleteEdge e₁) Y := by
        intro Y hY
        refine ⟨hY.1, fun x hx y hy => ?_⟩
        have hxy := hY.2 x hx y hy
        clear hy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih => exact ih.tail ⟨hs.1, hs.2.1, hsg_eq.symm ▸ hs.2.2⟩
      by_cases hsame : (ptnLim H π).part a = (ptnLim H π).part b
      · set Q := (ptnLim H π).part a
        have hQ : Q ∈ (ptnLim H π).parts := (ptnLim H π).part_mem.mpr (Finset.mem_univ a)
        have heQ : π.rep e₁ ⊆ Q := by
          rw [hrep₁]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (ptnLim H π).mem_part_self.mpr (Finset.mem_univ _)
          · exact hsame ▸ (ptnLim H π).mem_part_self.mpr (Finset.mem_univ _)
        exact hlim_better he₁ hQ heQ (hconn_same Q (hsk.1 Q hQ).1)
      · have hQa : (ptnLim H π).part a ∈ (ptnInf H π s₀).parts :=
          hs₀_lim.symm ▸ (ptnLim H π).part_mem.mpr (Finset.mem_univ a)
        have hQb : (ptnLim H π).part b ∈ (ptnInf H π s₀).parts :=
          hs₀_lim.symm ▸ (ptnLim H π).part_mem.mpr (Finset.mem_univ b)
        obtain ⟨i, j, hi_s₀, hj_w, _, h0, hsep_ab, ⟨X, hX, haX, hbX⟩, hprev_i, _⟩ :=
          exposure_spec H π hQa hQb hsame
        have ha_in_Qa := (ptnLim H π).mem_part_self.mpr (Finset.mem_univ a)
        have hb_in_Qb := (ptnLim H π).mem_part_self.mpr (Finset.mem_univ b)
        have heX : π.rep e₁ ⊆ X := by
          rw [hrep₁]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact haX ha_in_Qa
          · exact hbX hb_in_Qb
        have hcross_e : Crosses (ptn H π i j) (π.rep e₁) := by
          have hle_ij : ptnLim H π ≤ ptn H π i j := by
            rw [← hs₀_lim]
            rcases lt_or_eq_of_le hi_s₀ with hlt | rfl
            · exact ptn_antitone H π (Or.inl hlt)
            · exact ptn_antitone_j H π i hj_w
          obtain ⟨Pa, hPa, hQaPa⟩ := hle_ij (hs₀_lim ▸ hQa)
          obtain ⟨Pb, hPb, hQbPb⟩ := hle_ij (hs₀_lim ▸ hQb)
          have hneP : Pa ≠ Pb := by
            intro hEq; subst hEq
            obtain ⟨x, hx, y, hy, hxy_ne⟩ := hsep_ab
            rw [(ptn H π i j).part_eq_of_mem hPa (hQaPa hx),
                (ptn H π i j).part_eq_of_mem hPa (hQbPb hy)] at hxy_ne
            exact hxy_ne rfl
          refine ⟨Pa, hPa, Pb, hPb, hneP,
            ⟨a, Finset.mem_inter.mpr ⟨by rw [hrep₁]; exact Finset.mem_insert_self a {b}, hQaPa ha_in_Qa⟩⟩,
            ⟨b, Finset.mem_inter.mpr ⟨by rw [hrep₁]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hQbPb hb_in_Qb⟩⟩⟩
        have hconnX_π := connectedOn_predPtn_of_used_cross h0 hX heX hcross_e
        exact ⟨π.deleteEdge e₁, Or.inl (sigLt_deleteEdge_of_cross he₁ (hi_s₀.trans hs₀_le) hj_w
          h0 hX heX hcross_e hprev_i (hconn_same X hconnX_π))⟩
  · -- Case 1: `ptnLim H π` is NOT `π`-skeletal!
    obtain ⟨s₀, hs₀_le, hs₀_lim, hs₀_stop, hs₀_prev, γ, e, hγ, hlead, hwr⟩ :=
      exists_stop_of_not_isSkeletal H π hsk
    obtain ⟨e_sub, he_val, he_γused, he_exp_eq⟩ := hlead
    by_cases he_used : π.used e
    · -- Subcase 1.2: `e` is used by `π`, weakly redundant at `Q := ptnLim H π`, hence NOT a `Q`-bridge!
      let Q := ptnLim H π
      have hnc_e : ¬ Crosses Q (π.rep e) := by
        intro hc
        apply e_sub.2
        have hc' : Crosses (ptnLim H π) (π.rep e) := hc
        simp only [Quasigraph.used, Quasigraph.contract, he_val, hc', ↓reduceIte]
        have h2 := (crosses_iff_two_le_card_imageParts (ptnLim H π) (π.rep e)).mp hc'
        exact Finset.card_pos.mp (by omega)
      have hsubX : ∃ X ∈ Q.parts, π.rep e ⊆ X := by
        rcases (not_crosses_iff_exists_part_subset Q (π.rep e)).mp hnc_e with hemp | hex
        · exact absurd hemp he_used.ne_empty
        · exact hex
      obtain ⟨X, hX, heX⟩ := hsubX
      have hcross_e : Crosses Q (H.verts e) := he_val ▸ e_sub.1.2
      have hnotBridge : ¬ IsBridge H π Q e := by
        rcases hwr with hred | ⟨_, _, hnb⟩
        · exact absurd he_used hred.2.1
        · exact hnb
      -- `|H.verts e ∩ X| = 2` since `π.rep e ⊆ H.verts e ∩ X` has size 2 and `e` crosses `Q` (so `|e ∩ X| < |e| ≤ 3`).
      have hcard2 : (H.verts e ∩ X).card = 2 := by
        have hge2 : 2 ≤ (H.verts e ∩ X).card := by
          rw [← (π.used_iff_card_eq_two e).mp he_used]
          exact Finset.card_le_card (Finset.subset_inter (π.rep_sub e) heX)
        obtain ⟨B₁, hB₁, B₂, hB₂, hBne, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := hcross_e
        simp only [Finset.mem_inter] at hw₁ hw₂
        have hex_out : ∃ w ∈ H.verts e, w ∉ X := by
          by_cases h1 : B₁ = X
          · exact ⟨w₂, hw₂.1, fun hwX => hBne (h1.trans (Q.eq_of_mem_parts hX hB₂ hwX hw₂.2))⟩
          · exact ⟨w₁, hw₁.1, fun hwX => h1 (Q.eq_of_mem_parts hB₁ hX hw₁.2 hwX)⟩
        obtain ⟨w, hwe, hwX⟩ := hex_out
        have hss : H.verts e ∩ X ⊂ H.verts e := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨Finset.inter_subset_left, fun h => hwX (Finset.mem_inter.mp (h.symm ▸ hwe)).2⟩
        have hlt := Finset.card_lt_card hss
        have hle3 := H.card_verts_le_three e
        omega
      have hconnX : ConnectedOn (π.deleteEdge e) X := by
        by_contra hnot
        exact hnotBridge ⟨X, hX, hcard2, he_used, heX, hnot⟩
      -- Show that if `PrefixEq H π (π - e) (ptnIdx V s₀ (rowWidth V))`, then `decisive (π - e) s₀ = .stop`
      -- because `e` becomes REDUNDANT for `π - e` at `Q` and remains a leading edge of `γ`!
      refine ⟨π.deleteEdge e, better_deleteEdge_of_lim he_used hX heX hconnX hs₀_le hs₀_lim
        (Or.inr hs₀_stop) hs₀_prev ?_⟩
      intro heq_inf
      set σ := π.deleteEdge e
      have hS_eq : ptnInf H π s₀ = ptnInf H σ s₀ :=
        (entryEq_ptnIdx H π σ s₀ (rowWidth V) le_rfl).mp (heq_inf _ le_rfl)
      have hcon_eq : σ.contract Q = π.contract Q := contract_deleteEdge_eq π Q hnc_e
      have hexp_eq := exposureCodeTable_eq_of_prefixEq heq_inf
      have hQσ : ptnInf H σ s₀ = Q := hS_eq.symm.trans hs₀_lim
      -- Show `IsRedundant H σ Q e`:
      have hred_σ : IsRedundant H σ Q e := by
        refine ⟨hcross_e, by simp [σ, Quasigraph.used], ?_⟩
        rintro ⟨Y, hY, hcardY, _, hnotAntiY⟩
        apply hnotAntiY
        by_cases hYX : Y = X
        · subst hYX
          exact anticonnectedOn_deleteEdge_of_used_in_part hcard2 he_used heX (ptnLim_isSolid H π Y hY).2
        · -- Since `|e ∩ X| = 2` and `Y ≠ X`, `|e ∩ Y| ≤ 1`, contradicting `hcardY : |e ∩ Y| = 2`!
          have hdisj : Disjoint (H.verts e ∩ X) (H.verts e ∩ Y) :=
            (Q.disjoint hX hY (Ne.symm hYX)).mono Finset.inter_subset_right
              Finset.inter_subset_right
          have h4 : 4 ≤ (H.verts e).card := by
            calc 4 = (H.verts e ∩ X).card + (H.verts e ∩ Y).card := by rw [hcard2, hcardY]
              _ = ((H.verts e ∩ X) ∪ (H.verts e ∩ Y)).card := (Finset.card_union_of_disjoint hdisj).symm
              _ ≤ (H.verts e).card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
                  Finset.inter_subset_left)
          have h3 := H.card_verts_le_three e
          omega
      have hL_eq : leadingEdgesTable H σ (buildPlanePrefix H σ s₀).p0 Q =
          leadingEdgesTable H π (buildPlanePrefix H π s₀).p0 Q :=
        leadingEdgesTable_congr hcon_eq hexp_eq
      have he_in_Lπ : e ∈ leadingEdgesTable H π (buildPlanePrefix H π s₀).p0 Q := by
        classical
        dsimp only [leadingEdgesTable]
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, γ, hγ, e_sub, he_val, he_γused, he_exp_eq⟩
      have he_in_Lσ : e ∈ leadingEdgesTable H σ (buildPlanePrefix H σ s₀).p0 Q := by
        rw [hL_eq]; exact he_in_Lπ
      have hnotAcyc_σ : ¬ (σ.contract Q).complement.IsHyperAcyclic := by
        rw [hcon_eq]; exact fun ha => ha ⟨γ, hγ⟩
      rw [hs₀_stop, decisive_eq_computeDecisive H σ s₀]
      simp only [computeDecisive]
      have hPσ : rowInf H σ ((buildPlanePrefix H σ s₀).p0 ⟨s₀, Nat.lt_succ_self s₀⟩) = Q := hQσ
      rw [hPσ]
      have h2σ : ∃ f ∈ leadingEdgesTable H σ (buildPlanePrefix H σ s₀).p0 Q,
          IsWeaklyRedundant H σ Q f := ⟨e, he_in_Lσ, Or.inl hred_σ⟩
      simp only [hnotAcyc_σ, h2σ, ↓reduceIte]
      exact le_rfl
    · -- Subcase 1.1: `e` is NOT used by `π`, so `e` is REDUNDANT at `Q := ptnLim H π`!
      let Q := ptnLim H π
      have hred : IsRedundant H π Q e := by
        rcases hwr with hr | ⟨_, hu, _⟩
        · exact hr
        · exact absurd hu he_used
      -- Extract the two classes `Q₁ ≠ Q₂` in `γ.rep e_sub`:
      have h2γ := (γ.used_iff_card_eq_two e_sub).mp he_γused
      obtain ⟨Q₁, Q₂, hQne, hrepγ⟩ := Finset.card_eq_two.mp h2γ
      have hQ₁_mem : Q₁ ∈ γ.rep e_sub := by rw [hrepγ]; exact Finset.mem_insert_self _ _
      have hQ₂_mem : Q₂ ∈ γ.rep e_sub := by rw [hrepγ]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      -- Extract `u ∈ H.verts e ∩ Q₁.1` and `v ∈ H.verts e ∩ Q₂.1`:
      have hQ₁_inter : (H.verts e ∩ Q₁.1).Nonempty := by
        have hm := γ.rep_sub e_sub hQ₁_mem
        simp only [Quasigraph.complement, Hypergraph3.contract, imageParts,
          Finset.mem_filter, Finset.mem_attach, true_and, he_val] at hm
        exact hm
      have hQ₂_inter : (H.verts e ∩ Q₂.1).Nonempty := by
        have hm := γ.rep_sub e_sub hQ₂_mem
        simp only [Quasigraph.complement, Hypergraph3.contract, imageParts,
          Finset.mem_filter, Finset.mem_attach, true_and, he_val] at hm
        exact hm
      obtain ⟨u, hu⟩ := hQ₁_inter
      obtain ⟨v, hv⟩ := hQ₂_inter
      simp only [Finset.mem_inter] at hu hv
      have huv : u ≠ v := fun h =>
        hQne (Subtype.ext (Q.eq_of_mem_parts Q₁.2 Q₂.2 hu.2 (h ▸ hv.2)))
      -- Apply `exposure_spec` to `Q₁.1` and `Q₂.1` at row `s₀`!
      have hQ₁s₀ : Q₁.1 ∈ (ptnInf H π s₀).parts := hs₀_lim.symm ▸ Q₁.2
      have hQ₂s₀ : Q₂.1 ∈ (ptnInf H π s₀).parts := hs₀_lim.symm ▸ Q₂.2
      have hQne_val : Q₁.1 ≠ Q₂.1 := fun h => hQne (Subtype.ext h)
      obtain ⟨i, j, hi_s₀, hj_w, hcode_Q12, h0, hsep_Q12, ⟨X, hX, hQ₁X, hQ₂X⟩, hprev_i, hanti_pred⟩ :=
        exposure_spec H π hQ₁s₀ hQ₂s₀ hQne_val
      -- Show `edgeExposureCodeTable γ e_sub = pairCode V i j` (since `γ.rep e_sub = {Q₁, Q₂}`!).
      have hedge_code_e : edgeExposureCodeTable H π (buildPlanePrefix H π s₀).p0 Q γ e_sub =
          pairCode V i j := by
        have hsym_exp : exposureCodeTable H π (buildPlanePrefix H π s₀).p0 Q₂.1 Q₁.1 =
            exposureCodeTable H π (buildPlanePrefix H π s₀).p0 Q₁.1 Q₂.1 := by
          unfold exposureCodeTable
          congr 1; ext c
          constructor <;>
          · rintro ⟨s, r, hr, rfl, a, ha, b, hb, hne⟩
            exact ⟨s, r, hr, rfl, b, hb, a, ha, hne.symm⟩
        unfold edgeExposureCodeTable
        have hset : {c : ℕ | ∃ A ∈ γ.rep e_sub, ∃ B ∈ γ.rep e_sub, A ≠ B ∧
            c = exposureCodeTable H π (buildPlanePrefix H π s₀).p0 A.1 B.1} = {pairCode V i j} := by
          ext c
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hrepγ, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨A, rfl | rfl, B, rfl | rfl, hne, rfl⟩
            · exact absurd rfl hne
            · exact hcode_Q12.symm
            · exact hsym_exp.trans hcode_Q12.symm
            · exact absurd rfl hne
          · rintro rfl
            exact ⟨Q₁, Or.inl rfl, Q₂, Or.inr rfl, hQne, hcode_Q12⟩
        rw [hset, csInf_singleton]
      -- Show `(ptn H π i j).part u ≠ (ptn H π i j).part v`:
      have hsep_uv : (ptn H π i j).part u ≠ (ptn H π i j).part v := by
        have hle_ij : Q ≤ ptn H π i j := by
          dsimp only [Q]
          rw [← hs₀_lim]
          rcases lt_or_eq_of_le hi_s₀ with hlt | rfl
          · exact ptn_antitone H π (Or.inl hlt)
          · exact ptn_antitone_j H π i hj_w
        obtain ⟨Pu, hPu, hQ₁Pu⟩ := hle_ij Q₁.2
        obtain ⟨Pv, hPv, hQ₂Pv⟩ := hle_ij Q₂.2
        rw [(ptn H π i j).part_eq_of_mem hPu (hQ₁Pu hu.2),
            (ptn H π i j).part_eq_of_mem hPv (hQ₂Pv hv.2)]
        intro hEq; subst hEq
        obtain ⟨x, hx, y, hy, hxy_ne⟩ := hsep_Q12
        rw [(ptn H π i j).part_eq_of_mem hPu (hQ₁Pu hx),
            (ptn H π i j).part_eq_of_mem hPu (hQ₂Pv hy)] at hxy_ne
        exact hxy_ne rfl
      -- Split on whether `(i, j) = (0, 1)` or not!
      by_cases hij01 : i = 0 ∧ j = 1
      · rcases hij01 with ⟨rfl, rfl⟩
        exact ⟨π.addEdge e u v hu.1 hv.1 huv,
          Or.inl (sigLt_addEdge_zero_one he_used hu.1 hv.1 huv hsep_uv)⟩
      · have hne01 : i ≠ 0 ∨ j ≠ 1 := by omega
        -- Check `j = 0 ∨ Odd j` (if `j > 0` even, `e` unused links two anticomponents of `X`, impossible!).
        have hj_par : j = 0 ∨ Odd j := by
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hj0, hnotodd⟩
          have hnotodd' : ¬ Odd j := Nat.not_odd_iff_even.mpr hnotodd
          have hj_pos : 1 ≤ j := by omega
          have hjeq : j = (j - 1) + 1 := by omega
          have hX_in_P : X ∈ (ptn H π i (j - 1)).parts := by simpa [predPtn, hj0] using hX
          set Pu := (ptn H π i j).part u
          set Pv := (ptn H π i j).part v
          have hpu_mem : Pu ∈ (ptn H π i j).parts :=
            (ptn H π i j).part_mem.mpr (Finset.mem_univ u)
          have hpv_mem : Pv ∈ (ptn H π i j).parts :=
            (ptn H π i j).part_mem.mpr (Finset.mem_univ v)
          have hu_p : u ∈ Pu := (ptn H π i j).mem_part_self.mpr (Finset.mem_univ u)
          have hv_p : v ∈ Pv := (ptn H π i j).mem_part_self.mpr (Finset.mem_univ v)
          rw [ptn_row_eq_rowStep, hjeq] at hpu_mem hpv_mem
          simp only [rowStep, hjeq ▸ hnotodd', ↓reduceIte] at hpu_mem hpv_mem
          rw [← ptn_row_eq_rowStep] at hpu_mem hpv_mem
          rw [Finpartition.mem_bind] at hpu_mem hpv_mem
          obtain ⟨Zu, hZu, hAu⟩ := hpu_mem
          obtain ⟨Zv, hZv, hAv⟩ := hpv_mem
          have hZuX : Zu = X := (ptn H π i (j - 1)).eq_of_mem_parts hZu hX_in_P
            ((anticomponentsOn H π Zu).le hAu hu_p) (hQ₁X hu.2)
          have hZvX : Zv = X := (ptn H π i (j - 1)).eq_of_mem_parts hZv hX_in_P
            ((anticomponentsOn H π Zv).le hAv hv_p) (hQ₂X hv.2)
          subst Zu; subst Zv
          exact not_link_of_ne_anticomponentsOn H π hAu hAv hsep_uv e
            ⟨u, Finset.mem_inter.mpr ⟨hu.1, hu_p⟩⟩
            ⟨v, Finset.mem_inter.mpr ⟨hv.1, hv_p⟩⟩
            (Or.inl (by simp [(π.not_used_iff_eq_empty e).mp he_used]))
        have hantiX : AnticonnectedOn H π X := hanti_pred hne01 hj_par X hX
        -- Show every active class `A` of `γ` satisfies `A.1 ⊆ X`!
        have hγX : ∀ f, γ.used f → ∀ A ∈ γ.rep f, A.1 ⊆ X := by
          have hle_pred : Q ≤ predPtn H π i j := by
            dsimp only [Q]
            rw [← hs₀_lim]
            unfold predPtn
            split_ifs with hj0
            · subst hj0
              have hi_pos : 1 ≤ i := by rcases h0 with h | h; omega; exact absurd rfl h
              exact ptn_antitone H π (Or.inl (by omega))
            · rcases lt_or_eq_of_le hi_s₀ with hlt | rfl
              · exact ptn_antitone H π (Or.inl hlt)
              · exact ptn_antitone_j H π i (by omega)
          -- Every edge `f` used by `γ` has `edgeExposureCode ≥ pairCode V i j`, so its two endpoints
          -- cannot be separated at `predPtn H π i j`, hence lie in the same class of `predPtn H π i j`!
          have hstep_same : ∀ {A B : {C : Finset V // C ∈ Q.parts}},
              (∃ f, γ.used f ∧ A ∈ γ.rep f ∧ B ∈ γ.rep f) →
              A.1 ⊆ X → B.1 ⊆ X := by
            rintro A B ⟨f, hf_used, hAf, hBf⟩ hAX
            by_cases hAB : A = B
            · exact hAB ▸ hAX
            · have hf_ge : pairCode V i j ≤
                  exposureCodeTable H π (buildPlanePrefix H π s₀).p0 A.1 B.1 := by
                calc pairCode V i j
                    = edgeExposureCodeTable H π (buildPlanePrefix H π s₀).p0 Q γ e_sub :=
                        hedge_code_e.symm
                  _ = cycleExposureCodeTable H π (buildPlanePrefix H π s₀).p0 Q γ := he_exp_eq
                  _ ≤ edgeExposureCodeTable H π (buildPlanePrefix H π s₀).p0 Q γ f :=
                        Nat.sInf_le ⟨f, hf_used, rfl⟩
                  _ ≤ exposureCodeTable H π (buildPlanePrefix H π s₀).p0 A.1 B.1 :=
                        Nat.sInf_le ⟨A, hAf, B, hBf, hAB, rfl⟩
              -- Since `A.1 ⊆ X` and `Q ≤ predPtn`, `B.1 ⊆ XB` for some `XB ∈ predPtn.parts`.
              -- If `XB ≠ X`, then `SeparatedAt predPtn A.1 B.1`, giving exposure `< pairCode V i j`!
              obtain ⟨XB, hXB, hBXB⟩ := hle_pred B.2
              have hXBeq : XB = X := by
                by_contra hneX
                obtain ⟨a', ha'⟩ := Q.nonempty_of_mem_parts A.2
                obtain ⟨b', hb'⟩ := Q.nonempty_of_mem_parts B.2
                have hsep_pred : SeparatedAt (predPtn H π i j) A.1 B.1 := by
                  refine ⟨a', ha', b', hb', ?_⟩
                  rw [(predPtn H π i j).part_eq_of_mem hX (hAX ha'),
                      (predPtn H π i j).part_eq_of_mem hXB (hBXB hb')]
                  exact Ne.symm hneX
                unfold predPtn at hsep_pred
                split_ifs at hsep_pred with hj0
                · subst hj0
                  have hi_pos : 1 ≤ i := by rcases h0 with h | h; omega; exact absurd rfl h
                  have hle_c : exposureCodeTable H π (buildPlanePrefix H π s₀).p0 A.1 B.1 ≤
                      pairCode V (i - 1) (rowWidth V) :=
                    Nat.sInf_le ⟨⟨i - 1, by omega⟩, rowWidth V, le_rfl, rfl,
                      by rw [tablePtn_eq_ptn]; exact hsep_pred⟩
                  have hlt_c : pairCode V (i - 1) (rowWidth V) < pairCode V i 0 :=
                (pairCode_lt_iff le_rfl (Nat.zero_le _)).mpr (Or.inl (show i - 1 < i by omega))
                  omega
                · have hle_c : exposureCodeTable H π (buildPlanePrefix H π s₀).p0 A.1 B.1 ≤
                      pairCode V i (j - 1) :=
                    Nat.sInf_le ⟨⟨i, by omega⟩, j - 1, by omega, rfl,
                      by rw [tablePtn_eq_ptn]; exact hsep_pred⟩
                  have hlt_c : pairCode V i (j - 1) < pairCode V i j :=
                (pairCode_lt_iff (by omega) hj_w).mpr (Or.inr ⟨rfl, by omega⟩)
                  omega
              exact hXBeq ▸ hBXB
          intro f hf_used A hAf
          have hchain := quasicycle_connected_active hγ he_γused hf_used hQ₁_mem hAf
          clear hAf
          induction hchain with
          | refl => exact hQ₁X
          | tail _ hs ih => exact hstep_same hs ih
        have hantiX_ρ : AnticonnectedOn H (π.addEdge e u v hu.1 hv.1 huv) X := by
          have := qc_addition (ptnLim_isSolid H π) hantiX hγ hγX he_γused
            (he_val.symm ▸ hred) hQ₁_mem hQ₂_mem hQne (he_val.symm ▸ hu.1) hu.2
            (he_val.symm ▸ hv.1) hv.2
          simpa [he_val] using this
        exact ⟨π.addEdge e u v hu.1 hv.1 huv,
          Or.inl (sigLt_addEdge he_used (hi_s₀.trans hs₀_le) hj_w h0 hX hu.1 hv.1 huv
            (hQ₁X hu.2) (hQ₂X hv.2) hsep_uv hprev_i hantiX_ρ)⟩

/-- **Corollary 8 (`cor:main`, Skeletal Lemma — Kaiser–Vrána 2020):**
Every finite `3`-hypergraph `H` admits an acyclic quasigraph `π` and a `π`-skeletal partition
`P` of `V` (without requiring any `LinearOrder` on `E` in the statement). -/
theorem exists_acyclic_skeletal {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (H : Hypergraph3 V E) :
    ∃ (π : Quasigraph H) (P : VPart V), π.IsAcyclic ∧ IsSkeletal H π P := by
  classical
  let : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  obtain ⟨π, hmax⟩ := exists_better_maximal H
  refine ⟨π, ptnLim H π, ?_, ?_⟩
  · by_contra hnotAcyc
    exact hmax (skeletal_enhancing π (Or.inr hnotAcyc))
  · by_contra hnotSk
    exact hmax (skeletal_enhancing π (Or.inl hnotSk))

end SkeletalTheorem

end KaiserVrana

