module

public import KaiserVrana.Defs
public import KaiserVrana.EssentialMultigraph

@[expose] public section

/-!
# Hamiltonicity and Hamilton-Connectedness of 5-Connected Line Graphs
(Kaiser–Vrána 2012, Theorem 1, Theorem 25, & Harary–Nash-Williams / Li–Lai–Zhan)

This module proves:
1. Translation of `IsKConnected G.lineGraph k` and `w ≤ G.lineGraph.minDegree` to
   `(ofSimpleGraph G).IsEssentiallyEdgeConnected k` and `(ofSimpleGraph G).MinEdgeWeightGe w`.
2. Hierholzer's algorithm (`exists_eulerian_closed_trail` and `exists_eulerian_open_trail`)
   for finite loopless multigraphs.
3. The trail-splicing lemma (`splice_trail_to_path`) constructing a Hamiltonian path in
   `G.lineGraph` from an `X`-join avoiding the two terminal edges.
4. **`kaiser_vrana_hamilton_connected_line_graph`:** Every `5`-connected line graph
   `G.lineGraph` of a finite simple graph `G` with `6 ≤ G.lineGraph.minDegree` is
   Hamilton-connected (for all finite simple graphs, with no `δ(G) ≥ 3` restriction).
5. **`thomassen_line_graph_conjecture_five_connected_minDegree_six`:** The verbatim
   `formal-conjectures` target theorem.
-/

namespace KaiserVrana

open scoped Classical

/-! ### Part 1: Line Graph ↔ Essential Edge-Connectivity & Edge Weight -/

section LineGraphTranslation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edge weight in `ofSimpleGraph G` equals vertex degree in `G.lineGraph`. -/
theorem ofSimpleGraph_edgeWeight_eq_lineGraph_degree (e : G.edgeSet) :
    (ofSimpleGraph G).edgeWeight e = G.lineGraph.degree e := by
  rw [edgeWeight_eq_card, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext f
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.lineGraph_adj_iff_exists]
  simp only [Finset.mem_univ, true_and, ofSimpleGraph]
  exact ⟨fun ⟨hne, w, hw1, hw2⟩ => ⟨hne.symm, w, hw1, hw2⟩,
    fun ⟨hne, w, hw1, hw2⟩ => ⟨hne.symm, w, hw1, hw2⟩⟩

/-- `w ≤ G.lineGraph.minDegree` implies `(ofSimpleGraph G).MinEdgeWeightGe w`. -/
theorem ofSimpleGraph_minEdgeWeightGe {w : ℕ} (h : w ≤ G.lineGraph.minDegree) :
    (ofSimpleGraph G).MinEdgeWeightGe w := fun e => by
  rw [ofSimpleGraph_edgeWeight_eq_lineGraph_degree G e]
  exact h.trans (G.lineGraph.minDegree_le_degree e)

/-- `IsKConnected G.lineGraph k` implies `(ofSimpleGraph G).IsEssentiallyEdgeConnected k`. -/
theorem ofSimpleGraph_isEssentiallyEdgeConnected {k : ℕ} (hK : G.lineGraph.IsKConnected k) :
    (ofSimpleGraph G).IsEssentiallyEdgeConnected k := by
  refine ⟨hK.1, fun A hind hout => ?_⟩
  by_contra hlt
  push Not at hlt
  let S : Finset G.edgeSet := (ofSimpleGraph G).cutEdges A
  have hConn : (G.lineGraph.induce ((S : Set G.edgeSet)ᶜ)).Connected := hK.2 S hlt
  obtain ⟨e_in, he_in⟩ := hind
  obtain ⟨e_out, he_out⟩ := hout
  have he_in_nS : e_in ∉ S := fun hS => by
    obtain ⟨a, b, hab, _, hb⟩ := mem_cutEdges.mp hS
    exact hb (mem_inducedEdges.mp he_in b (by rw [hab]; exact Sym2.mem_mk_right _ _))
  have he_out_nS : e_out ∉ S := fun hS => by
    obtain ⟨a, b, hab, ha, _⟩ := mem_cutEdges.mp hS
    exact mem_outsideEdges.mp he_out a (by rw [hab]; exact Sym2.mem_mk_left _ _) ha
  -- Any walk in `G.lineGraph - S` starting in `inducedEdges A` stays in `inducedEdges A`.
  let U : Set G.edgeSet := (S : Set G.edgeSet)ᶜ
  have hstay : ∀ {x y : U},
      (G.lineGraph.induce U).Walk x y →
      x.1 ∈ (ofSimpleGraph G).inducedEdges A →
      y.1 ∈ (ofSimpleGraph G).inducedEdges A := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons a b c hadj _ ih =>
      intro ha
      apply ih
      obtain ⟨_, w, hwa, hwb⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
      have hwA : w ∈ A := mem_inducedEdges.mp ha w hwa
      obtain ⟨z, hbz, _⟩ := exists_other_end (ofSimpleGraph_isLoopless G) hwb
      have hzA : z ∈ A := by
        by_contra hznA
        have hbS : b.1 ∈ S := mem_cutEdges.mpr ⟨w, z, hbz, hwA, hznA⟩
        exact b.2 hbS
      exact mem_inducedEdges.mpr fun t ht => by
        rw [show (ofSimpleGraph G).ends b.1 = s(w, z) from hbz, Sym2.mem_iff] at ht
        rcases ht with rfl | rfl; exact hwA; exact hzA
  obtain ⟨p⟩ := hConn ⟨e_in, he_in_nS⟩ ⟨e_out, he_out_nS⟩
  have he_out_in : e_out ∈ (ofSimpleGraph G).inducedEdges A := hstay p he_in
  obtain ⟨a, b, hab⟩ : ∃ a b, e_out.1 = s(a, b) := by
    induction e_out.1 using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
  have ha_mem : a ∈ (ofSimpleGraph G).ends e_out := by
    change a ∈ e_out.1; rw [hab]; exact Sym2.mem_mk_left _ _
  exact mem_outsideEdges.mp he_out a ha_mem (mem_inducedEdges.mp he_out_in a ha_mem)

/-- Under `MinEdgeWeightGe 6`, every edge of `ofSimpleGraph G` has an endpoint of degree `≥ 4`. -/
theorem edge_has_deg4_endpoint (hW6 : (ofSimpleGraph G).MinEdgeWeightGe 6) (e : G.edgeSet) :
    ∃ v : V, v ∈ e.1 ∧ 4 ≤ (ofSimpleGraph G).degree v := by
  obtain ⟨a, b, hab⟩ : ∃ a b, e.1 = s(a, b) := by
    induction e.1 using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
  have h8 := (degree_add_ge_of_weight6 (ofSimpleGraph_isLoopless G) hW6 hab).2
  by_cases ha : 4 ≤ (ofSimpleGraph G).degree a
  · exact ⟨a, by rw [hab]; exact Sym2.mem_mk_left _ _, ha⟩
  · exact ⟨b, by rw [hab]; exact Sym2.mem_mk_right _ _, by omega⟩

end LineGraphTranslation

/-! ### Part 2: Eulerian Closed & Open Trails (Hierholzer's Algorithm) -/

section EulerianTrails

variable {V E : Type*}

/-- An edge-simple trail in multigraph `M` from `u` to `v` using the distinct edges in `L`. -/
inductive IsMTrail (M : Multigraph V E) : V → V → List E → Prop
  | nil (u : V) : IsMTrail M u u []
  | cons {u w v : V} {e : E} {L : List E} :
      M.ends e = s(u, w) → e ∉ L → IsMTrail M w v L → IsMTrail M u v (e :: L)

/-- Vertex `x` is visited by trail `(u, L)`. -/
def Visits (M : Multigraph V E) (u : V) (L : List E) (x : V) : Prop :=
  x = u ∨ ∃ e ∈ L, x ∈ M.ends e

theorem IsMTrail.nodup {M : Multigraph V E} {u v : V} {L : List E}
    (h : IsMTrail M u v L) : L.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons _ hne _ ih => exact List.nodup_cons.mpr ⟨hne, ih⟩

theorem IsMTrail.toFinset_card {M : Multigraph V E} [DecidableEq E] {u v : V} {L : List E}
    (h : IsMTrail M u v L) : L.toFinset.card = L.length :=
  List.toFinset_card_of_nodup h.nodup

theorem IsMTrail.visits_end {M : Multigraph V E} {u v : V} {L : List E}
    (h : IsMTrail M u v L) : Visits M u L v := by
  induction h with
  | nil => exact Or.inl rfl
  | @cons a w b e L' he _ _ ih =>
    rcases ih with rfl | ⟨f, hf, hbf⟩
    · exact Or.inr ⟨e, List.mem_cons_self .., by rw [he]; exact Sym2.mem_mk_right _ _⟩
    · exact Or.inr ⟨f, List.mem_cons_of_mem _ hf, hbf⟩

theorem IsMTrail.append {M : Multigraph V E} {u w v : V} {L₁ L₂ : List E}
    (h₁ : IsMTrail M u w L₁) (h₂ : IsMTrail M w v L₂)
    (hdisj : ∀ e, e ∈ L₁ → e ∉ L₂) : IsMTrail M u v (L₁ ++ L₂) := by
  induction h₁ with
  | nil => exact h₂
  | @cons a b c e L' he hne _ ih =>
    refine IsMTrail.cons he ?_ (ih h₂ (fun f hf => hdisj f (List.mem_cons_of_mem _ hf)))
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hne h1
    · exact hdisj e (List.mem_cons_self ..) h2

theorem IsMTrail.reverse {M : Multigraph V E} {u v : V} {L : List E}
    (h : IsMTrail M u v L) : IsMTrail M v u L.reverse := by
  induction h with
  | nil u => exact IsMTrail.nil u
  | @cons a w b e L' he hne _ ih =>
    rw [List.reverse_cons]
    refine ih.append (IsMTrail.cons (he.trans Sym2.eq_swap) (List.not_mem_nil) (IsMTrail.nil a)) ?_
    intro f hf hmem
    rw [List.mem_singleton] at hmem; subst hmem
    exact hne (List.mem_reverse.mp hf)

/-- Split a trail `IsMTrail M u v L` at any visited vertex `x`. -/
theorem IsMTrail.split_at {M : Multigraph V E} {u v x : V} {L : List E}
    (h : IsMTrail M u v L) (hx : Visits M u L x) :
    ∃ L₁ L₂ : List E, L = L₁ ++ L₂ ∧ IsMTrail M u x L₁ ∧ IsMTrail M x v L₂ := by
  induction h with
  | nil a =>
    rcases hx with rfl | ⟨_, hmem, _⟩
    · exact ⟨[], [], rfl, IsMTrail.nil _, IsMTrail.nil _⟩
    · simp at hmem
  | @cons a w b e L' he hne ht ih =>
    rcases hx with rfl | ⟨f, hf, hxf⟩
    · exact ⟨[], e :: L', rfl, IsMTrail.nil _, IsMTrail.cons he hne ht⟩
    · rcases List.mem_cons.mp hf with hfe | hf'
      · subst f
        rw [he, Sym2.mem_iff] at hxf
        rcases hxf with rfl | rfl
        · exact ⟨[], e :: L', rfl, IsMTrail.nil _, IsMTrail.cons he hne ht⟩
        · exact ⟨[e], L', rfl, IsMTrail.cons he (List.not_mem_nil) (IsMTrail.nil _), ht⟩
      · obtain ⟨L₁, L₂, hEq, h1, h2⟩ := ih (Or.inr ⟨f, hf', hxf⟩)
        refine ⟨e :: L₁, L₂, by simp [hEq], IsMTrail.cons he ?_ h1, h2⟩
        intro hmem; exact hne (by rw [hEq]; exact List.mem_append_left _ hmem)

/-- Rotate a closed trail `IsMTrail M u u L` to start and end at any visited vertex `x`. -/
theorem IsMTrail.rotate_closed {M : Multigraph V E} {u x : V} {L : List E}
    (h : IsMTrail M u u L) (hx : Visits M u L x) :
    ∃ L₁ L₂ : List E, L = L₁ ++ L₂ ∧ IsMTrail M x x (L₂ ++ L₁) := by
  obtain ⟨L₁, L₂, hEq, h1, h2⟩ := h.split_at hx
  have hdisj : ∀ e, e ∈ L₂ → e ∉ L₁ := fun e he2 he1 => by
    have hnd : (L₁ ++ L₂).Nodup := hEq ▸ h.nodup
    exact (List.nodup_append.mp hnd).2.2 e he1 e he2 rfl
  exact ⟨L₁, L₂, hEq, h2.append h1 hdisj⟩

/-- Parity of vertex degrees in a trail `IsMTrail M u v L`. -/
theorem IsMTrail.subDegree_parity [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {M : Multigraph V E} (hL : M.IsLoopless) {u v : V} {L : List E}
    (h : IsMTrail M u v L) :
    ∀ x : V, Even (M.subDegree L.toFinset x) ↔
      (if u = v then True else (x ≠ u ∧ x ≠ v)) := by
  induction h with
  | nil a =>
    intro x
    simp [Multigraph.subDegree_eq_card_filter]
  | @cons a w b e L' he hne ht ih =>
    intro x
    have haw : a ≠ w := hL.ne_of_ends he
    have he_nin : e ∉ L'.toFinset := by simpa using hne
    have hdeg_step : M.subDegree (e :: L').toFinset x =
        M.subDegree L'.toFinset x + (if x = a ∨ x = w then 1 else 0) := by
      simp only [Multigraph.subDegree_eq_card_filter, List.toFinset_cons, Finset.filter_insert]
      have hm : (x ∈ M.ends e) ↔ (x = a ∨ x = w) := by rw [he, Sym2.mem_iff]
      by_cases hx : x = a ∨ x = w
      · simp only [hm.mpr hx, hx, ↓reduceIte,
          Finset.card_insert_of_notMem (fun hm' => he_nin (Finset.mem_filter.mp hm').1)]
      · simp only [mt hm.mp hx, hx, ↓reduceIte, add_zero]
    rw [hdeg_step, Nat.even_add, ih x]
    by_cases hwb : w = b <;> by_cases hab : a = b <;> by_cases hxa : x = a <;> by_cases hxw : x = w <;>
      by_cases hxb : x = b <;> simp_all [Nat.even_iff]

/-- Helper: in any loopless multigraph, if `F` has all even degrees and `e₀ ∈ F` is incident to
`v₀`, then there exists a nonempty closed trail in `F` starting and ending at `v₀`. -/
theorem exists_nonempty_closed_trail [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {M : Multigraph V E} (hL : M.IsLoopless) (F : Finset E)
    (hEven : ∀ x : V, Even (M.subDegree F x))
    {v₀ : V} (hpos : 0 < M.subDegree F v₀) :
    ∃ C : List E, C ≠ [] ∧ IsMTrail M v₀ v₀ C ∧ C.toFinset ⊆ F := by
  -- Extend a trail `T` from `v₀` to `u` inside `F` until `u = v₀` (with `T ≠ []`)!
  have hext : ∀ k : ℕ, ∀ (u : V) (T : List E),
      T ≠ [] → IsMTrail M v₀ u T → T.toFinset ⊆ F →
      F.card - T.length = k →
      ∃ C : List E, C ≠ [] ∧ IsMTrail M v₀ v₀ C ∧ C.toFinset ⊆ F := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u T hTne hT hTsub hk
      by_cases huv : u = v₀
      · subst huv; exact ⟨T, hTne, hT, hTsub⟩
      · -- Since `u ≠ v₀`, `Odd (M.subDegree T.toFinset u)`, while `Even (M.subDegree F u)`,
        -- so `F \ T.toFinset` has an edge incident to `u`!
        have hodd_T : Odd (M.subDegree T.toFinset u) := by
          rw [← Nat.not_even_iff_odd, hT.subDegree_parity hL u]
          simp [Ne.symm huv, huv]
        have hle_deg : M.subDegree T.toFinset u ≤ M.subDegree F u := by
          rw [Multigraph.subDegree_eq_card_filter, Multigraph.subDegree_eq_card_filter]
          exact Finset.card_le_card (Finset.filter_subset_filter _ hTsub)
        have hlt_deg : M.subDegree T.toFinset u < M.subDegree F u := by
          obtain ⟨a, ha⟩ := hEven u; obtain ⟨b, hb⟩ := hodd_T; omega
        rw [Multigraph.subDegree_eq_card_filter, Multigraph.subDegree_eq_card_filter] at hlt_deg
        have hex_edge : ∃ e ∈ F.filter (fun e => u ∈ M.ends e),
            e ∉ T.toFinset.filter (fun e => u ∈ M.ends e) := by
          by_contra hall; push Not at hall
          have := Finset.card_le_card (show F.filter (fun e => u ∈ M.ends e) ⊆
              T.toFinset.filter (fun e => u ∈ M.ends e) from hall)
          omega
        obtain ⟨e, heF_f, heT_nf⟩ := hex_edge
        have heF : e ∈ F := (Finset.mem_filter.mp heF_f).1
        have hue : u ∈ M.ends e := (Finset.mem_filter.mp heF_f).2
        have he_nin_T : e ∉ T := fun hm => heT_nf (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm, hue⟩)
        obtain ⟨w, hew, _⟩ := exists_other_end hL hue
        let T' := T ++ [e]
        have hT' : IsMTrail M v₀ w T' :=
          hT.append (IsMTrail.cons hew List.not_mem_nil (IsMTrail.nil w))
            (fun f hf hm => by rw [List.mem_singleton] at hm; subst hm; exact he_nin_T hf)
        have hT'sub : T'.toFinset ⊆ F := fun f hf => by
          simp only [T', List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] at hf
          rcases hf with h1 | rfl; exact hTsub (List.mem_toFinset.mpr (List.mem_toFinset.mp h1)); exact heF
        have hlt_k : F.card - T'.length < k := by
          have hcard_T' : T'.length = T'.toFinset.card := hT'.toFinset_card.symm
          have hle_F : T'.toFinset.card ≤ F.card := Finset.card_le_card hT'sub
          have hlen_T' : T'.length = T.length + 1 := by simp [T']
          omega
        exact ih (F.card - T'.length) hlt_k w T' (by simp [T']) hT' hT'sub rfl
  -- Start with a single edge `e₀ ∈ F` incident to `v₀`!
  rw [Multigraph.subDegree_eq_card_filter] at hpos
  obtain ⟨e₀, he₀_f⟩ := Finset.card_pos.mp hpos
  have he₀F : e₀ ∈ F := (Finset.mem_filter.mp he₀_f).1
  have hv₀e : v₀ ∈ M.ends e₀ := (Finset.mem_filter.mp he₀_f).2
  obtain ⟨w₀, hw₀, _⟩ := exists_other_end hL hv₀e
  exact hext (F.card - 1) w₀ [e₀] (List.cons_ne_nil _ _)
    (IsMTrail.cons hw₀ List.not_mem_nil (IsMTrail.nil w₀))
    (by intro f hf; rw [List.mem_toFinset, List.mem_singleton] at hf; exact hf ▸ he₀F)
    (by simp)

/-- **Hierholzer's Theorem (Closed Eulerian Trail):**
Every finite connected loopless Eulerian subgraph `(S, F)` admits a closed trail starting and
ending at any `v₀ ∈ S` covering all edges of `F`. -/
theorem exists_eulerian_closed_trail [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {M : Multigraph V E} (hL : M.IsLoopless) {W S : Finset V} {F : Finset E}
    (hEul : M.IsConnectedEulerianSpanning W S F) {v₀ : V} (hv₀ : v₀ ∈ S) :
    ∃ L : List E, IsMTrail M v₀ v₀ L ∧ L.toFinset = F := by
  obtain ⟨_, _, hFsub, hConn, hOdd⟩ := hEul
  have hEven : ∀ x : V, Even (M.subDegree F x) := fun x => by
    rw [← Nat.not_odd_iff_even, hOdd x]; simp
  -- Choose a closed trail `L` in `F` at `v₀` of maximum length via induction on `F.card - L.length`!
  have hmax : ∀ k : ℕ, ∀ L : List E,
      IsMTrail M v₀ v₀ L → L.toFinset ⊆ F → F.card - L.length = k →
      ∃ L' : List E, IsMTrail M v₀ v₀ L' ∧ L'.toFinset = F := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro L hT hTsub hk
      by_cases hEq : L.toFinset = F
      · exact ⟨L, hT, hEq⟩
      · have hrem_ne : (F \ L.toFinset).Nonempty :=
          Finset.ne_empty_iff_nonempty.mp fun hemp =>
            hEq (Finset.Subset.antisymm hTsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
        -- Find an edge `e ∈ F \ L.toFinset` sharing a vertex `x` with `Visits M v₀ L x`!
        have hex_attach : ∃ x : V, Visits M v₀ L x ∧ 0 < M.subDegree (F \ L.toFinset) x := by
          obtain ⟨e₀, he₀_sd⟩ := hrem_ne
          have he₀F : e₀ ∈ F := (Finset.mem_sdiff.mp he₀_sd).1
          obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ ∈ M.ends e₀ := by
            induction M.ends e₀ using Sym2.ind with | _ a _ => exact ⟨a, Sym2.mem_mk_left _ _⟩
          have hu₀S : u₀ ∈ S := hFsub e₀ he₀F u₀ hu₀
          have hp := hConn u₀ hu₀S v₀ hv₀
          -- Walk from `u₀` (which has an incident edge in `F \ L.toFinset`) to `v₀` (visited)
          -- and stop at the first visited vertex along the path.
          have hfind : ∀ a : V,
              Relation.ReflTransGen (fun x y : V => x ∈ S ∧ y ∈ S ∧ ∃ e ∈ F, M.ends e = s(x, y)) a v₀ →
              0 < M.subDegree (F \ L.toFinset) a →
              ∃ x : V, Visits M v₀ L x ∧ 0 < M.subDegree (F \ L.toFinset) x := by
            intro a hpath
            induction hpath using Relation.ReflTransGen.head_induction_on with
            | refl => intro hpos; exact ⟨v₀, Or.inl rfl, hpos⟩
            | @head a b hab _ ihp =>
              intro hpos_a
              by_cases hva : Visits M v₀ L a
              · exact ⟨a, hva, hpos_a⟩
              · obtain ⟨e, heF, haeb⟩ := hab.2.2
                have he_nin_L : e ∉ L.toFinset := fun hm =>
                  hva (Or.inr ⟨e, List.mem_toFinset.mp hm, by rw [haeb]; exact Sym2.mem_mk_left _ _⟩)
                have hpos_b : 0 < M.subDegree (F \ L.toFinset) b := by
                  rw [Multigraph.subDegree_eq_card_filter]
                  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨heF, he_nin_L⟩, by rw [haeb]; exact Sym2.mem_mk_right _ _⟩⟩
                exact ihp hpos_b
          exact hfind u₀ hp (by
            rw [Multigraph.subDegree_eq_card_filter]
            exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀_sd, hu₀⟩⟩)
        obtain ⟨x, hx_vis, hx_pos⟩ := hex_attach
        have hEven_rem : ∀ y : V, Even (M.subDegree (F \ L.toFinset) y) := by
          intro y
          have hadd : M.subDegree F y = M.subDegree (F \ L.toFinset) y + M.subDegree L.toFinset y := by
            simp only [Multigraph.subDegree_eq_card_filter]
            rw [← Finset.card_union_of_disjoint (Finset.sdiff_disjoint.mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              ← Finset.filter_union, Finset.sdiff_union_of_subset hTsub]
          have hEL : Even (M.subDegree L.toFinset y) := by rw [hT.subDegree_parity hL y]; simp
          have hEF := hEven y
          obtain ⟨a, ha⟩ := hEF; obtain ⟨b, hb⟩ := hEL
          exact ⟨a - b, by omega⟩
        obtain ⟨C, hCne, hC, hCsub⟩ := exists_nonempty_closed_trail hL (F \ L.toFinset) hEven_rem hx_pos
        obtain ⟨L₁, L₂, hLEq, h1, h2⟩ := hT.split_at hx_vis
        have hdisj_LC : ∀ e, e ∈ L → e ∉ C := fun e heL heC =>
          (Finset.mem_sdiff.mp (hCsub (List.mem_toFinset.mpr heC))).2 (List.mem_toFinset.mpr heL)
        have hdisj_12 : ∀ e, e ∈ L₁ → e ∉ L₂ := fun e he1 he2 =>
          (List.nodup_append.mp (hLEq ▸ hT.nodup)).2.2 e he1 e he2 rfl
        let L_new := L₁ ++ (C ++ L₂)
        have hCL2 : IsMTrail M x v₀ (C ++ L₂) :=
          hC.append h2 (fun e heC he2 => hdisj_LC e (by rw [hLEq]; exact List.mem_append_right _ he2) heC)
        have hL_new : IsMTrail M v₀ v₀ L_new :=
          h1.append hCL2 (fun e he1 heCL2 => by
            rcases List.mem_append.mp heCL2 with heC | he2
            · exact hdisj_LC e (by rw [hLEq]; exact List.mem_append_left _ he1) heC
            · exact hdisj_12 e he1 he2)
        have hL_new_sub : L_new.toFinset ⊆ F := fun e he => by
          rw [List.mem_toFinset] at he
          rcases List.mem_append.mp he with he1 | heCL2
          · exact hTsub (List.mem_toFinset.mpr (by rw [hLEq]; exact List.mem_append_left _ he1))
          · rcases List.mem_append.mp heCL2 with heC | he2
            · exact (Finset.mem_sdiff.mp (hCsub (List.mem_toFinset.mpr heC))).1
            · exact hTsub (List.mem_toFinset.mpr (by rw [hLEq]; exact List.mem_append_right _ he2))
        have hlt_k : F.card - L_new.length < k := by
          have hlen_new : L_new.length = L.length + C.length := by
            have := congrArg List.length hLEq; simp only [L_new, List.length_append] at this ⊢; omega
          have hCpos : 0 < C.length := List.length_pos_iff.mpr hCne
          have hle_F : L_new.length ≤ F.card := hL_new.toFinset_card ▸ Finset.card_le_card hL_new_sub
          omega
        exact ih (F.card - L_new.length) hlt_k L_new hL_new hL_new_sub rfl
  exact hmax F.card [] (IsMTrail.nil v₀) (Finset.empty_subset _) (by simp)

/-- **Open Eulerian Trail:** Every connected `{u, v}`-join (`u ≠ v`) admits an open trail from
`u` to `v` covering all edges of `F`. -/
theorem exists_eulerian_open_trail [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {M : Multigraph V E} (hL : M.IsLoopless) {u v : V} (huv : u ≠ v)
    {W S : Finset V} {F : Finset E}
    (hJoin : M.IsConnectedXJoin {u, v} W S F) :
    ∃ L : List E, IsMTrail M u v L ∧ L.toFinset = F := by
  obtain ⟨hWS, hSne, hFsub, hConn, hDeg⟩ := hJoin
  -- Need `u, v ∈ S`:
  have hu_odd : Odd (M.subDegree F u) := (hDeg u).mpr (Finset.mem_insert_self _ _)
  have hv_odd : Odd (M.subDegree F v) := (hDeg v).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have huS : u ∈ S := by
    have hpos : 0 < M.subDegree F u := by obtain ⟨k, hk⟩ := hu_odd; omega
    rw [Multigraph.subDegree_eq_card_filter] at hpos
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact hFsub e (Finset.mem_filter.mp he).1 u (Finset.mem_filter.mp he).2
  have hvS : v ∈ S := by
    have hpos : 0 < M.subDegree F v := by obtain ⟨k, hk⟩ := hv_odd; omega
    rw [Multigraph.subDegree_eq_card_filter] at hpos
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact hFsub e (Finset.mem_filter.mp he).1 v (Finset.mem_filter.mp he).2
  -- Add a single synthetic edge `e_tmp = Sum.inr PUnit.unit` between `u` and `v`!
  let M' : Multigraph V (E ⊕ PUnit.{1}) :=
    { ends := fun ed => match ed with | Sum.inl e => M.ends e | Sum.inr _ => s(u, v) }
  have hL' : M'.IsLoopless := fun ed => by
    cases ed with
    | inl e => exact hL e
    | inr _ => exact Sym2.mk_isDiag_iff.not.mpr huv
  let e_tmp : E ⊕ PUnit.{1} := Sum.inr PUnit.unit
  let embL : E ↪ E ⊕ PUnit.{1} := ⟨Sum.inl, Sum.inl_injective⟩
  let F' : Finset (E ⊕ PUnit.{1}) := insert e_tmp (F.map embL)
  have hEul' : M'.IsConnectedEulerianSpanning W S F' := by
    refine ⟨hWS, hSne, ?_, ?_, ?_⟩
    · intro ed hed x hx
      rcases Finset.mem_insert.mp hed with rfl | hm
      · simp only [M', e_tmp, Sym2.mem_iff] at hx; rcases hx with rfl | rfl; exact huS; exact hvS
      · obtain ⟨e, heF, rfl⟩ := Finset.mem_map.mp hm; exact hFsub e heF x hx
    · intro a ha b hb
      have hp := hConn a ha b hb
      clear hb
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        obtain ⟨e, heF, hend⟩ := hs.2.2
        exact ih.tail ⟨hs.1, hs.2.1, Sum.inl e, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e, heF, rfl⟩), hend⟩
    · intro x
      rw [show (x ∈ (∅ : Finset V)) ↔ False from by simp, iff_false, Nat.not_odd_iff_even]
      have hdeg_add : M'.subDegree F' x = M.subDegree F x + (if x = u ∨ x = v then 1 else 0) := by
        rw [Multigraph.subDegree_eq_card_filter, Multigraph.subDegree_eq_card_filter]
        simp only [F', Finset.filter_insert]
        have hmap_card : ((F.map embL).filter fun ed => x ∈ M'.ends ed).card = (F.filter fun e => x ∈ M.ends e).card := by
          rw [Finset.filter_map, Finset.card_map]; rfl
        have hnin : e_tmp ∉ (F.map embL).filter fun ed => x ∈ M'.ends ed := by
          intro h; obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp h).1; exact Sum.inl_ne_inr hEq
        have hm : (x ∈ M'.ends e_tmp) ↔ (x = u ∨ x = v) := by simp [M', e_tmp, Sym2.mem_iff]
        by_cases hx : x = u ∨ x = v
        · rw [ite_eq_left (hm.mpr hx), ite_eq_left hx, Finset.card_insert_of_notMem hnin, hmap_card]
        · rw [ite_eq_right (mt hm.mp hx), ite_eq_right hx, hmap_card, add_zero]
      rw [hdeg_add]
      by_cases hx : x = u ∨ x = v
      · simp only [hx, ↓reduceIte]
        have hodd : Odd (M.subDegree F x) := (hDeg x).mpr (by simp [hx])
        obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
      · simp only [hx, ↓reduceIte, add_zero]
        rw [← Nat.not_odd_iff_even, hDeg x]; simp [hx]
  obtain ⟨L', hL'_tr, hL'_eq⟩ := exists_eulerian_closed_trail hL' hEul' huS
  have htmp_in : e_tmp ∈ L' := List.mem_toFinset.mp (by rw [hL'_eq]; exact Finset.mem_insert_self _ _)
  -- Split `L'` right BEFORE `e_tmp` (wait: split using `IsMTrail.split_at` on `e_tmp` directly)!
  have hsplit_edge : ∀ {a b : V} {T : List (E ⊕ PUnit.{1})},
      IsMTrail M' a b T → e_tmp ∈ T →
      ∃ T₁ T₂ : List (E ⊕ PUnit.{1}),
        (T = T₁ ++ (e_tmp :: T₂) ∧ IsMTrail M' a u T₁ ∧ IsMTrail M' v b T₂) ∨
        (T = T₁ ++ (e_tmp :: T₂) ∧ IsMTrail M' a v T₁ ∧ IsMTrail M' u b T₂) := by
    intro a b T hT hmem
    induction hT with
    | nil => simp at hmem
    | @cons x y z ed R hed hne hR ih =>
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hxy : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := Sym2.eq_iff.mp hed.symm
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨[], R, Or.inl ⟨rfl, IsMTrail.nil _, hR⟩⟩
        · exact ⟨[], R, Or.inr ⟨rfl, IsMTrail.nil _, hR⟩⟩
      · obtain ⟨T₁, T₂, hcase⟩ := ih hmem'
        rcases hcase with ⟨hEq, h1, h2⟩ | ⟨hEq, h1, h2⟩
        · exact ⟨ed :: T₁, T₂, Or.inl ⟨by simp [hEq],
            IsMTrail.cons hed (fun h => hne (by rw [hEq]; exact List.mem_append_left _ h)) h1, h2⟩⟩
        · exact ⟨ed :: T₁, T₂, Or.inr ⟨by simp [hEq],
            IsMTrail.cons hed (fun h => hne (by rw [hEq]; exact List.mem_append_left _ h)) h1, h2⟩⟩
  have hrejoin : ∀ {T : List (E ⊕ PUnit.{1})},
      IsMTrail M' u v T → e_tmp ∉ T → T.toFinset = F.map embL →
      ∃ L : List E, IsMTrail M u v L ∧ L.toFinset = F := by
    intro T hT hnin hTeq
    have hlift : ∀ {a b : V} {R : List (E ⊕ PUnit.{1})},
        IsMTrail M' a b R → e_tmp ∉ R →
        ∃ L : List E, IsMTrail M a b L ∧ L.map Sum.inl = R := by
      intro a b R hR
      induction hR with
      | nil x => intro _; exact ⟨[], IsMTrail.nil x, rfl⟩
      | @cons x y z ed R' hed hne _ ih =>
        intro hnin'
        cases ed with
        | inr _ => exact absurd (List.mem_cons_self ..) hnin'
        | inl e =>
          obtain ⟨L', hL', hmap⟩ := ih (fun h => hnin' (List.mem_cons_of_mem _ h))
          exact ⟨e :: L', IsMTrail.cons hed (fun hm => hne (hmap ▸ List.mem_map_of_mem hm)) hL', by simp [hmap]⟩
    obtain ⟨L, hL_tr, hmap⟩ := hlift hT hnin
    refine ⟨L, hL_tr, ?_⟩
    ext e
    have hm : Sum.inl e ∈ T.toFinset ↔ Sum.inl e ∈ F.map embL := by rw [hTeq]
    simp only [List.mem_toFinset, ← hmap, List.mem_map, Sum.inl.injEq, exists_eq_right,
      Finset.mem_map, embL, Function.Embedding.coeFn_mk] at hm
    simpa [List.mem_toFinset] using hm
  obtain ⟨T₁, T₂, hcase⟩ := hsplit_edge hL'_tr htmp_in
  have hnd : (T₁ ++ (e_tmp :: T₂)).Nodup := by
    rcases hcase with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ <;> exact hEq ▸ hL'_tr.nodup
  have hdisj_21 : ∀ ed, ed ∈ T₂ → ed ∉ T₁ := fun ed h2 h1 =>
    (List.nodup_append.mp hnd).2.2 ed h1 ed (List.mem_cons_of_mem _ h2) rfl
  have hnin_21 : e_tmp ∉ T₂ ++ T₁ := fun hm => by
    rcases List.mem_append.mp hm with h2 | h1
    · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 h2
    · exact (List.nodup_append.mp hnd).2.2 e_tmp h1 e_tmp (List.mem_cons_self ..) rfl
  have hset_21 : (T₂ ++ T₁).toFinset = F.map embL := by
    have hEq_set : L'.toFinset = insert e_tmp (T₂ ++ T₁).toFinset := by
      ext ed
      rcases hcase with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ <;>
      · simp only [hEq, List.toFinset_append, List.toFinset_cons, Finset.mem_union,
          Finset.mem_insert]; tauto
    rw [hL'_eq] at hEq_set
    have hnin_F : e_tmp ∉ F.map embL := by
      intro h; obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h; exact Sum.inl_ne_inr heq
    have := congrArg (fun s => s.erase e_tmp) hEq_set
    have hnin_21_s : e_tmp ∉ (T₂ ++ T₁).toFinset := by simpa using hnin_21
    dsimp only [F'] at this
    rw [Finset.erase_insert hnin_F, Finset.erase_insert hnin_21_s] at this
    exact this.symm
  rcases hcase with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · exact hrejoin (h2.append h1 hdisj_21).reverse (by rwa [List.mem_reverse])
      (by rw [List.toFinset_reverse]; exact hset_21)
  · exact hrejoin (h2.append h1 hdisj_21) hnin_21 hset_21

end EulerianTrails

/-! ### Part 3: Trail Splicing & Main Line-Graph Theorems -/

section MainLineGraph

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Helper: chain a list of distinct vertices that all share a common endpoint `u` in `G` into
a path in `G.lineGraph` from `e_start` to `e_end`. -/
private theorem clique_star_path (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) {e_start e_end : G.edgeSet} (hstart : u ∈ e_start.1) (hend : u ∈ e_end.1)
    (hne_se : e_start ≠ e_end) (R : List G.edgeSet)
    (hR_nd : R.Nodup) (hR_u : ∀ f ∈ R, u ∈ f.1)
    (hR_s : e_start ∉ R) (hR_e : e_end ∉ R) :
    ∃ p : G.lineGraph.Walk e_start e_end, p.IsPath ∧
      ∀ f : G.edgeSet, f ∈ p.support ↔ f = e_start ∨ f = e_end ∨ f ∈ R := by
  induction R generalizing e_start with
  | nil =>
    have hadj : G.lineGraph.Adj e_start e_end :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne_se, u, hstart, hend⟩
    refine ⟨.cons hadj .nil, ?_, ?_⟩
    · exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne_se])
    · intro f; simp
  | cons a rest ih =>
    have ha_u : u ∈ a.1 := hR_u a (List.mem_cons_self ..)
    have hne_sa : e_start ≠ a := fun h => hR_s (h ▸ List.mem_cons_self ..)
    have hne_ae : a ≠ e_end := fun h => hR_e (h ▸ List.mem_cons_self ..)
    have hadj : G.lineGraph.Adj e_start a :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne_sa, u, hstart, ha_u⟩
    obtain ⟨p', hp', hsupp⟩ := ih ha_u hne_ae (List.nodup_cons.mp hR_nd).2
      (fun f hf => hR_u f (List.mem_cons_of_mem _ hf))
      (List.nodup_cons.mp hR_nd).1
      (fun h => hR_e (List.mem_cons_of_mem _ h))
    have hnin_s : e_start ∉ p'.support := by
      rw [hsupp]; rintro (rfl | rfl | hm)
      · exact hne_sa rfl
      · exact hne_se rfl
      · exact hR_s (List.mem_cons_of_mem _ hm)
    refine ⟨.cons hadj p', hp'.cons hnin_s, fun f => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, hsupp]
    tauto

omit [Fintype V] in
/-- **Trail Splicing Lemma:** Given an edge-simple trail `L` in `ofSimpleGraph G` from `u` to `v`,
remaining edges `R` disjoint from `L` each having an endpoint visited by `(u, L)`, and distinct
terminal edges `e_start ≠ e_end` outside `L ∪ R` incident to `u` and `v` respectively,
there exists a path in `G.lineGraph` from `e_start` to `e_end` whose support is exactly
`{e_start, e_end} ∪ L.toFinset ∪ R`. -/
theorem splice_trail_to_path (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {u v : V} (L : List G.edgeSet),
      IsMTrail (ofSimpleGraph G) u v L →
      ∀ (R : Finset G.edgeSet),
        Disjoint L.toFinset R →
        (∀ f ∈ R, ∃ x : V, x ∈ f.1 ∧ Visits (ofSimpleGraph G) u L x) →
        ∀ (e_start e_end : G.edgeSet),
          e_start ≠ e_end →
          u ∈ e_start.1 → v ∈ e_end.1 →
          e_start ∉ L → e_end ∉ L →
          e_start ∉ R → e_end ∉ R →
          ∃ p : G.lineGraph.Walk e_start e_end, p.IsPath ∧
            ∀ f : G.edgeSet, f ∈ p.support ↔ f = e_start ∨ f = e_end ∨ f ∈ L ∨ f ∈ R := by
  intro u v L hT
  induction hT with
  | nil u =>
    intro R _ hRvis e_start e_end hne hsu heu _ _ hrs hre
    have hRu : ∀ f ∈ R.toList, u ∈ f.1 := fun f hf => by
      obtain ⟨x, hxf, hxv⟩ := hRvis f (Finset.mem_toList.mp hf)
      rcases hxv with rfl | ⟨_, hm, _⟩
      · exact hxf
      · simp at hm
    obtain ⟨p, hp, hsupp⟩ := clique_star_path G u hsu heu hne R.toList R.nodup_toList hRu
      (by simpa using hrs) (by simpa using hre)
    exact ⟨p, hp, fun f => by simpa [Finset.mem_toList] using hsupp f⟩
  | @cons u w v e L' he hne_eL' hT' ih =>
    intro R hdisj hRvis e_start e_end hne_se hsu hve hse hve_L hrs hre
    let R_u : Finset G.edgeSet := R.filter fun f => u ∈ f.1
    let R' : Finset G.edgeSet := R \ R_u
    have hdisj' : Disjoint L'.toFinset R' := by
      rw [Finset.disjoint_left]; intro f hf1 hf2
      exact Finset.disjoint_left.mp hdisj
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hf1)))
        (Finset.mem_sdiff.mp hf2).1
    have hRvis' : ∀ f ∈ R', ∃ x : V, x ∈ f.1 ∧ Visits (ofSimpleGraph G) w L' x := by
      intro f hf
      have hfR : f ∈ R := (Finset.mem_sdiff.mp hf).1
      have hfu : u ∉ f.1 := fun hm => (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨hfR, hm⟩)
      obtain ⟨x, hxf, hxv⟩ := hRvis f hfR
      rcases hxv with rfl | ⟨g, hg, hxg⟩
      · exact absurd hxf hfu
      · rcases List.mem_cons.mp hg with rfl | hg'
        · rw [he, Sym2.mem_iff] at hxg
          rcases hxg with rfl | rfl
          · exact absurd hxf hfu
          · exact ⟨x, hxf, Or.inl rfl⟩
        · exact ⟨x, hxf, Or.inr ⟨g, hg', hxg⟩⟩
    have hne_ee : e ≠ e_end := fun h => hve_L (h ▸ List.mem_cons_self ..)
    have hne_se' : e_start ≠ e := fun h => hse (h ▸ List.mem_cons_self ..)
    have hwe : w ∈ e.1 := by change w ∈ (ofSimpleGraph G).ends e; rw [he]; exact Sym2.mem_mk_right _ _
    have hue : u ∈ e.1 := by change u ∈ (ofSimpleGraph G).ends e; rw [he]; exact Sym2.mem_mk_left _ _
    have he_nin_R' : e ∉ R' := fun h =>
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr (List.mem_cons_self ..)) (Finset.mem_sdiff.mp h).1
    have he_nin_Ru : e ∉ R_u := fun h =>
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr (List.mem_cons_self ..)) (Finset.mem_filter.mp h).1
    obtain ⟨p₂, hp₂, hsupp₂⟩ := ih R' hdisj' hRvis' e e_end hne_ee hwe hve hne_eL'
      (fun h => hve_L (List.mem_cons_of_mem _ h)) he_nin_R'
      (fun h => hre (Finset.mem_sdiff.mp h).1)
    obtain ⟨p₁, hp₁, hsupp₁⟩ := clique_star_path G u hsu hue hne_se' R_u.toList R_u.nodup_toList
      (fun f hf => (Finset.mem_filter.mp (Finset.mem_toList.mp hf)).2)
      (fun h => hrs (Finset.mem_filter.mp (Finset.mem_toList.mp h)).1)
      (by simpa using he_nin_Ru)
    refine ⟨p₁.append p₂, ?_, ?_⟩
    · cases p₂ with
      | nil => exact absurd rfl hne_ee
      | @cons _ b _ hadj p₂' =>
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
        have hnd2 := hp₂.support_nodup
        simp only [SimpleGraph.Walk.support_cons] at hnd2 ⊢
        rw [List.tail_cons, List.nodup_append]
        refine ⟨hp₁.support_nodup, (List.nodup_cons.mp hnd2).2, fun a ha c hc heq => ?_⟩
        subst heq
        have hb_ne_e : a ≠ e := fun h => (List.nodup_cons.mp hnd2).1 (h ▸ hc)
        have hb_in : a ∈ (SimpleGraph.Walk.cons hadj p₂').support := List.mem_cons_of_mem _ hc
        rw [hsupp₁] at ha
        rw [hsupp₂] at hb_in
        rcases ha with rfl | rfl | haRu
        · rcases hb_in with rfl | rfl | hL' | hR'
          · exact hne_se' rfl
          · exact hne_se rfl
          · exact hse (List.mem_cons_of_mem _ hL')
          · exact hrs (Finset.mem_sdiff.mp hR').1
        · exact hb_ne_e rfl
        · have haRu' : a ∈ R_u := Finset.mem_toList.mp haRu
          have haR : a ∈ R := (Finset.mem_filter.mp haRu').1
          rcases hb_in with rfl | rfl | hL' | hR'
          · exact he_nin_Ru haRu'
          · exact hre haR
          · exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hL')) haR
          · exact (Finset.mem_sdiff.mp hR').2 haRu'
    · intro f
      rw [SimpleGraph.Walk.support_append, List.mem_append]
      have hmem_iff : f ∈ p₁.support ∨ f ∈ p₂.support.tail ↔ f ∈ p₁.support ∨ f ∈ p₂.support := by
        have hstart : ∀ {s t : G.edgeSet} (q : G.lineGraph.Walk s t),
            f ∈ q.support → f = s ∨ f ∈ q.support.tail := by
          intro s t q; cases q with
          | nil => intro hf; exact Or.inl (by simpa using hf)
          | cons _ q' => intro hf; simpa using hf
        constructor
        · rintro (h | h); exact Or.inl h; exact Or.inr (List.mem_of_mem_tail h)
        · rintro (h | h); exact Or.inl h
          rcases hstart p₂ h with rfl | ht
          · exact Or.inl ((hsupp₁ f).mpr (Or.inr (Or.inl rfl)))
          · exact Or.inr ht
      rw [hmem_iff, hsupp₁, hsupp₂]
      simp only [Finset.mem_toList, R_u, R', Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ((rfl | rfl | ⟨hR, _⟩) | (rfl | rfl | hL' | ⟨hR, _⟩))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl (List.mem_cons_self ..)))
        · exact Or.inr (Or.inr (Or.inr hR))
        · exact Or.inr (Or.inr (Or.inl (List.mem_cons_self ..)))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hL')))
        · exact Or.inr (Or.inr (Or.inr hR))
      · rintro (rfl | rfl | hL | hR)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases List.mem_cons.mp hL with hfe | hL'
          · exact Or.inl (Or.inr (Or.inl hfe))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hL')))
        · by_cases hfu : u ∈ f.1
          · exact Or.inl (Or.inr (Or.inr ⟨hR, hfu⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hR, fun hm => hfu hm.2⟩)))

/-- **Hamilton-Connectedness of 5-Connected Line Graphs (Kaiser–Vrána 2012, Section 9):**
Every `5`-connected line graph `G.lineGraph` of a finite simple graph `G` with
`6 ≤ G.lineGraph.minDegree` is Hamilton-connected (no `δ(G) ≥ 3` hypothesis needed!). -/
theorem kaiser_vrana_hamilton_connected_line_graph
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h5 : G.lineGraph.IsKConnected 5) (hδ6 : 6 ≤ G.lineGraph.minDegree) :
    G.lineGraph.IsHamiltonConnected := by
  let M := ofSimpleGraph G
  have hL : M.IsLoopless := ofSimpleGraph_isLoopless G
  have hEss5 : M.IsEssentiallyEdgeConnected 5 := ofSimpleGraph_isEssentiallyEdgeConnected G h5
  have hW6 : M.MinEdgeWeightGe 6 := ofSimpleGraph_minEdgeWeightGe G hδ6
  set W : Finset V := Finset.univ.filter fun v : V => 4 ≤ M.degree v
  intro e₁ e₂ he12
  have : Nonempty V := by
    obtain ⟨a, _, _⟩ : ∃ a b, e₁.1 = s(a, b) := by
      induction e₁.1 using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
    exact ⟨a⟩
  obtain ⟨u₁, hu1_e, hu1_4⟩ := edge_has_deg4_endpoint G hW6 e₁
  obtain ⟨u₂, hu2_e, hu2_4⟩ := edge_has_deg4_endpoint G hW6 e₂
  let D : Finset G.edgeSet := {e₁, e₂}
  have hD : D.card ≤ 2 := by simp [D, Finset.card_pair he12]
  let X : Finset V := if u₁ = u₂ then ∅ else {u₁, u₂}
  have hXW : X ⊆ W := fun x hx => by
    dsimp only [X] at hx; split_ifs at hx
    · exact absurd hx (Finset.notMem_empty _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have hEvenX : Even X.card := by
    dsimp only [X]; split_ifs with h
    · exact ⟨0, rfl⟩
    · rw [Finset.card_pair h]; exact ⟨1, rfl⟩
  obtain ⟨S, F, hFD, hJoin⟩ := kaiser_vrana_essential_X_join M hL hEss5 hW6 D hD X hXW hEvenX
  have hu1W : u₁ ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1_4⟩
  have hu1S : u₁ ∈ S := hJoin.1 hu1W
  have hu2S : u₂ ∈ S := hJoin.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2_4⟩)
  -- Obtain a trail `L` in `M` from `u₁` to `u₂` with `L.toFinset = F`!
  have hTrail : ∃ L : List G.edgeSet, IsMTrail M u₁ u₂ L ∧ L.toFinset = F := by
    by_cases h12 : u₁ = u₂
    · subst h12
      have hX_empty : X = ∅ := by simp [X]
      rw [hX_empty] at hJoin
      have hEul : M.IsConnectedEulerianSpanning W S F := hJoin
      exact exists_eulerian_closed_trail hL hEul hu1S
    · have hX_pair : X = {u₁, u₂} := by simp [X, h12]
      rw [hX_pair] at hJoin
      exact exists_eulerian_open_trail hL h12 hJoin
  obtain ⟨L, hL_tr, hL_eq⟩ := hTrail
  -- Every vertex of `S` is visited by `(u₁, L)`!
  have hS_vis : ∀ x ∈ S, Visits M u₁ L x := by
    intro x hxS
    by_cases hxu : x = u₁
    · exact Or.inl hxu
    · have hp := hJoin.2.2.2.1 x hxS u₁ hu1S
      cases hp with
      | refl => exact absurd rfl hxu
      | @tail y z _ hs =>
        -- Actually inspect the FIRST step from `x` to `u₁` via `head_induction_on`!
        clear hs
        have hstep : ∀ a : V,
            Relation.ReflTransGen (fun p q : V => p ∈ S ∧ q ∈ S ∧ ∃ e ∈ F, M.ends e = s(p, q)) a u₁ →
            a ≠ u₁ → Visits M u₁ L a := by
          intro a hpath hane
          cases hpath using Relation.ReflTransGen.head_induction_on with
          | refl => exact absurd rfl hane
          | @head a b hab _ =>
            obtain ⟨e, heF, hend⟩ := hab.2.2
            exact Or.inr ⟨e, List.mem_toFinset.mp (hL_eq.symm ▸ heF), by rw [hend]; exact Sym2.mem_mk_left _ _⟩
        exact hstep x (hJoin.2.2.2.1 x hxS u₁ hu1S) hxu
  -- Apply `splice_trail_to_path` with `R := Finset.univ \ (F ∪ D)`!
  let R : Finset G.edgeSet := Finset.univ \ (F ∪ D)
  have hdisj : Disjoint L.toFinset R := by
    rw [hL_eq, Finset.disjoint_left]; intro f hf hr
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _ hf)
  have hRvis : ∀ f ∈ R, ∃ x : V, x ∈ f.1 ∧ Visits M u₁ L x := fun f _ => by
    obtain ⟨x, hxf, hx4⟩ := edge_has_deg4_endpoint G hW6 f
    exact ⟨x, hxf, hS_vis x (hJoin.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx4⟩))⟩
  have he1_nF : e₁ ∉ L := fun hm =>
    Finset.disjoint_left.mp hFD (hL_eq ▸ List.mem_toFinset.mpr hm) (by simp [D])
  have he2_nF : e₂ ∉ L := fun hm =>
    Finset.disjoint_left.mp hFD (hL_eq ▸ List.mem_toFinset.mpr hm) (by simp [D])
  have he1_nR : e₁ ∉ R := fun hm => (Finset.mem_sdiff.mp hm).2 (by simp [D])
  have he2_nR : e₂ ∉ R := fun hm => (Finset.mem_sdiff.mp hm).2 (by simp [D])
  obtain ⟨p, hp, hsupp⟩ := splice_trail_to_path G L hL_tr R hdisj hRvis e₁ e₂ he12 hu1_e hu2_e
    he1_nF he2_nF he1_nR he2_nR
  refine ⟨p, hp.isHamiltonian_of_mem fun f => ?_⟩
  rw [hsupp]
  by_cases hf1 : f = e₁
  · exact Or.inl hf1
  · by_cases hf2 : f = e₂
    · exact Or.inr (Or.inl hf2)
    · by_cases hfF : f ∈ F
      · exact Or.inr (Or.inr (Or.inl (List.mem_toFinset.mp (hL_eq.symm ▸ hfF))))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hfF, D, hf1, hf2]⟩)))

/-- Any Hamilton-connected finite graph on at least `3` vertices is Hamiltonian. -/
theorem isHamiltonian_of_isHamiltonConnected {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hHC : G.IsHamiltonConnected) (h3 : 3 ≤ Fintype.card α) :
    G.IsHamiltonian := by
  intro _
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
  -- Pick a neighbor of `u`? Wait: in a Hamilton-connected graph on ≥ 3 vertices, EVERY vertex has degree ≥ 2!
  have hex_adj : ∃ w : α, G.Adj u w := by
    obtain ⟨p, hp⟩ := hHC u v huv
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
  obtain ⟨w, huw⟩ := hex_adj
  obtain ⟨p, hp⟩ := hHC w u huw.symm.ne
  -- Close the Hamiltonian path `p : Walk w u` with the edge `u — w`!
  let c : G.Walk u u := .cons huw p
  have hc_len : c.length = Fintype.card α := by
    have := hp.length_add_one_eq
    change p.length + 1 = Fintype.card α
    omega
  have hc_cycle : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · dsimp only [c, SimpleGraph.Walk.tail, SimpleGraph.Walk.drop]
      rw [SimpleGraph.Walk.drop_zero]
      simpa using hp.isPath
    · omega
  exact ⟨u, c, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc_cycle, hc_len⟩⟩

/-- **Kaiser–Vrána (2012), Theorem 1 (`thomassen_line_graph_conjecture.variants.five_connected_minDegree_six`):**
Every `5`-connected line graph of minimum degree at least `6` is Hamiltonian. -/
theorem thomassen_line_graph_conjecture_five_connected_minDegree_six
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h5 : G.lineGraph.IsKConnected 5) (hδ6 : 6 ≤ G.lineGraph.minDegree) :
    G.lineGraph.IsHamiltonian :=
  isHamiltonian_of_isHamiltonConnected (kaiser_vrana_hamilton_connected_line_graph G h5 hδ6) (by have := h5.1; omega)

end MainLineGraph

end KaiserVrana
