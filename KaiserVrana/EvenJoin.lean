module

public import KaiserVrana.Defs
public import KaiserVrana.AntiConn
public import KaiserVrana.SpanningQuasitree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# Even Quasitrees and Connected `X`-Joins (Kaiser–Vrána 2012, Lemmas 18, 20, 21 & 26)

This module proves:
1. **`simpleGraph_exists_X_join` (Lemma 20, generalized):** Every connected finite simple graph `G`
   and every even-cardinality vertex subset `S` admits a subgraph `F ⊆ E(G)` whose odd-degree
   vertices are precisely `S` (proved via symmetric difference of simple paths).
2. **`quasitree_switch_edge`:** Replacing a used `3`-hyperedge's representative `{x₁, x₂}` in a
   quasitree `ρ` by `{z, y}` (for the appropriate `z ∈ {x₁, x₂}`) preserves `IsQuasitree`,
   leaves `ρ.used` and all other edges unchanged, decreases the degree of the other endpoint in
   `{x₁, x₂}` by `1`, and increases the degree of `y` by `1`.
3. **Binary merge-tree parity fixing (`exists_parity_quasitree`):** Given an anticonnected
   quasitree `π` in `H` and any even-cardinality `X ⊆ V`, we construct a quasitree `ρ` with
   `ρ.used = π.used` such that on every connected component `S` of `Gr(π̄)` restricted to `V`,
   `(∑ v ∈ S, ρ.simpleGraph.degree v) + (S ∩ X).card` is even.
4. **`kaiser_vrana_even_quasitree_join` (Lemmas 18, 21 & 26 unified):** Every anticonnected
   quasitree in `H` yields, for any even-cardinality `X ⊆ V`, a connected `X`-join in `H.expand`
   (`Gr(H)`) spanning `Sum.inl '' V`.
-/

namespace KaiserVrana

open scoped Classical

/-! ### Part 1: `X`-joins in connected finite simple graphs (Lemma 20) -/

section SimpleGraphXJoin

/-- Degree parity of a vertex `v` in a simple trail `q : G.Walk u w`:
odd iff `u ≠ w` and `v ∈ {u, w}`. -/
private theorem trail_odd_degree_iff {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {u w : W} (q : G.Walk u w) (hnd : q.edges.Nodup) (v : W) :
    Odd (q.edges.toFinset.filter fun s : Sym2 W => v ∈ s).card ↔
      (u ≠ w ∧ (v = u ∨ v = w)) := by
  induction q with
  | nil => simp
  | @cons u₁ u₂ w hadj q' ih =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    have hih := ih hnd.2
    have hnot_mem : s(u₁, u₂) ∉ q'.edges.toFinset := by
      simpa [List.mem_toFinset] using hnd.1
    rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons]
    have hne12 : u₁ ≠ u₂ := hadj.ne
    by_cases hv : v ∈ s(u₁, u₂)
    · simp only [Finset.filter_insert, hv, ↓reduceIte]
      have hnm' : s(u₁, u₂) ∉ q'.edges.toFinset.filter (fun s : Sym2 W => v ∈ s) := by
        intro hm; exact hnot_mem (Finset.mem_filter.mp hm).1
      rw [Finset.card_insert_of_notMem hnm', Nat.odd_add_one, hih]
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · by_cases h1w : v = w
        · subst h1w; simp [hne12.symm]
        · simp [h1w, hne12]
      · by_cases h2w : v = w
        · subst h2w; simp [hne12]
        · simp [h2w, hne12.symm]
    · simp only [Finset.filter_insert, hv, ↓reduceIte]
      rw [hih]
      rw [Sym2.mem_iff, not_or] at hv
      constructor
      · rintro ⟨_, h | h⟩
        · exact absurd h hv.2
        · exact ⟨by intro heq; subst heq; exact hv.1 h, Or.inr h⟩
      · rintro ⟨_, h | h⟩
        · exact absurd h hv.1
        · exact ⟨by intro heq; subst heq; exact hv.2 h, Or.inr h⟩

/-- Parity of `|symmDiff A B|` is the XOR of parities of `|A|` and `|B|`. -/
private theorem odd_card_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    Odd (symmDiff A B).card ↔ (Odd A.card ↔ ¬ Odd B.card) := by
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
  have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h2 : (B \ A).card + (A ∩ B).card = B.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B A
  have hcard : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
    rw [hsd, Finset.card_union_of_disjoint hdisj]; omega
  have hparity : Odd (symmDiff A B).card ↔ Odd (A.card + B.card) := by
    rw [← hcard, Nat.odd_add]
    have hev : Even (2 * (A ∩ B).card) := ⟨(A ∩ B).card, by omega⟩
    simp [hev]
  rw [hparity, Nat.odd_add, ← Nat.not_odd_iff_even]

/-- **Lemma 20 (generalized to any connected finite simple graph):**
For any connected finite simple graph `G` on `W` and any `S : Finset W` with `Even S.card`,
there exists `F ⊆ G.edgeFinset` whose odd-degree vertices are precisely `S`. -/
theorem simpleGraph_exists_X_join {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hConn : G.Connected)
    (S : Finset W) (hEven : Even S.card) :
    ∃ F : Finset (Sym2 W), F ⊆ G.edgeFinset ∧
      ∀ v : W, Odd (F.filter fun s : Sym2 W => v ∈ s).card ↔ v ∈ S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hEmpty : S = ∅
    · subst hEmpty
      exact ⟨∅, Finset.empty_subset _, fun v => by simp⟩
    · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
      have hge2 : 2 ≤ S.card := by
        obtain ⟨k, hk⟩ := hEven
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      have hne_erase : (S.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb_er⟩ := hne_erase
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb_er).symm
      have hb : b ∈ S := Finset.mem_of_mem_erase hb_er
      let S' := (S.erase a).erase b
      have hcard' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hb_er
        have h2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
        omega
      have hEven' : Even S'.card := by
        obtain ⟨k, hk⟩ := hEven
        exact ⟨k - 1, by omega⟩
      obtain ⟨F', hF'sub, hF'deg⟩ := ih S'.card (by omega) S' hEven' rfl
      -- Pick a simple path `p` from `a` to `b` in `G`!
      obtain ⟨w⟩ := hConn a b
      let p := w.toPath
      have hp_nd : p.1.edges.Nodup := p.2.edges_nodup
      let P : Finset (Sym2 W) := p.1.edges.toFinset
      have hPsub : P ⊆ G.edgeFinset := by
        intro s hs
        rw [List.mem_toFinset] at hs
        exact SimpleGraph.mem_edgeFinset.mpr (p.1.edges_subset_edgeSet hs)
      refine ⟨symmDiff F' P, ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_symmDiff.mp hs with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hF'sub h1
        · exact hPsub h2
      · intro v
        have hfilt : (symmDiff F' P).filter (fun s : Sym2 W => v ∈ s) =
            symmDiff (F'.filter (fun s : Sym2 W => v ∈ s)) (P.filter (fun s : Sym2 W => v ∈ s)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto
        rw [hfilt, odd_card_symmDiff, hF'deg v, trail_odd_degree_iff p.1 hp_nd v]
        simp only [S', Finset.mem_erase, hab, ne_eq, not_false_eq_true, true_and]
        by_cases hva : v = a
        · subst hva; simp [hab, ha]
        · by_cases hvb : v = b
          · subst hvb; simp [hab.symm, hb]
          · simp [hva, hvb]

end SimpleGraphXJoin

/-! ### Part 2: Switching a used `3`-hyperedge in a quasitree -/

section QuasitreeSwitch

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Edge-switching in a quasitree:** Given a quasitree `ρ`, a used hyperedge `e` with
`ρ.rep e = {x₁, x₂}` (`x₁ ≠ x₂`), and a third vertex `y ∈ H.verts e` (`y ≠ x₁, y ≠ x₂`),
we can replace `ρ.rep e` by `{x₁, y}` or `{x₂, y}` to obtain a quasitree `ρ'` that agrees
with `ρ` on all `f ≠ e`, preserves `used`, decreases the degree sum on any `S` containing
`{x₁, x₂}` and avoiding `y` by `1`, increases the degree sum on any `T` containing `y` and
avoiding `{x₁, x₂}` by `1`, and leaves degrees of all `v ∉ {x₁, x₂, y}` unchanged! -/
theorem quasitree_switch_edge {H : Hypergraph3 V E} {ρ : Quasigraph H}
    (hρ : ρ.IsQuasitree) {e : E} {x₁ x₂ y : V}
    (hrep : ρ.rep e = {x₁, x₂}) (hx12 : x₁ ≠ x₂)
    (hy : y ∈ H.verts e) (hyx₁ : y ≠ x₁) (hyx₂ : y ≠ x₂) :
    ∃ ρ' : Quasigraph H,
      ρ'.IsQuasitree ∧
      (∀ f : E, f ≠ e → ρ'.rep f = ρ.rep f) ∧
      (∀ f : E, ρ'.used f ↔ ρ.used f) ∧
      (∀ S : Finset V, x₁ ∈ S → x₂ ∈ S → y ∉ S →
        (∑ v ∈ S, ρ'.simpleGraph.degree v) + 1 = ∑ v ∈ S, ρ.simpleGraph.degree v) ∧
      (∀ T : Finset V, y ∈ T → x₁ ∉ T → x₂ ∉ T →
        ∑ v ∈ T, ρ'.simpleGraph.degree v = (∑ v ∈ T, ρ.simpleGraph.degree v) + 1) ∧
      (∀ v : V, v ≠ x₁ → v ≠ x₂ → v ≠ y → ρ'.simpleGraph.degree v = ρ.simpleGraph.degree v) := by
  have : Nonempty V := ⟨x₁⟩
  have hTree : ρ.simpleGraph.IsTree := by
    refine ⟨?_, ?_⟩
    · rw [← ρ.toMultigraph_toSimpleGraph]; exact hρ.1
    · rw [← ρ.toMultigraph_toSimpleGraph]; exact hρ.2.2
  have hadj12 : ρ.simpleGraph.Adj x₁ x₂ :=
    ⟨hx12, e, by rw [hrep]; exact Finset.mem_insert_self _ _,
      by rw [hrep]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let G_del := ρ.simpleGraph.deleteEdges {s(x₁, x₂)}
  have hnot_r12 : ¬ G_del.Reachable x₁ x₂ :=
    SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic hadj12)
  -- Pick `(z, other)` as either `(x₂, x₁)` or `(x₁, x₂)` so that `¬ G_del.Reachable z y`!
  have hpick : ∃ z other : V,
      ((z = x₁ ∧ other = x₂) ∨ (z = x₂ ∧ other = x₁)) ∧
      ¬ G_del.Reachable z y := by
    by_cases hr : G_del.Reachable x₁ y
    · exact ⟨x₂, x₁, Or.inr ⟨rfl, rfl⟩, fun hr2 => hnot_r12 (hr.trans hr2.symm)⟩
    · exact ⟨x₁, x₂, Or.inl ⟨rfl, rfl⟩, hr⟩
  obtain ⟨z, other, hzo, hnot_zy⟩ := hpick
  have hzy : z ≠ y := fun h => hnot_zy (h ▸ SimpleGraph.Reachable.refl _)
  have hz_mem : z ∈ H.verts e := by
    apply ρ.rep_sub e; rw [hrep]
    rcases hzo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hpair_eq : ({z, other} : Finset V) = {x₁, x₂} := by
    rcases hzo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact Finset.pair_comm _ _
  have hsym_eq : s(z, other) = s(x₁, x₂) := by
    rcases hzo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact Sym2.eq_swap
  have hzo_ne : z ≠ other := by
    rcases hzo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hx12; exact hx12.symm
  have hoy_ne : other ≠ y := by
    rcases hzo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyx₂.symm; exact hyx₁.symm
  -- Define `ρ'` by replacing `ρ.rep e` with `{z, y}`!
  let ρ' : Quasigraph H := (ρ.deleteEdge e).addEdge e z y hz_mem hy hzy
  have hrep_e' : ρ'.rep e = {z, y} := by simp [ρ']
  have hrep_ne : ∀ f : E, f ≠ e → ρ'.rep f = ρ.rep f := fun f hfe => by simp [ρ', hfe]
  have hused_iff : ∀ f : E, ρ'.used f ↔ ρ.used f := by
    intro f
    by_cases hfe : f = e
    · subst hfe
      simp only [Quasigraph.used, hrep_e', hrep]
      exact ⟨fun _ => ⟨x₁, Finset.mem_insert_self _ _⟩, fun _ => ⟨z, Finset.mem_insert_self _ _⟩⟩
    · simp only [Quasigraph.used, hrep_ne f hfe]
  -- Check `¬ ρ.simpleGraph.Adj z y` (since `¬ G_del.Reachable z y` and `s(z, y) ≠ s(x₁, x₂)`!).
  have hnot_adj_zy : ¬ ρ.simpleGraph.Adj z y := by
    intro hadj_zy
    apply hnot_zy
    refine SimpleGraph.Adj.reachable ⟨hadj_zy, ?_⟩
    intro hbad
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hbad
    rw [← hsym_eq] at hbad
    rcases Sym2.eq_iff.mp hbad.1 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hoy_ne h2.symm
    · exact hzo_ne h1
  -- Exact adjacency characterization of `ρ'.simpleGraph` vs `G_del`:
  have hGdel_adj : ∀ a b : V, G_del.Adj a b ↔
      a ≠ b ∧ ∃ f : E, f ≠ e ∧ a ∈ ρ.rep f ∧ b ∈ ρ.rep f := by
    intro a b
    constructor
    · rintro ⟨⟨hab, f, haf, hbf⟩, hnf⟩
      refine ⟨hab, f, ?_, haf, hbf⟩
      intro hfe; subst hfe
      apply hnf
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      refine ⟨?_, hab⟩
      rw [hrep, Finset.mem_insert, Finset.mem_singleton] at haf hbf
      rcases haf with rfl | rfl <;> rcases hbf with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hab
    · rintro ⟨hab, f, hfe, haf, hbf⟩
      refine ⟨⟨hab, f, haf, hbf⟩, ?_⟩
      intro hbad
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hbad
      have hfu : ρ.used f := ⟨a, haf⟩
      have heu : ρ.used e := ⟨x₁, by rw [hrep]; exact Finset.mem_insert_self _ _⟩
      have hf2 := (ρ.used_iff_card_eq_two f).mp hfu
      have hfrep : ρ.rep f = {a, b} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hab, hf2])
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hend_f : ρ.toMultigraph.ends ⟨f, hfu⟩ = s(a, b) := finsetPairSym2_eq_mk hf2 hfrep
      have hend_e : ρ.toMultigraph.ends ⟨e, heu⟩ = s(x₁, x₂) :=
        finsetPairSym2_eq_mk ((ρ.used_iff_card_eq_two e).mp heu) hrep
      have hinj := hρ.2.1 (hend_f.trans (hbad.1.trans hend_e.symm))
      exact hfe (congrArg (fun p : {g : E // ρ.used g} => p.1) hinj)
  have hsg_eq : ρ'.simpleGraph = G_del ⊔ SimpleGraph.edge z y := by
    ext a b
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hGdel_adj]
    constructor
    · rintro ⟨hab, f, haf, hbf⟩
      by_cases hfe : f = e
      · subst hfe
        right
        rw [hrep_e', Finset.mem_insert, Finset.mem_singleton] at haf hbf
        rcases haf with rfl | rfl <;> rcases hbf with rfl | rfl
        · exact absurd rfl hab
        · exact ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, hab⟩
        · exact absurd rfl hab
      · left
        rw [hrep_ne f hfe] at haf hbf
        exact ⟨hab, f, hfe, haf, hbf⟩
    · rintro (⟨hab, f, hfe, haf, hbf⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      · exact ⟨hab, f, by rw [hrep_ne f hfe]; exact haf, by rw [hrep_ne f hfe]; exact hbf⟩
      · exact ⟨hzy, e, by rw [hrep_e']; exact Finset.mem_insert_self _ _,
          by rw [hrep_e']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · exact ⟨hzy.symm, e, by rw [hrep_e']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          by rw [hrep_e']; exact Finset.mem_insert_self _ _⟩
  -- Check `ρ'.IsQuasitree`:
  have hAcyc_ρ' : ρ'.IsAcyclic := by
    refine ⟨?_, ?_⟩
    · rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hend
      by_cases h1 : f₁ = e <;> by_cases h2 : f₂ = e
      · subst h1; subst h2; rfl
      · exfalso
        subst h1
        have hf2u : ρ.used f₂ := (hused_iff f₂).mp hf₂
        have hf2_card := (ρ.used_iff_card_eq_two f₂).mp hf2u
        have he1 : ρ'.toMultigraph.ends ⟨f₁, hf₁⟩ = s(z, y) :=
          finsetPairSym2_eq_mk ((ρ'.used_iff_card_eq_two f₁).mp hf₁) hrep_e'
        have hz_mem2 : z ∈ ρ'.rep f₂ := (mem_finsetPairSym2 ((ρ'.used_iff_card_eq_two f₂).mp hf₂) z).mp
          (by change z ∈ ρ'.toMultigraph.ends ⟨f₂, hf₂⟩; rw [← hend, he1]; exact Sym2.mem_mk_left _ _)
        have hy_mem2 : y ∈ ρ'.rep f₂ := (mem_finsetPairSym2 ((ρ'.used_iff_card_eq_two f₂).mp hf₂) y).mp
          (by change y ∈ ρ'.toMultigraph.ends ⟨f₂, hf₂⟩; rw [← hend, he1]; exact Sym2.mem_mk_right _ _)
        rw [hrep_ne f₂ h2] at hz_mem2 hy_mem2
        exact hnot_adj_zy ⟨hzy, f₂, hz_mem2, hy_mem2⟩
      · exfalso
        subst h2
        have hf1u : ρ.used f₁ := (hused_iff f₁).mp hf₁
        have he2 : ρ'.toMultigraph.ends ⟨f₂, hf₂⟩ = s(z, y) :=
          finsetPairSym2_eq_mk ((ρ'.used_iff_card_eq_two f₂).mp hf₂) hrep_e'
        have hz_mem1 : z ∈ ρ'.rep f₁ := (mem_finsetPairSym2 ((ρ'.used_iff_card_eq_two f₁).mp hf₁) z).mp
          (by change z ∈ ρ'.toMultigraph.ends ⟨f₁, hf₁⟩; rw [hend, he2]; exact Sym2.mem_mk_left _ _)
        have hy_mem1 : y ∈ ρ'.rep f₁ := (mem_finsetPairSym2 ((ρ'.used_iff_card_eq_two f₁).mp hf₁) y).mp
          (by change y ∈ ρ'.toMultigraph.ends ⟨f₁, hf₁⟩; rw [hend, he2]; exact Sym2.mem_mk_right _ _)
        rw [hrep_ne f₁ h1] at hz_mem1 hy_mem1
        exact hnot_adj_zy ⟨hzy, f₁, hz_mem1, hy_mem1⟩
      · simp only [Quasigraph.toMultigraph] at hend
        have hrep12 : ρ'.rep f₁ = ρ'.rep f₂ :=
          (finsetPairSym2_eq_iff _ _).mp hend
        rw [hrep_ne f₁ h1, hrep_ne f₂ h2] at hrep12
        have hend_ρ : ρ.toMultigraph.ends ⟨f₁, (hused_iff f₁).mp hf₁⟩ =
            ρ.toMultigraph.ends ⟨f₂, (hused_iff f₂).mp hf₂⟩ := by
          simp only [Quasigraph.toMultigraph]
          exact (finsetPairSym2_eq_iff _ _).mpr hrep12
        have hfeq : f₁ = f₂ := congrArg (fun p : {g : E // ρ.used g} => p.1) (hρ.2.1 hend_ρ)
        subst hfeq; rfl
    · rw [ρ'.toMultigraph_toSimpleGraph, hsg_eq]
      have hGdel_acyc : G_del.IsAcyclic := hTree.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
      exact hGdel_acyc.sup_edge_of_not_reachable hnot_zy
  have hConn_ρ' : ρ'.toMultigraph.IsConnected ρ'.toMultigraph_isLoopless := by
    rw [ρ'.toMultigraph.isConnected_iff_card_edges_add_one ρ'.toMultigraph_isLoopless hAcyc_ρ']
    have hcard_eq : Fintype.card {f : E // ρ'.used f} = Fintype.card {f : E // ρ.used f} := by
      simp only [Fintype.card_subtype]
      congr 1; ext f; simp [hused_iff f]
    rw [hcard_eq]
    exact (ρ.toMultigraph.isConnected_iff_card_edges_add_one ρ.toMultigraph_isLoopless hρ.2).mp hρ.1
  -- Exact neighborFinset comparison for degrees!
  have hdeg_other : ρ'.simpleGraph.degree other + 1 = ρ.simpleGraph.degree other := by
    have hnb : ρ'.simpleGraph.neighborFinset other = (ρ.simpleGraph.neighborFinset other).erase z := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, hsg_eq, SimpleGraph.sup_adj,
        SimpleGraph.edge_adj, G_del, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hadj, hnf⟩ | ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩)
        · refine ⟨?_, hadj⟩
          intro hwz; subst hwz; apply hnf; exact Sym2.eq_swap.trans hsym_eq
        · exact absurd h1 hzo_ne.symm
        · exact absurd h1 hoy_ne
      · rintro ⟨hwz, hadj⟩
        left
        refine ⟨hadj, ?_⟩
        intro hbad
        rw [← hsym_eq] at hbad
        rcases Sym2.eq_iff.mp hbad with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hzo_ne h1.symm
        · exact hwz h2
    have hz_in : z ∈ ρ.simpleGraph.neighborFinset other := by
      rw [SimpleGraph.mem_neighborFinset]
      rcases hzo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj12.symm
      · exact hadj12
    simp only [SimpleGraph.degree, hnb, Finset.card_erase_add_one hz_in]
  have hdeg_y : ρ'.simpleGraph.degree y = ρ.simpleGraph.degree y + 1 := by
    have hnb : ρ'.simpleGraph.neighborFinset y = insert z (ρ.simpleGraph.neighborFinset y) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hsg_eq, SimpleGraph.sup_adj,
        SimpleGraph.edge_adj, G_del, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hadj, _⟩ | ⟨⟨h1, _⟩ | ⟨_, rfl⟩, _⟩)
        · exact Or.inr hadj
        · exact absurd h1 hzy.symm
        · exact Or.inl rfl
      · rintro (rfl | hadj)
        · exact Or.inr ⟨Or.inr ⟨trivial, rfl⟩, hzy.symm⟩
        · left
          refine ⟨hadj, ?_⟩
          intro hbad
          rcases Sym2.eq_iff.mp hbad with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hyx₁ h1
          · exact hyx₂ h1
    have hz_nin : z ∉ ρ.simpleGraph.neighborFinset y := by
      rw [SimpleGraph.mem_neighborFinset]; exact fun h => hnot_adj_zy h.symm
    simp only [SimpleGraph.degree, hnb, Finset.card_insert_of_notMem hz_nin]
  have hdeg_z : ρ'.simpleGraph.degree z = ρ.simpleGraph.degree z := by
    have hnb : ρ'.simpleGraph.neighborFinset z =
        insert y ((ρ.simpleGraph.neighborFinset z).erase other) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, hsg_eq,
        SimpleGraph.sup_adj, SimpleGraph.edge_adj, G_del, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff]
      constructor
      · rintro (⟨hadj, hnf⟩ | ⟨⟨_, rfl⟩ | ⟨h1, _⟩, _⟩)
        · right
          refine ⟨?_, hadj⟩
          intro hwo; subst hwo; apply hnf; exact hsym_eq
        · exact Or.inl rfl
        · exact absurd h1 hzy
      · rintro (rfl | ⟨hwo, hadj⟩)
        · exact Or.inr ⟨Or.inl ⟨trivial, rfl⟩, hzy⟩
        · left
          refine ⟨hadj, ?_⟩
          intro hbad
          rw [← hsym_eq] at hbad
          rcases Sym2.eq_iff.mp hbad with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hwo h2
          · exact hzo_ne h1
    have ho_in : other ∈ ρ.simpleGraph.neighborFinset z := by
      rw [SimpleGraph.mem_neighborFinset]
      rcases hzo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj12
      · exact hadj12.symm
    have hy_nin : y ∉ (ρ.simpleGraph.neighborFinset z).erase other := by
      intro hm
      have hmy := Finset.mem_of_mem_erase hm
      rw [SimpleGraph.mem_neighborFinset] at hmy
      exact hnot_adj_zy hmy
    simp only [SimpleGraph.degree, hnb, Finset.card_insert_of_notMem hy_nin,
      Finset.card_erase_add_one ho_in]
  have hdeg_other_v : ∀ v : V, v ≠ x₁ → v ≠ x₂ → v ≠ y →
      ρ'.simpleGraph.degree v = ρ.simpleGraph.degree v := by
    intro v hv1 hv2 hvy
    have hvz : v ≠ z := by rcases hzo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hnb : ρ'.simpleGraph.neighborFinset v = ρ.simpleGraph.neighborFinset v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, hsg_eq, SimpleGraph.sup_adj,
        SimpleGraph.edge_adj, G_del, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hadj, _⟩ | ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩)
        · exact hadj
        · exact absurd h1 hvz
        · exact absurd h1 hvy
      · intro hadj
        left
        refine ⟨hadj, ?_⟩
        intro hbad
        rcases Sym2.eq_iff.mp hbad with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv1 h1
        · exact hv2 h1
    simp only [SimpleGraph.degree, hnb]
  refine ⟨ρ', ⟨hConn_ρ', hAcyc_ρ'⟩, hrep_ne, hused_iff, ?_, ?_, hdeg_other_v⟩
  · intro S hx1S hx2S hyS
    have hoS : other ∈ S := by rcases hzo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hsum_er : ∑ v ∈ S.erase other, ρ'.simpleGraph.degree v =
        ∑ v ∈ S.erase other, ρ.simpleGraph.degree v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvo : v ≠ other := Finset.ne_of_mem_erase hv
      have hvy : v ≠ y := fun h => hyS (h ▸ Finset.mem_of_mem_erase hv)
      by_cases hvz : v = z
      · subst hvz; exact hdeg_z
      · have hv1 : v ≠ x₁ := by rcases hzo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hv2 : v ≠ x₂ := by rcases hzo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        exact hdeg_other_v v hv1 hv2 hvy
    rw [← Finset.add_sum_erase S _ hoS, ← Finset.add_sum_erase S _ hoS, hsum_er]
    omega
  · intro T hyT hx1T hx2T
    have hsum_er : ∑ v ∈ T.erase y, ρ'.simpleGraph.degree v =
        ∑ v ∈ T.erase y, ρ.simpleGraph.degree v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvy : v ≠ y := Finset.ne_of_mem_erase hv
      have hv1 : v ≠ x₁ := fun h => hx1T (h ▸ Finset.mem_of_mem_erase hv)
      have hv2 : v ≠ x₂ := fun h => hx2T (h ▸ Finset.mem_of_mem_erase hv)
      exact hdeg_other_v v hv1 hv2 hvy
    rw [← Finset.add_sum_erase T _ hyT, ← Finset.add_sum_erase T _ hyT, hsum_er, hdeg_y]
    omega

end QuasitreeSwitch

/-! ### Part 3: Binary Merge-Tree and Parity Fixing -/

section MergeTree

/-- Binary merge tree recording how components of `Gr(π̄)` merge into `V` using witnesses from
`AnticonnectedOn H π Finset.univ`. -/
inductive MergeTree (V E : Type*) where
  | leaf (S : Finset V) : MergeTree V E
  | node (e : E) (x₁ x₂ y : V) (left right : MergeTree V E) : MergeTree V E

/-- Vertex union covered by a merge tree. -/
def MergeTree.verts {V E : Type*} [DecidableEq V] : MergeTree V E → Finset V
  | .leaf S => S
  | .node _ _ _ _ l r => l.verts ∪ r.verts

/-- Witness hyperedges occurring at internal nodes of a merge tree. -/
def MergeTree.edges {V E : Type*} [DecidableEq E] : MergeTree V E → Finset E
  | .leaf _ => ∅
  | .node e _ _ _ l r => insert e (l.edges ∪ r.edges)

/-- Leaves of a merge tree. -/
def MergeTree.leaves {V E : Type*} : MergeTree V E → List (Finset V)
  | .leaf S => [S]
  | .node _ _ _ _ l r => l.leaves ++ r.leaves

/-- Validity of a `MergeTree` with respect to a quasigraph `ρ` and base partition `P₀`. -/
def MergeTree.Valid {V E : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph3 V E) (ρ : Quasigraph H) (P₀ : VPart V) : MergeTree V E → Prop
  | .leaf S => S ∈ P₀.parts
  | .node e x₁ x₂ y l r =>
      l.Valid H ρ P₀ ∧ r.Valid H ρ P₀ ∧ Disjoint l.verts r.verts ∧
      ρ.rep e = {x₁, x₂} ∧ x₁ ≠ x₂ ∧
      x₁ ∈ l.verts ∧ x₂ ∈ l.verts ∧ y ∈ H.verts e ∧ y ∈ r.verts

/-- Every witness edge in a valid `MergeTree` has all its hyperedge vertices inside `t.verts`. -/
private theorem MergeTree.verts_edge_subset {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : Hypergraph3 V E} {ρ : Quasigraph H} {P₀ : VPart V} {t : MergeTree V E}
    (hV : t.Valid H ρ P₀) {f : E} (hf : f ∈ t.edges) :
    H.verts f ⊆ t.verts := by
  induction t with
  | leaf S => simp [MergeTree.edges] at hf
  | node e x₁ x₂ y l r ihl ihr =>
    obtain ⟨hlV, hrV, hdisj, hrep, hx12, hx1, hx2, hy, hyr⟩ := hV
    simp only [MergeTree.edges, Finset.mem_insert, Finset.mem_union] at hf
    rcases hf with rfl | hfl | hfr
    · -- `H.verts f = {x₁, x₂, y} ⊆ l.verts ∪ r.verts`!
      have hyx₁ : y ≠ x₁ := fun h => Finset.disjoint_left.mp hdisj hx1 (h ▸ hyr)
      have hyx₂ : y ≠ x₂ := fun h => Finset.disjoint_left.mp hdisj hx2 (h ▸ hyr)
      have hsub3 : ({x₁, x₂, y} : Finset V) ⊆ H.verts f := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ρ.rep_sub f (by rw [hrep]; exact Finset.mem_insert_self _ _)
        · exact ρ.rep_sub f (by rw [hrep]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact hy
      have hcard3 : ({x₁, x₂, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hyx₂.symm]
        simp [hx12, hyx₁.symm]
      have heq3 : H.verts f = {x₁, x₂, y} :=
        (Finset.eq_of_subset_of_card_le hsub3 (by have := H.card_verts_le_three f; omega)).symm
      rw [heq3]
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [MergeTree.verts, Finset.mem_union]
      rcases hw with rfl | rfl | rfl
      · exact Or.inl hx1
      · exact Or.inl hx2
      · exact Or.inr hyr
    · exact (ihl hlV hfl).trans Finset.subset_union_left
    · exact (ihr hrV hfr).trans Finset.subset_union_right

/-- Changing `ρ` only outside `t.edges` preserves `t.Valid H ρ P₀`. -/
private theorem MergeTree.valid_of_eq_on_edges {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : Hypergraph3 V E} {ρ ρ' : Quasigraph H} {P₀ : VPart V} {t : MergeTree V E}
    (hV : t.Valid H ρ P₀) (heq : ∀ f ∈ t.edges, ρ'.rep f = ρ.rep f) :
    t.Valid H ρ' P₀ := by
  induction t with
  | leaf S => exact hV
  | node e x₁ x₂ y l r ihl ihr =>
    obtain ⟨hlV, hrV, hdisj, hrep, hx12, hx1, hx2, hy, hyr⟩ := hV
    refine ⟨ihl hlV (fun f hf => heq f (by simp [MergeTree.edges, hf])),
            ihr hrV (fun f hf => heq f (by simp [MergeTree.edges, hf])),
            hdisj, ?_, hx12, hx1, hx2, hy, hyr⟩
    rw [heq e (by simp [MergeTree.edges]), hrep]

/-- In a valid `node e x₁ x₂ y l r`, `e` does not belong to `l.edges` or `r.edges`. -/
private theorem MergeTree.not_mem_left_right_edges {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : Hypergraph3 V E} {ρ : Quasigraph H} {P₀ : VPart V}
    {e : E} {x₁ x₂ y : V} {l r : MergeTree V E}
    (hV : (MergeTree.node e x₁ x₂ y l r).Valid H ρ P₀) :
    e ∉ l.edges ∧ e ∉ r.edges := by
  obtain ⟨hlV, hrV, hdisj, hrep, _, hx1, _, hy, hyr⟩ := hV
  refine ⟨fun hml => ?_, fun hmr => ?_⟩
  · exact Finset.disjoint_left.mp hdisj (MergeTree.verts_edge_subset hlV hml hy) hyr
  · have hx1e : x₁ ∈ H.verts e := ρ.rep_sub e (by rw [hrep]; exact Finset.mem_insert_self _ _)
    exact Finset.disjoint_left.mp hdisj hx1 (MergeTree.verts_edge_subset hrV hmr hx1e)

/-- Disjointness of `l.edges` and `r.edges` in a valid `node`. -/
private theorem MergeTree.disjoint_left_right_edges {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : Hypergraph3 V E} {ρ : Quasigraph H} {P₀ : VPart V}
    {e : E} {x₁ x₂ y : V} {l r : MergeTree V E}
    (hV : (MergeTree.node e x₁ x₂ y l r).Valid H ρ P₀) :
    Disjoint l.edges r.edges := by
  obtain ⟨hlV, hrV, hdisj, _, _, _, _, _, _⟩ := hV
  rw [Finset.disjoint_left]
  intro f hfl hfr
  have hne : (H.verts f).Nonempty := Finset.card_pos.mp (by have := H.card_verts_ge_two f; omega)
  obtain ⟨w, hw⟩ := hne
  exact Finset.disjoint_left.mp hdisj (MergeTree.verts_edge_subset hlV hfl hw)
    (MergeTree.verts_edge_subset hrV hfr hw)

/-- Parity defect on a vertex set `S` for quasigraph `ρ` and target odd-set `X`. -/
noncomputable def phiX {V E : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph3 V E}
    (ρ : Quasigraph H) (X S : Finset V) : ℕ :=
  (∑ v ∈ S, ρ.simpleGraph.degree v) + (S ∩ X).card

/-- Top-down switching along a valid `MergeTree`: if `Even (phiX ρ X t.verts)`, we can switch
edges inside `t.edges` only (preserving `IsQuasitree`, `used`, and degrees outside `t.verts`)
so that every leaf `S ∈ t.leaves` has `Even (phiX ρ' X S)`. -/
private theorem switch_mergeTree {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : Hypergraph3 V E} {P₀ : VPart V} (X : Finset V) (t : MergeTree V E) :
    ∀ (ρ : Quasigraph H), ρ.IsQuasitree → t.Valid H ρ P₀ → Even (phiX ρ X t.verts) →
      ∃ ρ' : Quasigraph H,
        ρ'.IsQuasitree ∧
        (∀ f : E, f ∉ t.edges → ρ'.rep f = ρ.rep f) ∧
        (∀ f : E, ρ'.used f ↔ ρ.used f) ∧
        (∀ v : V, v ∉ t.verts → ρ'.simpleGraph.degree v = ρ.simpleGraph.degree v) ∧
        (∀ S ∈ t.leaves, Even (phiX ρ' X S)) := by
  induction t with
  | leaf S =>
    intro ρ hρ _ hEven
    exact ⟨ρ, hρ, fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl,
      fun S' hS' => by rw [MergeTree.leaves, List.mem_singleton] at hS'; exact hS' ▸ hEven⟩
  | node e x₁ x₂ y l r ihl ihr =>
    intro ρ hρ hV hEven
    have ⟨hnel, hner⟩ := MergeTree.not_mem_left_right_edges hV
    have hdisj_e := MergeTree.disjoint_left_right_edges hV
    obtain ⟨hlV, hrV, hdisj_v, hrep, hx12, hx1, hx2, hy, hyr⟩ := hV
    -- First step: obtain `ρ₁` differing from `ρ` ONLY possibly on `e`, such that BOTH `l.verts`
    -- and `r.verts` have even `phiX`!
    have hphi_split : ∀ σ : Quasigraph H,
        phiX σ X (l.verts ∪ r.verts) = phiX σ X l.verts + phiX σ X r.verts := by
      intro σ
      unfold phiX
      rw [Finset.sum_union hdisj_v]
      have hdisj_X : Disjoint (l.verts ∩ X) (r.verts ∩ X) :=
        hdisj_v.mono Finset.inter_subset_left Finset.inter_subset_left
      rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj_X]
      omega
    have hstep1 : ∃ ρ₁ : Quasigraph H,
        ρ₁.IsQuasitree ∧
        (∀ f : E, f ≠ e → ρ₁.rep f = ρ.rep f) ∧
        (∀ f : E, ρ₁.used f ↔ ρ.used f) ∧
        (∀ v : V, v ∉ l.verts ∪ r.verts → ρ₁.simpleGraph.degree v = ρ.simpleGraph.degree v) ∧
        Even (phiX ρ₁ X l.verts) ∧ Even (phiX ρ₁ X r.verts) := by
      by_cases hlEven : Even (phiX ρ X l.verts)
      · have hrEven : Even (phiX ρ X r.verts) := by
          have hs := hphi_split ρ
          rw [MergeTree.verts] at hEven
          rw [hs] at hEven
          obtain ⟨a, ha⟩ := hEven; obtain ⟨b, hb⟩ := hlEven
          exact ⟨a - b, by omega⟩
        exact ⟨ρ, hρ, fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl, hlEven, hrEven⟩
      · have hy_nl : y ∉ l.verts := fun h => Finset.disjoint_left.mp hdisj_v h hyr
        have hx1_nr : x₁ ∉ r.verts := fun h => Finset.disjoint_left.mp hdisj_v hx1 h
        have hx2_nr : x₂ ∉ r.verts := fun h => Finset.disjoint_left.mp hdisj_v hx2 h
        have hyx₁ : y ≠ x₁ := fun h => hy_nl (h ▸ hx1)
        have hyx₂ : y ≠ x₂ := fun h => hy_nl (h ▸ hx2)
        obtain ⟨ρ₁, hρ₁, hne1, hused1, hsumL, hsumR, hdeg_out⟩ :=
          quasitree_switch_edge hρ hrep hx12 hy hyx₁ hyx₂
        have hlEven' : Even (phiX ρ₁ X l.verts) := by
          have h1 := hsumL l.verts hx1 hx2 hy_nl
          have hodd : Odd (phiX ρ X l.verts) := Nat.not_even_iff_odd.mp hlEven
          obtain ⟨k, hk⟩ := hodd
          unfold phiX at h1 hk ⊢
          exact ⟨k, by omega⟩
        have hrEven' : Even (phiX ρ₁ X r.verts) := by
          have h2 := hsumR r.verts hyr hx1_nr hx2_nr
          have hsum_ρ := hphi_split ρ
          rw [MergeTree.verts] at hEven; rw [hsum_ρ] at hEven
          have hoddL : Odd (phiX ρ X l.verts) := Nat.not_even_iff_odd.mp hlEven
          obtain ⟨a, ha⟩ := hEven; obtain ⟨b, hb⟩ := hoddL
          unfold phiX at ha hb ⊢
          exact ⟨a - b, by omega⟩
        refine ⟨ρ₁, hρ₁, hne1, hused1, fun v hv => ?_, hlEven', hrEven'⟩
        simp only [Finset.mem_union, not_or] at hv
        exact hdeg_out v (fun h => hv.1 (h ▸ hx1)) (fun h => hv.1 (h ▸ hx2)) (fun h => hv.2 (h ▸ hyr))
    obtain ⟨ρ₁, hρ₁, hne1, hused1, hdeg1, hlEven1, hrEven1⟩ := hstep1
    -- `l` and `r` remain valid for `ρ₁` since `e ∉ l.edges` and `e ∉ r.edges`!
    have hlV1 : l.Valid H ρ₁ P₀ :=
      MergeTree.valid_of_eq_on_edges hlV (fun f hf => hne1 f (fun h => hnel (h ▸ hf)))
    have hrV1 : r.Valid H ρ₁ P₀ :=
      MergeTree.valid_of_eq_on_edges hrV (fun f hf => hne1 f (fun h => hner (h ▸ hf)))
    -- Apply IH to `l`!
    obtain ⟨ρ₂, hρ₂, hne2, hused2, hdeg2, hleavesL⟩ := ihl ρ₁ hρ₁ hlV1 hlEven1
    -- `r` remains valid for `ρ₂`, and `phiX ρ₂ X r.verts = phiX ρ₁ X r.verts` since `Disjoint l.verts r.verts`!
    have hrV2 : r.Valid H ρ₂ P₀ :=
      MergeTree.valid_of_eq_on_edges hrV1 (fun f hf => hne2 f (Finset.disjoint_right.mp hdisj_e hf))
    have hrEven2 : Even (phiX ρ₂ X r.verts) := by
      have heq_phi : phiX ρ₂ X r.verts = phiX ρ₁ X r.verts := by
        unfold phiX; congr 1
        exact Finset.sum_congr rfl fun v hv => hdeg2 v (Finset.disjoint_right.mp hdisj_v hv)
      rw [heq_phi]; exact hrEven1
    -- Apply IH to `r`!
    obtain ⟨ρ₃, hρ₃, hne3, hused3, hdeg3, hleavesR⟩ := ihr ρ₂ hρ₂ hrV2 hrEven2
    refine ⟨ρ₃, hρ₃, ?_, ?_, ?_, ?_⟩
    · intro f hf
      simp only [MergeTree.edges, Finset.mem_insert, Finset.mem_union, not_or] at hf
      rw [hne3 f hf.2.2, hne2 f hf.2.1, hne1 f hf.1]
    · intro f
      exact (hused3 f).trans ((hused2 f).trans (hused1 f))
    · intro v hv
      simp only [MergeTree.verts, Finset.mem_union, not_or] at hv
      rw [hdeg3 v hv.2, hdeg2 v hv.1, hdeg1 v (by simp [hv.1, hv.2])]
    · intro S hS
      rw [MergeTree.leaves, List.mem_append] at hS
      rcases hS with hSL | hSR
      · -- `S ⊆ l.verts`, so `S` is disjoint from `r.verts`, so `ρ₃` has the same degrees on `S` as `ρ₂`!
        have hSsub : S ⊆ l.verts := by
          have hmem_sub : ∀ (u : MergeTree V E), S ∈ u.leaves → S ⊆ u.verts := by
            intro u
            induction u with
            | leaf A => intro h; rw [MergeTree.leaves, List.mem_singleton] at h; rw [h]; exact le_rfl
            | node _ _ _ _ l₁ r₁ ihl₁ ihr₁ =>
              intro h; rw [MergeTree.leaves, List.mem_append] at h
              rcases h with h1 | h2
              · exact (ihl₁ h1).trans Finset.subset_union_left
              · exact (ihr₁ h2).trans Finset.subset_union_right
          exact hmem_sub l hSL
        have heq_phi : phiX ρ₃ X S = phiX ρ₂ X S := by
          unfold phiX; congr 1
          exact Finset.sum_congr rfl fun v hv => hdeg3 v (Finset.disjoint_left.mp hdisj_v (hSsub hv))
        rw [heq_phi]; exact hleavesL S hSL
      · exact hleavesR S hSR

/-- Equivalence relation on `V`: `u ~ v` iff `Sum.inl u` and `Sum.inl v` are in the same
connected component of `π.complement.expand`. -/
def compRel {V E : Type*} {H : Hypergraph3 V E} (π : Quasigraph H) (u v : V) : Prop :=
  (π.complement.expand.toSimpleGraph π.complement.expand_isLoopless).Reachable
    (Sum.inl u) (Sum.inl v)

theorem compRel_equiv {V E : Type*} {H : Hypergraph3 V E} (π : Quasigraph H) :
    Equivalence (compRel π) where
  refl _ := SimpleGraph.Reachable.refl _
  symm h := h.symm
  trans h1 h2 := h1.trans h2

/-- Base partition `P₀` of `V` into the connected components of `Gr(π̄)` restricted to `V`. -/
noncomputable def compPartition {V E : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph3 V E} (π : Quasigraph H) : VPart V :=
  finpartitionOfEquivOn Finset.univ (compRel π)
    (fun x _ => (compRel_equiv π).refl x)
    (fun _ _ _ _ h => (compRel_equiv π).symm h)
    (fun _ _ _ _ _ _ h1 h2 => (compRel_equiv π).trans h1 h2)

/-- No unused hyperedge of `π` crosses `compPartition π`. -/
private theorem not_crosses_compPartition_of_unused {V E : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph3 V E} (π : Quasigraph H) {e : E} (hun : ¬ π.used e) :
    ¬ Crosses (compPartition π) (H.verts e) := by
  rintro ⟨A, hA, B, hB, hAB, ⟨u, hu⟩, ⟨v, hv⟩⟩
  simp only [Finset.mem_inter] at hu hv
  have hreach : compRel π u v := by
    unfold compRel
    rcases H.card_verts e with h2 | h3
    · by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · have hveq : H.verts e = {u, v} := by
          symm
          refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair huv, h2])
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hu.1; exact hv.1
        refine SimpleGraph.Adj.reachable ⟨Sum.inl ⟨⟨e, hun⟩, h2⟩, ?_⟩
        simp only [Hypergraph3.expand, Quasigraph.complement]
        rw [finsetPairSym2_eq_mk h2 hveq, Sym2.map_mk]
    · have h1 : (π.complement.expand.toSimpleGraph π.complement.expand_isLoopless).Adj
          (Sum.inl u) (Sum.inr ⟨⟨e, hun⟩, h3⟩) :=
        ⟨Sum.inr ⟨⟨⟨e, hun⟩, h3⟩, ⟨u, hu.1⟩⟩, rfl⟩
      have h2 : (π.complement.expand.toSimpleGraph π.complement.expand_isLoopless).Adj
          (Sum.inr ⟨⟨e, hun⟩, h3⟩) (Sum.inl v) :=
        ⟨Sum.inr ⟨⟨⟨e, hun⟩, h3⟩, ⟨v, hv.1⟩⟩, Sym2.eq_swap⟩
      exact h1.reachable.trans h2.reachable
  -- Since `compRel π u v`, `u` and `v` lie in the SAME part of `compPartition π`, contradicting `hAB`!
  have hmemA := (mem_finpartitionOfEquivOn Finset.univ (compRel π)
    (fun x _ => (compRel_equiv π).refl x)
    (fun _ _ _ _ h => (compRel_equiv π).symm h)
    (fun _ _ _ _ _ _ h1 h2 => (compRel_equiv π).trans h1 h2)).mp hA
  obtain ⟨a₀, _, rfl⟩ := hmemA
  have hvA : v ∈ Finset.univ.filter (compRel π a₀) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact (compRel_equiv π).trans hu.2 hreach
  exact hAB ((compPartition π).eq_of_mem_parts hA hB hvA hv.2)

/-- Build a valid `MergeTree` covering `Finset.univ` from `AnticonnectedOn H π Finset.univ`. -/
private theorem exists_mergeTree {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : Hypergraph3 V E} {π : Quasigraph H}
    (hAnti : AnticonnectedOn H π Finset.univ) :
    ∃ t : MergeTree V E, t.Valid H π (compPartition π) ∧ t.verts = Finset.univ ∧
      ∀ S ∈ (compPartition π).parts, S ∈ t.leaves := by
  let P₀ := compPartition π
  -- Maintain a list `ts` of valid trees whose `.verts` are pairwise disjoint, nonempty,
  -- cover `Finset.univ`, and whose combined leaves cover `P₀.parts`!
  have hbuild : ∀ n : ℕ, ∀ ts : List (MergeTree V E),
      ts.length = n →
      (∀ t ∈ ts, t.Valid H π P₀) →
      (∀ t ∈ ts, t.verts.Nonempty) →
      ts.Pairwise (fun t₁ t₂ => Disjoint t₁.verts t₂.verts) →
      (∀ v : V, ∃ t ∈ ts, v ∈ t.verts) →
      (∀ S ∈ P₀.parts, ∃ t ∈ ts, S ∈ t.leaves) →
      ∃ t : MergeTree V E, t.Valid H π P₀ ∧ t.verts = Finset.univ ∧
        ∀ S ∈ P₀.parts, S ∈ t.leaves := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ts hlen hval hne hpw hcov hleaves
      cases ts with
      | nil =>
        inhabit V
        obtain ⟨t, ht, _⟩ := hcov default
        simp at ht
      | cons t₀ rest =>
        cases rest with
        | nil =>
          refine ⟨t₀, hval t₀ (List.mem_cons_self ..), ?_, ?_⟩
          · ext v; simp only [Finset.mem_univ, iff_true]
            obtain ⟨t, ht, hv⟩ := hcov v
            rw [List.mem_singleton] at ht; exact ht ▸ hv
          · intro S hS
            obtain ⟨t, ht, hSt⟩ := hleaves S hS
            rw [List.mem_singleton] at ht; exact ht ▸ hSt
        | cons t₁ rest' =>
          -- `ts = t₀ :: t₁ :: rest'` has length ≥ 2; build the Finpartition `R : VPart V` of `ts.map (·.verts)`!
          let parts : Finset (Finset V) := (t₀ :: t₁ :: rest').toFinset.image MergeTree.verts
          have hR_disj : Set.PairwiseDisjoint (parts : Set (Finset V)) id := by
            intro A hA B hB hAB
            simp only [parts, Finset.coe_image, Set.mem_image, Finset.mem_coe,
              List.mem_toFinset] at hA hB
            obtain ⟨ta, hta, rfl⟩ := hA
            obtain ⟨tb, htb, rfl⟩ := hB
            have hne_ab : ta ≠ tb := fun h => hAB (by rw [h])
            -- Extract `Disjoint ta.verts tb.verts` from `hpw : Pairwise`!
            have hpw_sym : ∀ {l : List (MergeTree V E)},
                l.Pairwise (fun x y => Disjoint x.verts y.verts) →
                ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Disjoint x.verts y.verts := by
              intro l hl
              induction hl with
              | nil => intro _ hx; simp at hx
              | @cons a l' ha hl' ihl' =>
                intro x hx y hy hxy
                rcases List.mem_cons.mp hx with rfl | hx' <;>
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact absurd rfl hxy
                · exact ha y hy'
                · exact (ha x hx').symm
                · exact ihl' x hx' y hy' hxy
            exact hpw_sym hpw ta hta tb htb hne_ab
          have hR_sup : parts.sup id = Finset.univ := by
            ext v; simp only [Finset.mem_univ, iff_true, Finset.mem_sup, id_eq]
            obtain ⟨t, ht, hv⟩ := hcov v
            exact ⟨t.verts, Finset.mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, rfl⟩, hv⟩
          have hR_bot : ∅ ∉ parts := by
            intro hemp
            obtain ⟨t, ht, hte⟩ := Finset.mem_image.mp hemp
            exact (hne t (List.mem_toFinset.mp ht)).ne_empty hte
          let R : VPart V := ⟨parts, Finset.supIndep_iff_pairwiseDisjoint.mpr hR_disj, hR_sup, hR_bot⟩
          -- `R ≠ ⊤` because `t₀.verts` and `t₁.verts` are disjoint nonempty parts in `R`!
          have hR_ne_top : R ≠ ⊤ := by
            intro htop
            have h0 : t₀.verts ∈ R.parts :=
              Finset.mem_image.mpr ⟨t₀, List.mem_toFinset.mpr (List.mem_cons_self ..), rfl⟩
            have h1 : t₁.verts ∈ R.parts :=
              Finset.mem_image.mpr ⟨t₁, List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rfl⟩
            rw [htop] at h0 h1
            have heq0 := (Finpartition.mem_parts_top.mp h0).1
            have heq1 := (Finpartition.mem_parts_top.mp h1).1
            have hd01 : Disjoint t₀.verts t₁.verts :=
              (List.pairwise_cons.mp hpw).1 t₁ (List.mem_cons_self ..)
            obtain ⟨v, hv⟩ := hne t₀ (List.mem_cons_self ..)
            exact Finset.disjoint_left.mp hd01 hv (heq1.symm ▸ (heq0 ▸ hv))
          -- Apply `hAnti` to `R`!
          obtain ⟨e, he_cross, A, hA, hrep_sub_A⟩ := hAnti R hR_ne_top
          -- `e` MUST be used by `π`: otherwise `e` cannot cross `P₀`, hence cannot cross `R` (since `P₀ ≤ R`)!
          have hP₀_le_R : P₀ ≤ R := by
            intro S hS
            obtain ⟨t, ht, hSt⟩ := hleaves S hS
            have hSsub : S ⊆ t.verts := by
              clear ht hleaves hpw hcov hne hval
              induction t with
              | leaf B => rw [MergeTree.leaves, List.mem_singleton] at hSt; rw [hSt]; exact le_rfl
              | node _ _ _ _ l r ihl ihr =>
                rw [MergeTree.leaves, List.mem_append] at hSt
                rcases hSt with h1 | h2
                · exact (ihl h1).trans Finset.subset_union_left
                · exact (ihr h2).trans Finset.subset_union_right
            exact ⟨t.verts, Finset.mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, rfl⟩, hSsub⟩
          have he_used : π.used e := by
            by_contra hun
            exact not_crosses_compPartition_of_unused π hun (crosses_of_le hP₀_le_R he_cross)
          have h2e := (π.used_iff_card_eq_two e).mp he_used
          obtain ⟨x₁, x₂, hx12, hrep_e⟩ := Finset.card_eq_two.mp h2e
          have hx1A : x₁ ∈ A := hrep_sub_A (by rw [hrep_e]; exact Finset.mem_insert_self _ _)
          have hx2A : x₂ ∈ A := hrep_sub_A (by rw [hrep_e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          -- Since `H.verts e` crosses `R`, there is `B ∈ R.parts` with `B ≠ A` and `y ∈ H.verts e ∩ B`!
          obtain ⟨B₁, hB₁, B₂, hB₂, hBne, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := he_cross
          simp only [Finset.mem_inter] at hw₁ hw₂
          obtain ⟨B, hB, hBA, y, hy_e, hyB⟩ : ∃ B ∈ R.parts, B ≠ A ∧ ∃ y ∈ H.verts e, y ∈ B := by
            by_cases h1 : B₁ = A
            · exact ⟨B₂, hB₂, h1 ▸ hBne.symm, w₂, hw₂.1, hw₂.2⟩
            · exact ⟨B₁, hB₁, h1, w₁, hw₁.1, hw₁.2⟩
          -- Find indices of trees `tA, tB` in `ts := t₀ :: t₁ :: rest'` with `tA.verts = A` and `tB.verts = B`!
          let ts := t₀ :: t₁ :: rest'
          obtain ⟨tA, htA_mem, htA_v⟩ := Finset.mem_image.mp hA
          obtain ⟨tB, htB_mem, htB_v⟩ := Finset.mem_image.mp hB
          rw [List.mem_toFinset] at htA_mem htB_mem
          have htA_ne_tB : tA ≠ tB := fun h => hBA (htB_v.symm.trans (h ▸ htA_v))
          -- Remove `tA` and `tB` from `ts` (by filtering out `tA` and `tB`, since `ts` is `Nodup` by disjoint nonempty `.verts`!).
          have hts_nodup : ts.Nodup := by
            refine hpw.imp_of_mem fun {a b} ha _ hdisj heq => ?_
            subst heq
            obtain ⟨v, hv⟩ := hne a ha
            exact Finset.disjoint_left.mp hdisj hv hv
          -- Extract `rest_rem` = `ts` with `tA` and `tB` removed, length `n - 2`!
          have hrem : ∃ rem : List (MergeTree V E),
              rem.length + 2 = ts.length ∧
              (∀ t, t ∈ rem ↔ t ∈ ts ∧ t ≠ tA ∧ t ≠ tB) ∧
              rem.Pairwise (fun a b => Disjoint a.verts b.verts) := by
            let rem := ts.filter (fun t => decide (t ≠ tA ∧ t ≠ tB))
            have hmem_rem : ∀ t, t ∈ rem ↔ t ∈ ts ∧ t ≠ tA ∧ t ≠ tB := by
              intro t; simp [rem]
            have hpw_rem : rem.Pairwise (fun a b => Disjoint a.verts b.verts) :=
              hpw.filter _
            have hcard_rem : rem.length + 2 = ts.length := by
              have hnd_rem : rem.Nodup := hts_nodup.filter _
              have htoF : rem.toFinset = (ts.toFinset.erase tA).erase tB := by
                ext t; simp only [List.mem_toFinset, hmem_rem, Finset.mem_erase]; tauto
              have h1 := List.toFinset_card_of_nodup hnd_rem
              have h2 := List.toFinset_card_of_nodup hts_nodup
              rw [← h1, htoF, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htA_ne_tB.symm, List.mem_toFinset.mpr htB_mem⟩),
                Finset.card_erase_of_mem (List.mem_toFinset.mpr htA_mem), h2]
              have hge2 : 2 ≤ ts.length := by simp [ts]
              omega
            exact ⟨rem, hcard_rem, hmem_rem, hpw_rem⟩
          obtain ⟨rem, hrem_len, hrem_mem, hrem_pw⟩ := hrem
          have hdisj_AB : Disjoint tA.verts tB.verts := by
            rw [htA_v, htB_v]; exact R.disjoint hA hB hBA.symm
          let tNew := MergeTree.node e x₁ x₂ y tA tB
          have htNew_val : tNew.Valid H π P₀ :=
            ⟨hval tA htA_mem, hval tB htB_mem, hdisj_AB, hrep_e, hx12,
              htA_v.symm ▸ hx1A, htA_v.symm ▸ hx2A, hy_e, htB_v.symm ▸ hyB⟩
          -- Recurse on `tNew :: rem` of length `n - 1 < n`!
          have hts_len : ts.length = n := hlen
          refine ih (tNew :: rem).length (by simp only [List.length_cons]; omega) (tNew :: rem) rfl
            ?_ ?_ ?_ ?_ ?_
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact htNew_val
            · exact hval t ((hrem_mem t).mp ht').1
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact (hne tA htA_mem).mono Finset.subset_union_left
            · exact hne t ((hrem_mem t).mp ht').1
          · rw [List.pairwise_cons]
            refine ⟨fun t ht => ?_, hrem_pw⟩
            obtain ⟨ht_ts, hneA, hneB⟩ := (hrem_mem t).mp ht
            have ht_in_R : t.verts ∈ R.parts := Finset.mem_image.mpr ⟨t, List.mem_toFinset.mpr ht_ts, rfl⟩
            have hpw_sym : ∀ {l : List (MergeTree V E)},
                l.Pairwise (fun x y => Disjoint x.verts y.verts) →
                ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Disjoint x.verts y.verts := by
              intro l hl
              induction hl with
              | nil => intro _ hx; simp at hx
              | @cons a l' ha hl' ihl' =>
                intro x hx y hy hxy
                rcases List.mem_cons.mp hx with rfl | hx' <;>
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact absurd rfl hxy
                · exact ha y hy'
                · exact (ha x hx').symm
                · exact ihl' x hx' y hy' hxy
            exact Finset.disjoint_union_left.mpr
              ⟨hpw_sym hpw tA htA_mem t ht_ts hneA.symm, hpw_sym hpw tB htB_mem t ht_ts hneB.symm⟩
          · intro v
            obtain ⟨t, ht_ts, hv⟩ := hcov v
            by_cases h1 : t = tA
            · exact ⟨tNew, List.mem_cons_self .., Finset.mem_union_left _ (h1 ▸ hv)⟩
            · by_cases h2 : t = tB
              · exact ⟨tNew, List.mem_cons_self .., Finset.mem_union_right _ (h2 ▸ hv)⟩
              · exact ⟨t, List.mem_cons_of_mem _ ((hrem_mem t).mpr ⟨ht_ts, h1, h2⟩), hv⟩
          · intro S hS
            obtain ⟨t, ht_ts, hSt⟩ := hleaves S hS
            by_cases h1 : t = tA
            · exact ⟨tNew, List.mem_cons_self .., by simp [tNew, MergeTree.leaves, h1 ▸ hSt]⟩
            · by_cases h2 : t = tB
              · exact ⟨tNew, List.mem_cons_self .., by simp [tNew, MergeTree.leaves, h2 ▸ hSt]⟩
              · exact ⟨t, List.mem_cons_of_mem _ ((hrem_mem t).mpr ⟨ht_ts, h1, h2⟩), hSt⟩
  -- Initialize `ts := P₀.parts.toList.map MergeTree.leaf`!
  let ts₀ : List (MergeTree V E) := P₀.parts.toList.map MergeTree.leaf
  refine hbuild ts₀.length ts₀ rfl ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ht
    exact Finset.mem_toList.mp hS
  · intro t ht
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ht
    exact P₀.nonempty_of_mem_parts (Finset.mem_toList.mp hS)
  · rw [List.pairwise_map]
    exact (Finset.nodup_toList P₀.parts).imp_of_mem fun {A B} hA hB hne =>
      P₀.disjoint (Finset.mem_toList.mp hA) (Finset.mem_toList.mp hB) hne
  · intro v
    exact ⟨MergeTree.leaf (P₀.part v),
      List.mem_map.mpr ⟨P₀.part v, Finset.mem_toList.mpr (P₀.part_mem.mpr (Finset.mem_univ v)), rfl⟩,
      P₀.mem_part_self.mpr (Finset.mem_univ v)⟩
  · intro S hS
    exact ⟨MergeTree.leaf S,
      List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hS, rfl⟩,
      by simp [MergeTree.leaves]⟩

/-- **Generalized Lemma 18 (`l:ext`):** Given an anticonnected quasitree `π` in `H` and any
even-cardinality `X : Finset V`, there exists a quasitree `ρ` in `H` with `ρ.used = π.used`
such that on every part `S ∈ (compPartition π).parts`, `Even (phiX ρ X S)`. -/
theorem exists_parity_quasitree {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Nonempty V] {H : Hypergraph3 V E} {π : Quasigraph H}
    (hTree : π.IsQuasitree) (hAnti : AnticonnectedOn H π Finset.univ)
    (X : Finset V) (hEvenX : Even X.card) :
    ∃ ρ : Quasigraph H,
      ρ.IsQuasitree ∧
      (∀ f : E, ρ.used f ↔ π.used f) ∧
      (∀ S ∈ (compPartition π).parts, Even (phiX ρ X S)) := by
  obtain ⟨t, htV, ht_univ, ht_leaves⟩ := exists_mergeTree hAnti
  have hRootEven : Even (phiX π X t.verts) := by
    rw [ht_univ]
    unfold phiX
    rw [Finset.univ_inter, SimpleGraph.sum_degrees_eq_twice_card_edges]
    obtain ⟨k, hk⟩ := hEvenX
    exact ⟨π.simpleGraph.edgeFinset.card + k, by omega⟩
  obtain ⟨ρ, hρ, _, hused, _, hleaves⟩ := switch_mergeTree X t π hTree htV hRootEven
  exact ⟨ρ, hρ, hused, fun S hS => hleaves S (ht_leaves S hS)⟩

end MergeTree

/-! ### Part 4: Main Theorem — Connected `X`-Joins in `Gr(H)` (Lemmas 21 & 26) -/

section MainEvenJoin

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Kaiser–Vrána 2012, Lemmas 18, 21 & 26 (unified):**
Let `H` be a finite `3`-hypergraph on a nonempty vertex set `V` containing an anticonnected
quasitree `π`, and let `X : Finset V` have even cardinality.
Then `H.expand` (`Gr(H)`) contains a connected `X`-join `(S, F)` spanning `Sum.inl '' V`
(with `X` embedded via `Sum.inl`). -/
theorem kaiser_vrana_even_quasitree_join [Nonempty V] {H : Hypergraph3 V E}
    (π : Quasigraph H) (hTree : π.IsQuasitree) (hAnti : AnticonnectedOn H π Finset.univ)
    (X : Finset V) (hEvenX : Even X.card) :
    ∃ (S : Finset H.ExpandVert) (F : Finset H.ExpandEdge),
      H.expand.IsConnectedXJoin
        (X.map ⟨Sum.inl, Sum.inl_injective⟩)
        (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
        S F := by
  -- Step 1: Switch edges of `π` to obtain a parity-balanced quasitree `ρ` with `ρ.used = π.used`!
  obtain ⟨ρ, hρTree, hused_iff, hEvenPart⟩ := exists_parity_quasitree hTree hAnti X hEvenX
  -- Step 2: Lift every used edge `e` of `ρ` to `F_ρ ⊆ H.ExpandEdge`:
  --   - if `|H.verts e| = 2`: `Sum.inl ⟨e, h2⟩`
  --   - if `|H.verts e| = 3`: BOTH `Sum.inr ⟨⟨e, h3⟩, ⟨u, _⟩⟩` for `u ∈ ρ.rep e`!
  let F_ρ : Finset H.ExpandEdge := Finset.univ.filter fun ed : H.ExpandEdge =>
    match ed with
    | Sum.inl ⟨e, _⟩ => ρ.used e
    | Sum.inr ⟨⟨e, _⟩, ⟨v, _⟩⟩ => ρ.used e ∧ v ∈ ρ.rep e
  -- Degrees of `F_ρ` in `H.expand`:
  have hdeg_Fρ_inl : ∀ v : V, H.expand.subDegree F_ρ (Sum.inl v) = ρ.simpleGraph.degree v := by
    intro v
    rw [Multigraph.subDegree_eq_card_filter, SimpleGraph.degree]
    -- Bijection between `F_ρ.filter (Sum.inl v ∈ H.expand.ends ·)` and `ρ.simpleGraph.neighborFinset v`!
    have hbij_ex : ∀ ed ∈ F_ρ.filter (fun ed => (Sum.inl v : H.ExpandVert) ∈ H.expand.ends ed),
        ∃ u ∈ ρ.simpleGraph.neighborFinset v,
          match ed with
          | Sum.inl ⟨e, _⟩ => ρ.rep e = {v, u}
          | Sum.inr ⟨⟨e, _⟩, _⟩ => ρ.rep e = {v, u} := by
      intro ed hed
      rw [Finset.mem_filter] at hed
      rcases hed with ⟨hedF, hv_mem⟩
      simp only [F_ρ, Finset.mem_filter, Finset.mem_univ, true_and] at hedF
      rcases ed with ⟨e, h2⟩ | ⟨⟨e, h3⟩, ⟨w, hw⟩⟩
      · have h2ρ := (ρ.used_iff_card_eq_two e).mp hedF
        have hrep_eq : ρ.rep e = H.verts e :=
          Finset.eq_of_subset_of_card_le (ρ.rep_sub e) (by omega)
        simp only [Hypergraph3.expand] at hv_mem
        obtain ⟨x, hx, hxv⟩ := Sym2.mem_map.mp hv_mem
        have hxv' : x = v := Sum.inl.inj hxv; subst x
        have hv_in : v ∈ ρ.rep e := hrep_eq.symm ▸ (mem_finsetPairSym2 h2 v).mp hx
        obtain ⟨u, hu_mem⟩ : ((ρ.rep e).erase v).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hv_in]; omega
        have huv : u ≠ v := Finset.ne_of_mem_erase hu_mem
        have hu_in : u ∈ ρ.rep e := Finset.mem_of_mem_erase hu_mem
        have hpair : ρ.rep e = {v, u} := by
          symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair huv.symm, h2ρ])
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact ⟨u, by rw [SimpleGraph.mem_neighborFinset]; exact ⟨huv.symm, e, hv_in, hu_in⟩, hpair⟩
      · simp only [Hypergraph3.expand, Sym2.mem_iff] at hv_mem
        rcases hv_mem with hvw | hbad
        · have hvw' : w = v := (Sum.inl.inj hvw).symm; subst w
          have h2ρ := (ρ.used_iff_card_eq_two e).mp hedF.1
          obtain ⟨u, hu_mem⟩ : ((ρ.rep e).erase v).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hedF.2]; omega
          have huv : u ≠ v := Finset.ne_of_mem_erase hu_mem
          have hu_in : u ∈ ρ.rep e := Finset.mem_of_mem_erase hu_mem
          have hpair : ρ.rep e = {v, u} := by
            symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair huv.symm, h2ρ])
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact hedF.2; exact hu_in
          exact ⟨u, by rw [SimpleGraph.mem_neighborFinset]; exact ⟨huv.symm, e, hedF.2, hu_in⟩, hpair⟩
        · exact absurd hbad Sum.inl_ne_inr
    refine Finset.card_bij
      (fun ed hed => Classical.choose (hbij_ex ed hed))
      (fun ed hed => (Classical.choose_spec (hbij_ex ed hed)).1)
      (fun ed₁ hed₁ ed₂ hed₂ heq => ?_)
      (fun u hu => ?_)
    · have h1 := (Classical.choose_spec (hbij_ex ed₁ hed₁)).2
      have h2 := (Classical.choose_spec (hbij_ex ed₂ hed₂)).2
      rw [heq] at h1
      -- Extract the underlying edge `e₁, e₂ : E` and show `e₁ = e₂` via `hρTree.2.1` (injectivity)!
      have hed1F := (Finset.mem_filter.mp hed₁).1
      have hed2F := (Finset.mem_filter.mp hed₂).1
      have hed1V := (Finset.mem_filter.mp hed₁).2
      have hed2V := (Finset.mem_filter.mp hed₂).2
      simp only [F_ρ, Finset.mem_filter, Finset.mem_univ, true_and] at hed1F hed2F
      rcases ed₁ with ⟨e₁, h2₁⟩ | ⟨⟨e₁, h3₁⟩, ⟨w₁, hw₁⟩⟩ <;>
      rcases ed₂ with ⟨e₂, h2₂⟩ | ⟨⟨e₂, h3₂⟩, ⟨w₂, hw₂⟩⟩
      · have he12 : e₁ = e₂ := by
          have hend : ρ.toMultigraph.ends ⟨e₁, hed1F⟩ = ρ.toMultigraph.ends ⟨e₂, hed2F⟩ := by
            simp only [Quasigraph.toMultigraph]
            exact (finsetPairSym2_eq_iff _ _).mpr (h1.trans h2.symm)
          exact congrArg (fun p : {f : E // ρ.used f} => p.1) (hρTree.2.1 hend)
        subst he12; rfl
      · exfalso
        have hend : ρ.toMultigraph.ends ⟨e₁, hed1F⟩ = ρ.toMultigraph.ends ⟨e₂, hed2F.1⟩ := by
          simp only [Quasigraph.toMultigraph]
          exact (finsetPairSym2_eq_iff _ _).mpr (h1.trans h2.symm)
        have he12 : e₁ = e₂ := congrArg (fun p : {f : E // ρ.used f} => p.1) (hρTree.2.1 hend)
        subst he12; omega
      · exfalso
        have hend : ρ.toMultigraph.ends ⟨e₁, hed1F.1⟩ = ρ.toMultigraph.ends ⟨e₂, hed2F⟩ := by
          simp only [Quasigraph.toMultigraph]
          exact (finsetPairSym2_eq_iff _ _).mpr (h1.trans h2.symm)
        have he12 : e₁ = e₂ := congrArg (fun p : {f : E // ρ.used f} => p.1) (hρTree.2.1 hend)
        subst he12; omega
      · have hend : ρ.toMultigraph.ends ⟨e₁, hed1F.1⟩ = ρ.toMultigraph.ends ⟨e₂, hed2F.1⟩ := by
          simp only [Quasigraph.toMultigraph]
          exact (finsetPairSym2_eq_iff _ _).mpr (h1.trans h2.symm)
        have he12 : e₁ = e₂ := congrArg (fun p : {f : E // ρ.used f} => p.1) (hρTree.2.1 hend)
        subst he12
        simp only [Hypergraph3.expand, Sym2.mem_iff] at hed1V hed2V
        have hw1v : v = w₁ := by
          rcases hed1V with h | h; exact Sum.inl.inj h; exact absurd h Sum.inl_ne_inr
        have hw2v : v = w₂ := by
          rcases hed2V with h | h; exact Sum.inl.inj h; exact absurd h Sum.inl_ne_inr
        subst hw1v; subst hw2v; rfl
    · rw [SimpleGraph.mem_neighborFinset] at hu
      obtain ⟨hvu, e, hve, hue⟩ := hu
      have heu : ρ.used e := ⟨v, hve⟩
      have h2ρ := (ρ.used_iff_card_eq_two e).mp heu
      have hrep_e : ρ.rep e = {v, u} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hvu, h2ρ])
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      rcases H.card_verts e with h2 | h3
      · let ed : H.ExpandEdge := Sum.inl ⟨e, h2⟩
        have hed_mem : ed ∈ F_ρ.filter (fun ed => (Sum.inl v : H.ExpandVert) ∈ H.expand.ends ed) := by
          rw [Finset.mem_filter]
          refine ⟨by simp [F_ρ, ed, heu], ?_⟩
          simp only [ed, Hypergraph3.expand, Sym2.mem_map]
          exact ⟨v, (mem_finsetPairSym2 h2 v).mpr (ρ.rep_sub e hve), rfl⟩
        refine ⟨ed, hed_mem, ?_⟩
        have hch := (Classical.choose_spec (hbij_ex ed hed_mem)).2
        dsimp only [ed] at hch
        have hpair_eq : ({v, Classical.choose (hbij_ex ed hed_mem)} : Finset V) = {v, u} :=
          hch.symm.trans hrep_e
        have hu_in : u ∈ ({v, Classical.choose (hbij_ex ed hed_mem)} : Finset V) := by
          rw [hpair_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with h | h; exact absurd h.symm hvu; exact h.symm
      · let ed : H.ExpandEdge := Sum.inr ⟨⟨e, h3⟩, ⟨v, ρ.rep_sub e hve⟩⟩
        have hed_mem : ed ∈ F_ρ.filter (fun ed => (Sum.inl v : H.ExpandVert) ∈ H.expand.ends ed) := by
          rw [Finset.mem_filter]
          exact ⟨by simp [F_ρ, ed, heu, hve], by simp [ed, Hypergraph3.expand]⟩
        refine ⟨ed, hed_mem, ?_⟩
        have hch := (Classical.choose_spec (hbij_ex ed hed_mem)).2
        dsimp only [ed] at hch
        have hpair_eq : ({v, Classical.choose (hbij_ex ed hed_mem)} : Finset V) = {v, u} :=
          hch.symm.trans hrep_e
        have hu_in : u ∈ ({v, Classical.choose (hbij_ex ed hed_mem)} : Finset V) := by
          rw [hpair_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with h | h; exact absurd h.symm hvu; exact h.symm
  have hdeg_Fρ_inr : ∀ e : {e : E // (H.verts e).card = 3},
      H.expand.subDegree F_ρ (Sum.inr e) = if ρ.used e.1 then 2 else 0 := by
    intro ⟨e, h3⟩
    rw [Multigraph.subDegree_eq_card_filter]
    by_cases heu : ρ.used e
    · simp only [heu, ↓reduceIte]
      have h2 := (ρ.used_iff_card_eq_two e).mp heu
      rw [← h2]
      refine Finset.card_bij
        (fun ed hed =>
          match ed with
          | Sum.inl _ => Classical.arbitrary V
          | Sum.inr ⟨_, ⟨v, _⟩⟩ => v)
        (fun ed hed => ?_) (fun ed₁ hed₁ ed₂ hed₂ heq => ?_) (fun v hv => ?_)
      · rw [Finset.mem_filter] at hed
        rcases ed with ⟨f, h2f⟩ | ⟨⟨f, h3f⟩, ⟨v, hv⟩⟩
        · exfalso
          simp only [Hypergraph3.expand, Sym2.mem_map] at hed
          obtain ⟨_, _, h⟩ := hed.2; exact Sum.inl_ne_inr h
        · simp only [F_ρ, Finset.mem_filter, Finset.mem_univ, true_and, Hypergraph3.expand,
            Sym2.mem_iff] at hed
          rcases hed.2 with hbad | hfe
          · exact absurd hbad.symm Sum.inl_ne_inr
          · have : f = e := congrArg Subtype.val (Sum.inr.inj hfe.symm)
            subst this; exact hed.1.2
      · rw [Finset.mem_filter] at hed₁ hed₂
        rcases ed₁ with ⟨f₁, h2₁⟩ | ⟨⟨f₁, h3₁⟩, ⟨v₁, hv₁⟩⟩ <;>
        rcases ed₂ with ⟨f₂, h2₂⟩ | ⟨⟨f₂, h3₂⟩, ⟨v₂, hv₂⟩⟩
        · exfalso; simp only [Hypergraph3.expand, Sym2.mem_map] at hed₁
          obtain ⟨_, _, h⟩ := hed₁.2; exact Sum.inl_ne_inr h
        · exfalso; simp only [Hypergraph3.expand, Sym2.mem_map] at hed₁
          obtain ⟨_, _, h⟩ := hed₁.2; exact Sum.inl_ne_inr h
        · exfalso; simp only [Hypergraph3.expand, Sym2.mem_map] at hed₂
          obtain ⟨_, _, h⟩ := hed₂.2; exact Sum.inl_ne_inr h
        · simp only [Hypergraph3.expand, Sym2.mem_iff] at hed₁ hed₂
          have hf1 : f₁ = e := by
            rcases hed₁.2 with h | h; exact absurd h.symm Sum.inl_ne_inr
            exact congrArg Subtype.val (Sum.inr.inj h.symm)
          have hf2 : f₂ = e := by
            rcases hed₂.2 with h | h; exact absurd h.symm Sum.inl_ne_inr
            exact congrArg Subtype.val (Sum.inr.inj h.symm)
          subst hf1; subst hf2
          dsimp only at heq; subst heq; rfl
      · refine ⟨Sum.inr ⟨⟨e, h3⟩, ⟨v, ρ.rep_sub e hv⟩⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨by simp [F_ρ, heu, hv], by simp [Hypergraph3.expand]⟩
    · simp only [heu, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ed hed
      rw [Finset.mem_filter] at hed
      rcases ed with ⟨f, h2f⟩ | ⟨⟨f, h3f⟩, ⟨v, hv⟩⟩
      · simp only [Hypergraph3.expand, Sym2.mem_map] at hed
        obtain ⟨_, _, h⟩ := hed.2; exact Sum.inl_ne_inr h
      · simp only [F_ρ, Finset.mem_filter, Finset.mem_univ, true_and, Hypergraph3.expand,
          Sym2.mem_iff] at hed
        rcases hed.2 with hbad | hfe
        · exact absurd hbad.symm Sum.inl_ne_inr
        · have : f = e := congrArg Subtype.val (Sum.inr.inj hfe.symm)
          subst this; exact heu hed.1.1
  -- Step 3: Build `F_comp ⊆ H.ExpandEdge` (disjoint from `F_ρ`!) inside `π.complement.expand`!
  let Gc := π.complement.expand.toSimpleGraph π.complement.expand_isLoopless
  -- Target odd-set in `π.complement.expand`: `D := {Sum.inl v | Odd (ρ.simpleGraph.degree v) ≠ (v ∈ X)}`!
  let D : Finset π.complement.ExpandVert := Finset.univ.filter fun w =>
    match w with
    | Sum.inl v => Odd (ρ.simpleGraph.degree v) ↔ v ∉ X
    | Sum.inr _ => False
  -- On every connected component `c : Gc.ConnectedComponent`, `(D ∩ c)` has EVEN cardinality!
  have hEven_comp : ∀ c : Gc.ConnectedComponent,
      Even (Finset.univ.filter fun w : c.supp => w.1 ∈ D).card := by
    intro c
    -- Check whether `c` contains any `Sum.inl v`!
    by_cases hex : ∃ v : V, (Sum.inl v : π.complement.ExpandVert) ∈ c.supp
    · obtain ⟨v₀, hv₀⟩ := hex
      let S := (compPartition π).part v₀
      have hS_mem : S ∈ (compPartition π).parts :=
        (compPartition π).part_mem.mpr (Finset.mem_univ v₀)
      have hEvenS : Even (phiX ρ X S) := hEvenPart S hS_mem
      -- Show `v ∈ S ↔ Sum.inl v ∈ c.supp`!
      have hvS_iff : ∀ v : V, v ∈ S ↔ (Sum.inl v : π.complement.ExpandVert) ∈ c.supp := by
        intro v
        have hmemS := (mem_finpartitionOfEquivOn Finset.univ (compRel π)
          (fun x _ => (compRel_equiv π).refl x)
          (fun _ _ _ _ h => (compRel_equiv π).symm h)
          (fun _ _ _ _ _ _ h1 h2 => (compRel_equiv π).trans h1 h2)).mp hS_mem
        obtain ⟨a₀, _, ha₀⟩ := hmemS
        have hv₀S : v₀ ∈ S := (compPartition π).mem_part_self.mpr (Finset.mem_univ v₀)
        rw [ha₀] at hv₀S ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₀S ⊢
        constructor
        · intro hav
          have hrv : compRel π v₀ v := (compRel_equiv π).trans ((compRel_equiv π).symm hv₀S) hav
          exact (SimpleGraph.ConnectedComponent.eq.mpr hrv).symm.trans hv₀
        · intro hvc
          have hrv : compRel π v₀ v := SimpleGraph.ConnectedComponent.eq.mp (hv₀.trans hvc.symm)
          exact (compRel_equiv π).trans hv₀S hrv
      -- Bijection between `{w : c.supp | w.1 ∈ D}` and `{v ∈ S | Odd (ρ.simpleGraph.degree v) ↔ v ∉ X}`!
      let D_S := S.filter (fun v => Odd (ρ.simpleGraph.degree v) ↔ v ∉ X)
      have hcard_eq : (Finset.univ.filter fun w : c.supp => w.1 ∈ D).card = D_S.card := by
        refine Finset.card_bij
          (fun w hw => match w.1 with | Sum.inl v => v | Sum.inr _ => v₀)
          (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_) (fun v hv => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, D] at hw
          rcases w with ⟨v | _, hwc⟩
          · exact Finset.mem_filter.mpr ⟨(hvS_iff v).mpr hwc, hw⟩
          · exact False.elim hw
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, D] at hw₁ hw₂
          rcases w₁ with ⟨v₁ | _, hwc₁⟩ <;> rcases w₂ with ⟨v₂ | _, hwc₂⟩
          · dsimp only at heq; subst heq; rfl
          · exact False.elim hw₂
          · exact False.elim hw₁
          · exact False.elim hw₁
        · rw [Finset.mem_filter] at hv
          refine ⟨⟨Sum.inl v, (hvS_iff v).mp hv.1⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, D]
          exact hv.2
      rw [hcard_eq]
      -- Show `D_S.card ≡ phiX ρ X S [MOD 2]`!
      have hmod2 : Even D_S.card ↔ Even (phiX ρ X S) := by
        -- Induction on `S : Finset V` for any `f : V → ℕ` and `X : Finset V`!
        have hgen : ∀ A : Finset V,
            Even (A.filter fun v => Odd (ρ.simpleGraph.degree v) ↔ v ∉ X).card ↔
            Even ((∑ v ∈ A, ρ.simpleGraph.degree v) + (A ∩ X).card) := by
          intro A
          induction A using Finset.induction_on with
          | empty => simp
          | @insert a A ha ih =>
            have h1 : ((insert a A).filter fun v => Odd (ρ.simpleGraph.degree v) ↔ v ∉ X).card =
                (A.filter fun v => Odd (ρ.simpleGraph.degree v) ↔ v ∉ X).card +
                  if (Odd (ρ.simpleGraph.degree a) ↔ a ∉ X) then 1 else 0 := by
              rw [Finset.filter_insert]
              split_ifs with h
              · rw [Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)]
              · simp
            have h2 : (∑ v ∈ insert a A, ρ.simpleGraph.degree v) + ((insert a A) ∩ X).card =
                ((∑ v ∈ A, ρ.simpleGraph.degree v) + (A ∩ X).card) +
                  (ρ.simpleGraph.degree a + if a ∈ X then 1 else 0) := by
              rw [Finset.sum_insert ha]
              by_cases hX : a ∈ X
              · simp only [Finset.insert_inter_of_mem hX, Finset.card_insert_of_notMem
                  (fun hm => ha (Finset.mem_inter.mp hm).1), hX, ↓reduceIte]; omega
              · simp only [Finset.insert_inter_of_notMem hX, hX, ↓reduceIte]; omega
            rw [h1, h2, Nat.even_add, Nat.even_add, ih]
            by_cases hda : Even (ρ.simpleGraph.degree a) <;> by_cases haX : a ∈ X
            · have hno : ¬ Odd (ρ.simpleGraph.degree a) := Nat.not_odd_iff_even.mpr hda
              simp [hda, hno, haX, Nat.even_add]
            · have hno : ¬ Odd (ρ.simpleGraph.degree a) := Nat.not_odd_iff_even.mpr hda
              simp [hda, hno, haX]
            · have ho : Odd (ρ.simpleGraph.degree a) := Nat.not_even_iff_odd.mp hda
              have he1 : Even (ρ.simpleGraph.degree a + 1) := by
                obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩
              simp [ho, haX, he1]
            · have ho : Odd (ρ.simpleGraph.degree a) := Nat.not_even_iff_odd.mp hda
              simp [ho, haX, hda]
        exact hgen S
      exact hmod2.mpr hEvenS
    · -- No `Sum.inl v` in `c`, so `{w : c.supp | w.1 ∈ D} = ∅`!
      have hemp : (Finset.univ.filter fun w : c.supp => w.1 ∈ D) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨w, hwc⟩ hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, D] at hw
        cases w with
        | inl v => exact hex ⟨v, hwc⟩
        | inr _ => exact hw
      rw [hemp, Finset.card_empty]; exact ⟨0, rfl⟩
  -- For each component `c : Gc.ConnectedComponent`, pick an `X`-join `Fc ⊆ c.toSimpleGraph.edgeFinset`!
  have hcomp_join : ∀ c : Gc.ConnectedComponent,
      ∃ Fc : Finset (Sym2 c.supp), Fc ⊆ c.toSimpleGraph.edgeFinset ∧
        ∀ w : c.supp, Odd (Fc.filter fun s => w ∈ s).card ↔ w.1 ∈ D := fun c => by
    obtain ⟨Fc, hsub, hdeg⟩ := simpleGraph_exists_X_join c.toSimpleGraph c.connected_toSimpleGraph
      (Finset.univ.filter fun w : c.supp => w.1 ∈ D) (hEven_comp c)
    refine ⟨Fc, hsub, fun w => ?_⟩
    have hw := hdeg w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    convert hw using 2
  choose Fc hFc_sub hFc_deg using hcomp_join
  -- Lift all `Fc` edges to `Sym2 π.complement.ExpandVert`, then pick one concrete edge in `π.complement.ExpandEdge` per simple edge, and embed into `H.ExpandEdge`!
  have : Finite Gc.ConnectedComponent := Finite.of_surjective Gc.connectedComponentMk Quot.exists_rep
  let : Fintype Gc.ConnectedComponent := Fintype.ofFinite _
  let Fs : Finset (Sym2 π.complement.ExpandVert) :=
    Finset.univ.biUnion fun c : Gc.ConnectedComponent => (Fc c).image (Sym2.map Subtype.val)
  have hFs_sub : Fs ⊆ Gc.edgeFinset := by
    intro s hs
    simp only [Fs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hs
    obtain ⟨c, s', hs', rfl⟩ := hs
    have hmem := hFc_sub c hs'
    simp only [SimpleGraph.mem_edgeFinset] at hmem ⊢
    induction s' using Sym2.ind with
    | _ u v =>
      rw [Sym2.map_mk]
      exact hmem
  have hFs_deg : ∀ w : π.complement.ExpandVert,
      Odd (Fs.filter fun s => w ∈ s).card ↔ w ∈ D := by
    intro w
    let c := Gc.connectedComponentMk w
    have hw_in : w ∈ c.supp := rfl
    have hfilt_eq : (Fs.filter fun s => w ∈ s) =
        ((Fc c).filter fun s => (⟨w, hw_in⟩ : c.supp) ∈ s).image (Sym2.map Subtype.val) := by
      ext s
      simp only [Fs, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨c', s', hs', rfl⟩, hw_mem⟩
        obtain ⟨u, hu, huw⟩ := Sym2.mem_map.mp hw_mem
        have hc' : c' = c := u.2.symm.trans (huw ▸ rfl)
        subst hc'
        have hu_eq : u = ⟨w, hw_in⟩ := Subtype.ext huw
        exact ⟨s', ⟨hs', hu_eq ▸ hu⟩, rfl⟩
      · rintro ⟨s', ⟨hs', hu⟩, rfl⟩
        exact ⟨⟨c, s', hs', rfl⟩, Sym2.mem_map.mpr ⟨⟨w, hw_in⟩, hu, rfl⟩⟩
    rw [hfilt_eq, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    exact hFc_deg c ⟨w, hw_in⟩
  -- For each `s ∈ Fs`, pick a concrete edge `ed_s : π.complement.ExpandEdge` with `ends ed_s = s`!
  have hlift_ex : ∀ s : Fs, ∃ ed : π.complement.ExpandEdge, π.complement.expand.ends ed = s.1 := by
    intro ⟨s, hs⟩
    have hm := SimpleGraph.mem_edgeFinset.mp (hFs_sub hs)
    induction s using Sym2.ind with
    | _ a b => exact hm
  -- Embed `π.complement.ExpandEdge` into `H.ExpandEdge` (all mapped edges have `¬ π.used e`, hence `¬ ρ.used e`!)
  let embEdge : π.complement.ExpandEdge → H.ExpandEdge
    | Sum.inl ⟨⟨e, _⟩, h2⟩ => Sum.inl ⟨e, h2⟩
    | Sum.inr ⟨⟨⟨e, _⟩, h3⟩, ⟨v, hv⟩⟩ => Sum.inr ⟨⟨e, h3⟩, ⟨v, hv⟩⟩
  let embVert : π.complement.ExpandVert → H.ExpandVert
    | Sum.inl v => Sum.inl v
    | Sum.inr ⟨⟨e, _⟩, h3⟩ => Sum.inr ⟨e, h3⟩
  have hembVert_inj : Function.Injective embVert := by
    intro a b h
    rcases a with v₁ | ⟨⟨e₁, _⟩, h3₁⟩ <;> rcases b with v₂ | ⟨⟨e₂, _⟩, h3₂⟩
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h.symm Sum.inl_ne_inr
    · have : e₁ = e₂ := congrArg Subtype.val (Sum.inr.inj h)
      subst this; rfl
  have hembEdge_ends : ∀ ed : π.complement.ExpandEdge,
      H.expand.ends (embEdge ed) = Sym2.map embVert (π.complement.expand.ends ed) := by
    rintro (⟨⟨e, hun⟩, h2⟩ | ⟨⟨⟨e, hun⟩, h3⟩, ⟨v, hv⟩⟩)
    · simp only [embEdge, Hypergraph3.expand, Quasigraph.complement]
      rfl
    · simp only [embEdge, Hypergraph3.expand, Sym2.map_mk, embVert]
  let F_comp : Finset H.ExpandEdge :=
    (Finset.univ : Finset Fs).image (fun s => embEdge (Classical.choose (hlift_ex s)))
  -- `F_ρ` and `F_comp` are DISJOINT!
  have hdisj_F : Disjoint F_ρ F_comp := by
    rw [Finset.disjoint_left]
    intro ed hed1 hed2
    simp only [F_comp, Finset.mem_image, Finset.mem_univ, true_and] at hed2
    obtain ⟨s, rfl⟩ := hed2
    simp only [F_ρ, Finset.mem_filter, Finset.mem_univ, true_and] at hed1
    cases hch : Classical.choose (hlift_ex s) with
    | inl x =>
      rcases x with ⟨⟨e, hun⟩, h2⟩
      simp only [hch, embEdge] at hed1
      exact hun ((hused_iff e).mp hed1)
    | inr x =>
      rcases x with ⟨⟨⟨e, hun⟩, h3⟩, ⟨v, hv⟩⟩
      simp only [hch, embEdge] at hed1
      exact hun ((hused_iff e).mp hed1.1)
  -- Degrees of `F_comp`:
  have hFcomp_ends_bij : ∀ w : H.ExpandVert,
      (F_comp.filter fun ed => w ∈ H.expand.ends ed).card =
        if h : ∃ w₀ : π.complement.ExpandVert, embVert w₀ = w then
          (Fs.filter fun s => Classical.choose h ∈ s).card
        else 0 := by
    intro w
    split_ifs with hex
    · set w₀ := Classical.choose hex
      have hw₀ : embVert w₀ = w := Classical.choose_spec hex
      refine Finset.card_bij
        (fun ed hed =>
          -- Map `embEdge (choose (hlift_ex s))` to `s.1`!
          -- Wait: since `H.expand.ends (embEdge (choose (hlift_ex s))) = Sym2.map embVert s.1`,
          -- `s.1` is UNIQUELY determined by `ed`!
          Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hed).1) |>.1)
        (fun ed hed => ?_) (fun ed₁ hed₁ ed₂ hed₂ heq => ?_) (fun s hs => ?_)
      · rw [Finset.mem_filter] at hed
        set s := Classical.choose (Finset.mem_image.mp hed.1)
        have hs_spec := (Finset.mem_image.mp hed.1 |> Classical.choose_spec).2
        rw [Finset.mem_filter]
        refine ⟨s.2, ?_⟩
        have hmem := hed.2
        rw [← hs_spec, hembEdge_ends, Classical.choose_spec (hlift_ex s), ← hw₀] at hmem
        obtain ⟨u, hu, huw⟩ := Sym2.mem_map.mp hmem
        exact (hembVert_inj huw) ▸ hu
      · have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hed₁).1 |> Classical.choose_spec).2
        have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hed₂).1 |> Classical.choose_spec).2
        have hseq : Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hed₁).1) =
            Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hed₂).1) := Subtype.ext heq
        rw [← h1, ← h2, hseq]
      · rw [Finset.mem_filter] at hs
        let sf : Fs := ⟨s, hs.1⟩
        let ed := embEdge (Classical.choose (hlift_ex sf))
        have hed_F : ed ∈ F_comp := Finset.mem_image.mpr ⟨sf, Finset.mem_univ _, rfl⟩
        have hed_w : w ∈ H.expand.ends ed := by
          rw [hembEdge_ends, Classical.choose_spec (hlift_ex sf), ← hw₀]
          exact Sym2.mem_map.mpr ⟨w₀, hs.2, rfl⟩
        refine ⟨ed, Finset.mem_filter.mpr ⟨hed_F, hed_w⟩, ?_⟩
        -- Show `s'` picked from `ed` equals `s` by comparing `H.expand.ends`!
        have hs'_eq := (Finset.mem_image.mp hed_F |> Classical.choose_spec).2
        have hend_eq : Sym2.map embVert (Classical.choose (Finset.mem_image.mp hed_F)).1 =
            Sym2.map embVert s := by
          have h1 := hembEdge_ends (Classical.choose (hlift_ex (Classical.choose (Finset.mem_image.mp hed_F))))
          rw [Classical.choose_spec (hlift_ex _)] at h1
          have h2 := hembEdge_ends (Classical.choose (hlift_ex sf))
          rw [Classical.choose_spec (hlift_ex sf)] at h2
          rw [← h1, hs'_eq, h2]
        exact Sym2.map.injective hembVert_inj hend_eq
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ed hed
      rw [Finset.mem_filter] at hed
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hed.1
      rw [hembEdge_ends, Sym2.mem_map] at hed
      obtain ⟨w₀, _, hw₀⟩ := hed.2
      exact hex ⟨w₀, hw₀⟩
  -- Step 4: Set `F := F_ρ ∪ F_comp` and `S := (Sum.inl '' V) ∪ {Sum.inr e | ∃ ed ∈ F, Sum.inr e ∈ ends ed}`!
  let F : Finset H.ExpandEdge := F_ρ ∪ F_comp
  let W_inl : Finset H.ExpandVert := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let S : Finset H.ExpandVert :=
    W_inl ∪ Finset.univ.filter (fun w : H.ExpandVert => ∃ ed ∈ F, w ∈ H.expand.ends ed)
  refine ⟨S, F, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.subset_union_left
  · inhabit V
    exact ⟨Sum.inl default, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨default, Finset.mem_univ _, rfl⟩)⟩
  · intro ed hed w hw
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ed, hed, hw⟩)
  · -- Connectivity of `(S, F)`:
    -- First, every `Sum.inl u` reaches `Sum.inl v` using edges in `F_ρ ⊆ F` (since `ρ.simpleGraph.Connected`)!
    have hinl_conn : ∀ u v : V,
        Relation.ReflTransGen
          (fun a b : H.ExpandVert => a ∈ S ∧ b ∈ S ∧ ∃ ed ∈ F, H.expand.ends ed = s(a, b))
          (Sum.inl u) (Sum.inl v) := by
      have hρConn : ρ.simpleGraph.Connected := by
        rw [← ρ.toMultigraph_toSimpleGraph]; exact hρTree.1
      intro u v
      obtain ⟨w⟩ := hρConn u v
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | @cons a b c hadj _ ih =>
        refine Relation.ReflTransGen.trans ?_ ih
        obtain ⟨hab, e, hae, hbe⟩ := hadj
        have haS : (Sum.inl a : H.ExpandVert) ∈ S :=
          Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        have hbS : (Sum.inl b : H.ExpandVert) ∈ S :=
          Finset.mem_union_left _ (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩)
        have heu : ρ.used e := ⟨a, hae⟩
        rcases H.card_verts e with h2 | h3
        · have hveq : H.verts e = {a, b} := by
            symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hab, h2])
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact ρ.rep_sub e hae; exact ρ.rep_sub e hbe
          have hedF : (Sum.inl ⟨e, h2⟩ : H.ExpandEdge) ∈ F :=
            Finset.mem_union_left _ (by simp [F_ρ, heu])
          exact Relation.ReflTransGen.single ⟨haS, hbS, Sum.inl ⟨e, h2⟩, hedF, by
            simp only [Hypergraph3.expand, finsetPairSym2_eq_mk h2 hveq, Sym2.map_mk]⟩
        · let ed1 : H.ExpandEdge := Sum.inr ⟨⟨e, h3⟩, ⟨a, ρ.rep_sub e hae⟩⟩
          let ed2 : H.ExpandEdge := Sum.inr ⟨⟨e, h3⟩, ⟨b, ρ.rep_sub e hbe⟩⟩
          have hed1F : ed1 ∈ F := Finset.mem_union_left _ (by simp [F_ρ, ed1, heu, hae])
          have hed2F : ed2 ∈ F := Finset.mem_union_left _ (by simp [F_ρ, ed2, heu, hbe])
          have heS : (Sum.inr ⟨e, h3⟩ : H.ExpandVert) ∈ S :=
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ed1, hed1F,
              by simp [ed1, Hypergraph3.expand]⟩)
          exact (Relation.ReflTransGen.single ⟨haS, heS, ed1, hed1F, rfl⟩).trans
            (Relation.ReflTransGen.single ⟨heS, hbS, ed2, hed2F, Sym2.eq_swap⟩)
    -- Second, every `w ∈ S` connects to some `Sum.inl v` in 0 or 1 step!
    have hto_inl : ∀ w ∈ S, ∃ v : V,
        Relation.ReflTransGen
          (fun a b : H.ExpandVert => a ∈ S ∧ b ∈ S ∧ ∃ ed ∈ F, H.expand.ends ed = s(a, b))
          w (Sum.inl v) := by
      intro w hw
      cases w with
      | inl v => exact ⟨v, Relation.ReflTransGen.refl⟩
      | inr e =>
        simp only [S, W_inl, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and] at hw
        rcases hw with ⟨_, hbad⟩ | ⟨ed, hedF, hmem⟩
        · exact absurd hbad Sum.inl_ne_inr
        · rcases ed with ⟨f, h2f⟩ | ⟨f, ⟨v, hv⟩⟩
          · exfalso; simp only [Hypergraph3.expand, Sym2.mem_map] at hmem
            obtain ⟨_, _, h⟩ := hmem; exact Sum.inl_ne_inr h
          · simp only [Hypergraph3.expand, Sym2.mem_iff] at hmem
            rcases hmem with hbad | heq
            · exact absurd hbad.symm Sum.inl_ne_inr
            · have hfe : f = e := (Sum.inr.inj heq).symm
              subst hfe
              have hvS : (Sum.inl v : H.ExpandVert) ∈ S :=
                Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩)
              have heS : (Sum.inr f : H.ExpandVert) ∈ S :=
                Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Sum.inr ⟨f, ⟨v, hv⟩⟩, hedF, by simp [Hypergraph3.expand]⟩)
              exact ⟨v, Relation.ReflTransGen.single ⟨heS, hvS, Sum.inr ⟨f, ⟨v, hv⟩⟩, hedF, Sym2.eq_swap⟩⟩
    have hsym_step : ∀ {a b : H.ExpandVert},
        Relation.ReflTransGen
          (fun x y : H.ExpandVert => x ∈ S ∧ y ∈ S ∧ ∃ ed ∈ F, H.expand.ends ed = s(x, y)) a b →
        Relation.ReflTransGen
          (fun x y : H.ExpandVert => x ∈ S ∧ y ∈ S ∧ ∃ ed ∈ F, H.expand.ends ed = s(x, y)) b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        exact Relation.ReflTransGen.head ⟨hs.2.1, hs.1, by
          obtain ⟨ed, hed, hEq⟩ := hs.2.2; exact ⟨ed, hed, hEq.trans Sym2.eq_swap⟩⟩ ih
    intro u hu v hv
    obtain ⟨u', hu'⟩ := hto_inl u hu
    obtain ⟨v', hv'⟩ := hto_inl v hv
    exact (hu'.trans (hinl_conn u' v')).trans (hsym_step hv')
  · -- Parity condition: `∀ w : H.ExpandVert, Odd (H.expand.subDegree F w) ↔ w ∈ X.map Sum.inl`!
    intro w
    have hdeg_add : H.expand.subDegree F w = H.expand.subDegree F_ρ w + H.expand.subDegree F_comp w := by
      simp only [Multigraph.subDegree_eq_card_filter, F, Finset.filter_union]
      exact Finset.card_union_of_disjoint
        (hdisj_F.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [hdeg_add, Nat.odd_add]
    cases w with
    | inl v =>
      rw [hdeg_Fρ_inl v, Multigraph.subDegree_eq_card_filter, hFcomp_ends_bij (Sum.inl v)]
      have hex : ∃ w₀ : π.complement.ExpandVert, embVert w₀ = Sum.inl v := ⟨Sum.inl v, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hch : Classical.choose hex = Sum.inl v := hembVert_inj (Classical.choose_spec hex)
      rw [hch, ← Nat.not_odd_iff_even, hFs_deg (Sum.inl v)]
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
      tauto
    | inr e =>
      rw [hdeg_Fρ_inr e, Multigraph.subDegree_eq_card_filter, hFcomp_ends_bij (Sum.inr e)]
      have hnot_in_X : (Sum.inr e : H.ExpandVert) ∉ X.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        simp
      simp only [hnot_in_X, iff_false]
      have hev1 : ¬ Odd (if ρ.used e.1 then 2 else 0) := by
        split_ifs <;> decide
      have hev2 : Even (if h : ∃ w₀ : π.complement.ExpandVert, embVert w₀ = Sum.inr e then
          (Fs.filter fun s => Classical.choose h ∈ s).card else 0) := by
        rw [← Nat.not_odd_iff_even]
        split_ifs with hex
        · rw [hFs_deg]
          have hch_inr : ∃ e₀, Classical.choose hex = Sum.inr e₀ := by
            cases h : Classical.choose hex with
            | inl v =>
              have := Classical.choose_spec hex
              rw [h] at this; exact absurd this Sum.inl_ne_inr
            | inr e₀ => exact ⟨e₀, rfl⟩
          obtain ⟨e₀, he₀⟩ := hch_inr
          rw [he₀]; simp [D]
        · decide
      exact fun hiff => hev1 (hiff.mpr hev2)

end MainEvenJoin

end KaiserVrana
