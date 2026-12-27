module

public import KaiserVrana.Defs
public import KaiserVrana.AntiConn
public import KaiserVrana.Skeletal
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
# Spanning Anticonnected Quasitrees (Kaiser–Vrána 2012, Theorem 4 & Section 9)

This module proves:
1. Forest edge-count identities for acyclic simple graphs and loopless multigraphs.
2. Contraction preserves acyclicity and lifts connectedness back to `π` when `P` is `π`-solid.
3. For any hyperacyclic `3`-hypergraph `K`, its expansion `Gr(K)` is an acyclic multigraph,
   so `m₂(K) + 2 m₃(K) + 1 ≤ |V(K)|`, with equality iff `Gr(K)` is connected; when applied to
   `overline(π / P)` for a `π`-solid partition `P`, connectedness of `Gr(overline(π / P))`
   implies `AnticonnectedOn H π Finset.univ`.
4. **Unified deficit counting theorem (`exists_anticonnected_quasitree_of_deficit`):**
   If `H` is `4`-edge-connected with no `3`-hyperedge in a `4`-edge-cut, and `H'` is a
   `3`-hypergraph on the same vertex set with degree-sum deficit `d ≤ 5` relative to `H` on
   every nontrivial partition `P` and whose `3`-hyperedges in `H'/P` only touch classes of
   degree `≥ 5` in `H/P`, then `H'` admits an anticonnected quasitree.
5. **Theorem 4 (`kaiser_vrana_spanning_quasitree`):** Special case `H' = H`, `d = 0`.
-/

namespace KaiserVrana

/-! ### Forest edge-count identities -/

section ForestCount

/-- For any acyclic finite simple graph `G` on `V`,
`|E(G)| + |π₀(G)| = |V|`. -/
theorem isAcyclic_card_edgeFinset_add_card_connectedComponent
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.ConnectedComponent] (hAcyc : G.IsAcyclic) :
    G.edgeFinset.card + Fintype.card G.ConnectedComponent = Fintype.card V := by
  classical
  have htree : ∀ c : G.ConnectedComponent,
      c.toSimpleGraph.edgeFinset.card + 1 = Fintype.card c.supp := fun c =>
    (hAcyc.isTree_connectedComponent c).card_edgeFinset
  have hsum_eq :
      (∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card) +
        Fintype.card G.ConnectedComponent =
      ∑ c : G.ConnectedComponent, Fintype.card c.supp := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun c _ => htree c)
  have hverts : (∑ c : G.ConnectedComponent, Fintype.card c.supp) = Fintype.card V := by
    have hbij := Fintype.card_sigma (α := fun c : G.ConnectedComponent => c.supp)
    rw [← hbij]
    refine Fintype.card_congr
      { toFun := fun ⟨_, v, _⟩ => v
        invFun := fun v => ⟨G.connectedComponentMk v, v, rfl⟩
        left_inv := fun ⟨c, v, hv⟩ => by subst hv; rfl
        right_inv := fun _ => rfl }
  have hedges : (∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card) =
      G.edgeFinset.card := by
    have hsig := Finset.card_sigma (s := (Finset.univ : Finset G.ConnectedComponent))
      (t := fun c => c.toSimpleGraph.edgeFinset)
    rw [← hsig]
    refine Finset.card_bij
      (fun p _ => Sym2.map Subtype.val p.2)
      (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun e he => ?_)
    · simp only [Finset.mem_sigma, SimpleGraph.mem_edgeFinset] at hp ⊢
      rcases p with ⟨c, e⟩
      induction e using Sym2.ind with
      | _ u v =>
        simpa [SimpleGraph.ConnectedComponent.toSimpleGraph] using hp.2
    · simp only [Finset.mem_sigma, SimpleGraph.mem_edgeFinset] at hp₁ hp₂
      rcases p₁ with ⟨c₁, e₁⟩; rcases p₂ with ⟨c₂, e₂⟩
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
          have hc : c₁ = c₂ := by
            rcases heq with ⟨hu, _⟩ | ⟨hu, _⟩
            · exact u₁.2.symm.trans (hu ▸ u₂.2)
            · exact u₁.2.symm.trans (hu ▸ v₂.2)
          subst hc
          congr 1
          rw [Sym2.eq_iff]
          rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩
          · exact Or.inr ⟨Subtype.ext hu, Subtype.ext hv⟩
    · simp only [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := he
        let c := G.connectedComponentMk u
        have hu : u ∈ c.supp := rfl
        have hv : v ∈ c.supp := (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
        refine ⟨⟨c, s(⟨u, hu⟩, ⟨v, hv⟩)⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, SimpleGraph.mem_edgeFinset]
        exact ⟨Finset.mem_univ _, hadj⟩
  omega

/-- An acyclic finite simple graph on a nonempty vertex set satisfies `|E(G)| + 1 ≤ |V|`. -/
theorem isAcyclic_card_edgeFinset_add_one_le
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hAcyc : G.IsAcyclic) :
    G.edgeFinset.card + 1 ≤ Fintype.card V := by
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have h := isAcyclic_card_edgeFinset_add_card_connectedComponent G hAcyc
  have hpos : 1 ≤ Fintype.card G.ConnectedComponent := by
    inhabit V
    exact Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk default⟩
  omega

/-- An acyclic finite simple graph on any (possibly empty) vertex set satisfies `|E(G)| ≤ |V|`. -/
theorem isAcyclic_card_edgeFinset_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hAcyc : G.IsAcyclic) :
    G.edgeFinset.card ≤ Fintype.card V := by
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have h := isAcyclic_card_edgeFinset_add_card_connectedComponent G hAcyc
  omega

/-- An acyclic finite simple graph on a nonempty vertex set is connected iff `|E(G)| + 1 = |V|`. -/
theorem isAcyclic_connected_iff_card_edgeFinset_add_one
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hAcyc : G.IsAcyclic) :
    G.Connected ↔ G.edgeFinset.card + 1 = Fintype.card V := by
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have h := isAcyclic_card_edgeFinset_add_card_connectedComponent G hAcyc
  constructor
  · intro hconn
    have hsub : Subsingleton G.ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      induction c₁ using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        induction c₂ using SimpleGraph.ConnectedComponent.ind with
        | _ v => exact SimpleGraph.ConnectedComponent.eq.mpr (hconn u v)
    have hcard1 : Fintype.card G.ConnectedComponent = 1 := by
      inhabit V
      let : Unique G.ConnectedComponent :=
        ⟨⟨G.connectedComponentMk default⟩, fun c => hsub.elim c _⟩
      exact Fintype.card_unique
    omega
  · intro heq
    have hcard1 : Fintype.card G.ConnectedComponent = 1 := by omega
    have hsub : Subsingleton G.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨fun u v => ?_⟩
    exact SimpleGraph.ConnectedComponent.eq.mp (hsub.elim _ _)

/-- For any loopless acyclic multigraph `M`, `|E(M)| = |E(M.toSimpleGraph)|`. -/
theorem Multigraph.card_edges_eq_toSimpleGraph {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (M : Multigraph V E) (hL : M.IsLoopless) [DecidableRel (M.toSimpleGraph hL).Adj]
    (hAcyc : M.IsAcyclic hL) :
    Fintype.card E = (M.toSimpleGraph hL).edgeFinset.card := by
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun e _ => M.ends e) (fun e _ => ?_) (fun e₁ _ e₂ _ h => hAcyc.1 h)
    (fun s hs => ?_)
  · simp only [SimpleGraph.mem_edgeFinset]
    induction h : M.ends e using Sym2.ind with
    | _ u v =>
      exact ⟨e, h⟩
  · simp only [SimpleGraph.mem_edgeFinset] at hs
    induction s using Sym2.ind with
    | _ u v =>
      obtain ⟨e, he⟩ := hs
      exact ⟨e, Finset.mem_univ _, he⟩

/-- A loopless acyclic multigraph on a nonempty vertex set satisfies `|E| + 1 ≤ |V|`. -/
theorem Multigraph.card_edges_add_one_le {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] (M : Multigraph V E) (hL : M.IsLoopless) (hAcyc : M.IsAcyclic hL) :
    Fintype.card E + 1 ≤ Fintype.card V := by
  classical
  rw [M.card_edges_eq_toSimpleGraph hL hAcyc]
  exact isAcyclic_card_edgeFinset_add_one_le (M.toSimpleGraph hL) hAcyc.2

/-- A loopless acyclic multigraph on a nonempty vertex set is connected iff `|E| + 1 = |V|`. -/
theorem Multigraph.isConnected_iff_card_edges_add_one {V E : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype E] (M : Multigraph V E) (hL : M.IsLoopless) (hAcyc : M.IsAcyclic hL) :
    M.IsConnected hL ↔ Fintype.card E + 1 = Fintype.card V := by
  classical
  rw [M.card_edges_eq_toSimpleGraph hL hAcyc]
  exact isAcyclic_connected_iff_card_edgeFinset_add_one (M.toSimpleGraph hL) hAcyc.2

end ForestCount

/-! ### Contraction acyclicity and connectedness lifting -/

section ContractAcyclic

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
/-- Helper: if `e` crosses `P` with `(π.contract P).rep ⟨e, hc⟩ = {A, B}` (`A ≠ B`),
then `π.rep e = {u, v}` for unique `u ∈ A`, `v ∈ B` with `u ∈ π.rep e`, `v ∈ π.rep e`. -/
private theorem exists_endpoints_of_contract_adj {H : Hypergraph3 V E} {π : Quasigraph H}
    {P : VPart V} {A B : {C : Finset V // C ∈ P.parts}}
    (hadj : (π.contract P).simpleGraph.Adj A B) :
    ∃ (e : {e : E // Crosses P (H.verts e)}) (u v : V),
      (π.contract P).used e ∧ π.used e.1 ∧ u ∈ π.rep e.1 ∧ v ∈ π.rep e.1 ∧
      u ∈ A.1 ∧ v ∈ B.1 ∧ u ≠ v ∧ π.rep e.1 = {u, v} := by
  obtain ⟨hAB, e, hAe, hBe⟩ := hadj
  have hc_rep : Crosses P (π.rep e.1) := by
    by_contra hnc
    simp [Quasigraph.contract, hnc] at hAe
  simp only [Quasigraph.contract, hc_rep, ↓reduceIte, imageParts, Finset.mem_filter,
    Finset.mem_attach, true_and] at hAe hBe
  obtain ⟨u, hu⟩ := hAe
  obtain ⟨v, hv⟩ := hBe
  simp only [Finset.mem_inter] at hu hv
  have huv : u ≠ v := fun h => hAB (Subtype.ext (P.eq_of_mem_parts A.2 B.2 hu.2 (h ▸ hv.2)))
  have he_used : π.used e.1 := ⟨u, hu.1⟩
  have h2 := (π.used_iff_card_eq_two e.1).mp he_used
  have hrep : π.rep e.1 = {u, v} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair huv, h2])
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exact hu.1; exact hv.1
  have hce_used : (π.contract P).used e := ⟨A, by
    simp only [Quasigraph.contract, hc_rep, ↓reduceIte, imageParts, Finset.mem_filter,
      Finset.mem_attach, true_and]
    exact ⟨u, Finset.mem_inter.mpr hu⟩⟩
  exact ⟨e, u, v, hce_used, he_used, hu.1, hv.1, hu.2, hv.2, huv, hrep⟩

omit [Fintype E] [DecidableEq E] in
/-- Helper: `ConnectedOn π A` gives reachability in `π.simpleGraph.deleteEdges {s(u₀, v₀)}`
whenever `u₀ ∈ A₀, v₀ ∈ B₀` with `A₀ ≠ B₀` (since edges inside `A` cannot equal `s(u₀, v₀)`). -/
private theorem reachable_deleteEdge_of_connectedOn {H : Hypergraph3 V E} {π : Quasigraph H}
    {P : VPart V} {A A₀ B₀ : Finset V} (hA : A ∈ P.parts) (hA₀ : A₀ ∈ P.parts) (hB₀ : B₀ ∈ P.parts)
    (hAB₀ : A₀ ≠ B₀) {u₀ v₀ : V} (hu₀ : u₀ ∈ A₀) (hv₀ : v₀ ∈ B₀)
    (hconn : ConnectedOn π A) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    (π.simpleGraph.deleteEdges {s(u₀, v₀)}).Reachable x y := by
  have hpath := hconn.2 x hx y hy
  clear hy
  induction hpath with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail z₁ z₂ _ hs ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ⟨hs.2.2, ?_⟩)
    intro heq
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at heq
    rcases heq with ⟨heq, _⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hAB₀ ((P.eq_of_mem_parts hA₀ hA hu₀ hs.1).trans (P.eq_of_mem_parts hA hB₀ hs.2.1 hv₀))
    · exact hAB₀ ((P.eq_of_mem_parts hA₀ hA hu₀ hs.2.1).trans (P.eq_of_mem_parts hA hB₀ hs.1 hv₀))

omit [Fintype E] in
/-- If `π` is acyclic and `P` is `π`-solid, then `π.contract P` is acyclic! -/
theorem Quasigraph.contract_isAcyclic {H : Hypergraph3 V E} {π : Quasigraph H} {P : VPart V}
    (hAcyc : π.IsAcyclic) (hSolid : IsSolid H π P) :
    (π.contract P).IsAcyclic := by
  have hSGAcyc : π.simpleGraph.IsAcyclic := by
    rw [← π.toMultigraph_toSimpleGraph]; exact hAcyc.2
  have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hSGAcyc
  refine ⟨?_, ?_⟩
  · -- Part 1: `(π.contract P).toMultigraph.ends` is injective.
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hend
    by_contra hne_sub
    have hne : e₁.1 ≠ e₂.1 := fun h => hne_sub (Subtype.ext (Subtype.ext h))
    have hrep_eq : (π.contract P).rep e₁ = (π.contract P).rep e₂ := by
      simp only [Quasigraph.toMultigraph] at hend
      exact (finsetPairSym2_eq_iff _ _).mp hend
    have h2 := ((π.contract P).used_iff_card_eq_two e₁).mp he₁
    obtain ⟨A, B, hAB, hrep₁⟩ := Finset.card_eq_two.mp h2
    have hAB_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    have extract : ∀ e : {e : E // Crosses P (H.verts e)}, (π.contract P).rep e = {A, B} →
        ∃ u v, π.used e.1 ∧ u ∈ π.rep e.1 ∧ v ∈ π.rep e.1 ∧ u ∈ A.1 ∧ v ∈ B.1 ∧
          u ≠ v ∧ π.rep e.1 = {u, v} := by
      intro e hrep
      have hc : Crosses P (π.rep e.1) := by
        by_contra hnc
        have hA : A ∈ (π.contract P).rep e := by rw [hrep]; exact Finset.mem_insert_self _ _
        simp [Quasigraph.contract, hnc] at hA
      have hA : A ∈ imageParts P (π.rep e.1) := by
        have : A ∈ (π.contract P).rep e := by rw [hrep]; exact Finset.mem_insert_self _ _
        simpa [Quasigraph.contract, hc] using this
      have hB : B ∈ imageParts P (π.rep e.1) := by
        have : B ∈ (π.contract P).rep e := by
          rw [hrep]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simpa [Quasigraph.contract, hc] using this
      simp only [imageParts, Finset.mem_filter, Finset.mem_attach, true_and] at hA hB
      obtain ⟨u, hu⟩ := hA; obtain ⟨v, hv⟩ := hB
      simp only [Finset.mem_inter] at hu hv
      have huv : u ≠ v := fun h => hAB_val (P.eq_of_mem_parts A.2 B.2 hu.2 (h ▸ hv.2))
      have heu : π.used e.1 := ⟨u, hu.1⟩
      have h2e := (π.used_iff_card_eq_two e.1).mp heu
      have hrepe : π.rep e.1 = {u, v} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair huv, h2e])
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hu.1; exact hv.1
      exact ⟨u, v, heu, hu.1, hv.1, hu.2, hv.2, huv, hrepe⟩
    obtain ⟨u₁, v₁, hu₁e, hu₁r, hv₁r, hu₁A, hv₁B, huv₁, hrep_e₁⟩ := extract e₁ hrep₁
    obtain ⟨u₂, v₂, hu₂e, hu₂r, hv₂r, hu₂A, hv₂B, huv₂, hrep_e₂⟩ := extract e₂ (hrep_eq.symm.trans hrep₁)
    -- If `s(u₁, v₁) = s(u₂, v₂)`, then `π.toMultigraph.ends` isn't injective!
    by_cases hseq : s(u₁, v₁) = s(u₂, v₂)
    · have hend1 : π.toMultigraph.ends ⟨e₁.1, hu₁e⟩ = s(u₁, v₁) :=
        finsetPairSym2_eq_mk ((π.used_iff_card_eq_two e₁.1).mp hu₁e) hrep_e₁
      have hend2 : π.toMultigraph.ends ⟨e₂.1, hu₂e⟩ = s(u₂, v₂) :=
        finsetPairSym2_eq_mk ((π.used_iff_card_eq_two e₂.1).mp hu₂e) hrep_e₂
      have hinj := hAcyc.1 (hend1.trans (hseq.trans hend2.symm))
      exact hne (congrArg (fun x : {e : E // π.used e} => x.1) hinj)
    · -- Otherwise `u₁ → u₂` in `A`, `u₂ → v₂` via `e₂`, `v₂ → v₁` in `B` avoids `s(u₁, v₁)`!
      have hadj1 : π.simpleGraph.Adj u₁ v₁ := ⟨huv₁, e₁.1, hu₁r, hv₁r⟩
      have hadj2 : π.simpleGraph.Adj u₂ v₂ := ⟨huv₂, e₂.1, hu₂r, hv₂r⟩
      have hreachA := reachable_deleteEdge_of_connectedOn A.2 A.2 B.2 hAB_val hu₁A hv₁B
        (hSolid A.1 A.2).1 hu₁A hu₂A
      have hreachB := reachable_deleteEdge_of_connectedOn B.2 A.2 B.2 hAB_val hu₁A hv₁B
        (hSolid B.1 B.2).1 hv₂B hv₁B
      have hstep2 : (π.simpleGraph.deleteEdges {s(u₁, v₁)}).Reachable u₂ v₂ :=
        SimpleGraph.Adj.reachable ⟨hadj2, by simp [Ne.symm hseq]⟩
      have hreach_del : (π.simpleGraph.deleteEdges {s(u₁, v₁)}).Reachable u₁ v₁ :=
        (hreachA.trans hstep2).trans hreachB
      exact SimpleGraph.isBridge_iff.mp (hbridge hadj1) hreach_del
  · -- Part 2: `(π.contract P).toMultigraph.toSimpleGraph` is acyclic.
    rw [(π.contract P).toMultigraph_toSimpleGraph]
    intro A₀ p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ A₁ _ hadj₀ q =>
      obtain ⟨e₀, u₀, v₀, _, _, hu₀r, hv₀r, hu₀A₀, hv₀A₁, huv₀, _⟩ :=
        exists_endpoints_of_contract_adj hadj₀
      have hA₀A₁ : A₀.1 ≠ A₁.1 := fun h => hadj₀.ne (Subtype.ext h)
      have hnot_mem : s(A₀, A₁) ∉ q.edges := by
        have hnd := hp.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      -- Lift the remaining walk `q : Walk A₁ A₀` to reachability in `π.simpleGraph.deleteEdges {s(u₀, v₀)}`!
      have hlift : ∀ {X Y : {C : Finset V // C ∈ P.parts}}
          (r : (π.contract P).simpleGraph.Walk X Y),
          s(A₀, A₁) ∉ r.edges →
          ∀ x ∈ X.1, ∀ y ∈ Y.1,
            (π.simpleGraph.deleteEdges {s(u₀, v₀)}).Reachable x y := by
        intro X Y r
        induction r with
        | @nil X =>
          intro _ x hx y hy
          exact reachable_deleteEdge_of_connectedOn X.2 A₀.2 A₁.2 hA₀A₁ hu₀A₀ hv₀A₁
            (hSolid X.1 X.2).1 hx hy
        | @cons X₁ X₂ Y hadj r' ih =>
          intro hnm x hx y hy
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnm
          obtain ⟨e, a, b, _, _, har, hbr, haX₁, hbX₂, hab, _⟩ :=
            exists_endpoints_of_contract_adj hadj
          have hr1 := reachable_deleteEdge_of_connectedOn X₁.2 A₀.2 A₁.2 hA₀A₁ hu₀A₀ hv₀A₁
            (hSolid X₁.1 X₁.2).1 hx haX₁
          have hne_ab : s(a, b) ≠ s(u₀, v₀) := by
            intro heq
            apply hnm.1
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have h1 : A₀ = X₁ := Subtype.ext (P.eq_of_mem_parts A₀.2 X₁.2 hu₀A₀ haX₁)
              have h2 : A₁ = X₂ := Subtype.ext (P.eq_of_mem_parts A₁.2 X₂.2 hv₀A₁ hbX₂)
              rw [h1, h2]
            · have h1 : A₀ = X₂ := Subtype.ext (P.eq_of_mem_parts A₀.2 X₂.2 hu₀A₀ hbX₂)
              have h2 : A₁ = X₁ := Subtype.ext (P.eq_of_mem_parts A₁.2 X₁.2 hv₀A₁ haX₁)
              rw [h1, h2, Sym2.eq_swap]
          have hstep : (π.simpleGraph.deleteEdges {s(u₀, v₀)}).Reachable a b :=
            SimpleGraph.Adj.reachable ⟨⟨hab, e.1, har, hbr⟩, by simp [hne_ab]⟩
          exact (hr1.trans hstep).trans (ih hnm.2 b hbX₂ y hy)
      have hreach_del : (π.simpleGraph.deleteEdges {s(u₀, v₀)}).Reachable u₀ v₀ :=
        (hlift q hnot_mem v₀ hv₀A₁ u₀ hu₀A₀).symm
      exact SimpleGraph.isBridge_iff.mp (hbridge ⟨huv₀, e₀.1, hu₀r, hv₀r⟩) hreach_del

omit [Fintype E] [DecidableEq E] in
/-- If `π` is acyclic, `P` is `π`-solid, and `(π.contract P).toMultigraph` is connected,
then `π` is a quasitree! -/
theorem Quasigraph.isQuasitree_of_contract_connected {H : Hypergraph3 V E} {π : Quasigraph H}
    {P : VPart V} (hAcyc : π.IsAcyclic) (hSolid : IsSolid H π P)
    (hConn : (π.contract P).toMultigraph.IsConnected (π.contract P).toMultigraph_isLoopless) :
    π.IsQuasitree := by
  refine ⟨?_, hAcyc⟩
  rw [Multigraph.IsConnected, π.toMultigraph_toSimpleGraph]
  rw [Multigraph.IsConnected, (π.contract P).toMultigraph_toSimpleGraph] at hConn
  have hconn_reach : ∀ {A : Finset V}, ConnectedOn π A → ∀ {x y : V}, x ∈ A → y ∈ A →
      π.simpleGraph.Reachable x y := by
    intro A hA x y hx hy
    have hp := hA.2 x hx y hy
    clear hy
    induction hp with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hs ih => exact ih.trans hs.2.2.reachable
  have hlift : ∀ {A B : {C : Finset V // C ∈ P.parts}}
      (r : (π.contract P).simpleGraph.Walk A B),
      ∀ x ∈ A.1, ∀ y ∈ B.1, π.simpleGraph.Reachable x y := by
    intro A B r
    induction r with
    | @nil A =>
      intro x hx y hy
      exact hconn_reach (hSolid A.1 A.2).1 hx hy
    | @cons A₁ A₂ B hadj r' ih =>
      intro x hx y hy
      obtain ⟨e, a, b, _, _, har, hbr, haA₁, hbA₂, hab, _⟩ :=
        exists_endpoints_of_contract_adj hadj
      have h1 : π.simpleGraph.Reachable x a := hconn_reach (hSolid A₁.1 A₁.2).1 hx haA₁
      have h2 : π.simpleGraph.Reachable a b := SimpleGraph.Adj.reachable ⟨hab, e.1, har, hbr⟩
      exact (h1.trans h2).trans (ih b hbA₂ y hy)
  have : Nonempty V := by
    obtain ⟨A⟩ := hConn.nonempty
    obtain ⟨v, _⟩ := P.nonempty_of_mem_parts A.2
    exact ⟨v⟩
  refine ⟨fun u v => ?_⟩
  let Au : {C : Finset V // C ∈ P.parts} := ⟨P.part u, P.part_mem.mpr (Finset.mem_univ u)⟩
  let Av : {C : Finset V // C ∈ P.parts} := ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩
  obtain ⟨r⟩ := hConn Au Av
  exact hlift r u (P.mem_part_self.mpr (Finset.mem_univ u)) v (P.mem_part_self.mpr (Finset.mem_univ v))

end ContractAcyclic

/-! ### Expansion acyclicity and complement anticonnectivity -/

section ExpandAcyclic

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
/-- Helper: in `K.expand`, two `Sum.inr` vertices are never adjacent. -/
private theorem expand_not_adj_inr_inr {K : Hypergraph3 V E}
    (e₁ e₂ : {e : E // (K.verts e).card = 3}) :
    ¬ (K.expand.toSimpleGraph K.expand_isLoopless).Adj (Sum.inr e₁) (Sum.inr e₂) := by
  rintro ⟨edge, hedge⟩
  rcases edge with e | ⟨e, v⟩
  · simp only [Hypergraph3.expand] at hedge
    have hmem : (Sum.inr e₁ : K.ExpandVert) ∈ Sym2.map Sum.inl (finsetPairSym2 (K.verts e.1) e.2) := by
      rw [hedge]; exact Sym2.mem_mk_left _ _
    simp only [Sym2.mem_map] at hmem
    obtain ⟨_, _, h⟩ := hmem
    exact Sum.inl_ne_inr h
  · simp only [Hypergraph3.expand] at hedge
    rcases Sym2.eq_iff.mp hedge with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl_ne_inr h1
    · exact Sum.inl_ne_inr h1

omit [DecidableEq E] in
/-- Helper: an edge `Sum.inl u — Sum.inl v` in `K.expand` comes from a `2`-hyperedge `e`. -/
private theorem expand_adj_inl_inl {K : Hypergraph3 V E} {u v : V}
    (hadj : (K.expand.toSimpleGraph K.expand_isLoopless).Adj (Sum.inl u) (Sum.inl v)) :
    u ≠ v ∧ ∃ (e : E) (h2 : (K.verts e).card = 2), K.verts e = {u, v} ∧
      K.expand.ends (Sum.inl ⟨e, h2⟩) = s(Sum.inl u, Sum.inl v) := by
  obtain ⟨edge, hedge⟩ := hadj
  have huv : u ≠ v := fun h => by
    subst h
    exact K.expand_isLoopless edge (hedge.symm ▸ Sym2.mk_isDiag_iff.mpr rfl)
  rcases edge with ⟨e, h2⟩ | ⟨e, w⟩
  · simp only [Hypergraph3.expand] at hedge
    have hmem_u : u ∈ K.verts e := by
      have hm : (Sum.inl u : K.ExpandVert) ∈ Sym2.map Sum.inl (finsetPairSym2 (K.verts e) h2) := by
        rw [hedge]; exact Sym2.mem_mk_left _ _
      obtain ⟨x, hx, hxu⟩ := Sym2.mem_map.mp hm
      have : x = u := Sum.inl.inj hxu
      subst this
      exact (mem_finsetPairSym2 h2 x).mp hx
    have hmem_v : v ∈ K.verts e := by
      have hm : (Sum.inl v : K.ExpandVert) ∈ Sym2.map Sum.inl (finsetPairSym2 (K.verts e) h2) := by
        rw [hedge]; exact Sym2.mem_mk_right _ _
      obtain ⟨x, hx, hxv⟩ := Sym2.mem_map.mp hm
      have : x = v := Sum.inl.inj hxv
      subst this
      exact (mem_finsetPairSym2 h2 x).mp hx
    have hverts : K.verts e = {u, v} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair huv, h2])
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact ⟨huv, e, h2, hverts, hedge⟩
  · simp only [Hypergraph3.expand] at hedge
    rcases Sym2.eq_iff.mp hedge with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact absurd h2.symm Sum.inl_ne_inr
    · exact absurd h2.symm Sum.inl_ne_inr

omit [DecidableEq V] [DecidableEq E] in
/-- Helper: an edge `Sum.inl u — Sum.inr e` in `K.expand` implies `u ∈ K.verts e.1`. -/
private theorem expand_adj_inl_inr {K : Hypergraph3 V E} {u : V}
    {e : {e : E // (K.verts e).card = 3}}
    (hadj : (K.expand.toSimpleGraph K.expand_isLoopless).Adj (Sum.inl u) (Sum.inr e)) :
    u ∈ K.verts e.1 := by
  obtain ⟨edge, hedge⟩ := hadj
  rcases edge with ⟨e', h2⟩ | ⟨e', w⟩
  · simp only [Hypergraph3.expand] at hedge
    have hm : (Sum.inr e : K.ExpandVert) ∈ Sym2.map Sum.inl (finsetPairSym2 (K.verts e') h2) := by
      rw [hedge]; exact Sym2.mem_mk_right _ _
    obtain ⟨_, _, h⟩ := Sym2.mem_map.mp hm
    exact absurd h Sum.inl_ne_inr
  · simp only [Hypergraph3.expand] at hedge
    rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hu : w.1 = u := Sum.inl.inj h1
      have he : e' = e := Sum.inr.inj h2
      subst he; exact hu ▸ w.2
    · exact absurd h1 Sum.inl_ne_inr

/-- Collapse a walk in `Gr(K)` starting and ending at `Sum.inl` vertices into a list of
`(hyperedge, startVertex, endVertex)` steps in `K`. -/
private noncomputable def collapseExpandWalk {K : Hypergraph3 V E} :
    ∀ {u w : V}, (K.expand.toSimpleGraph K.expand_isLoopless).Walk (Sum.inl u) (Sum.inl w) →
      List (E × V × V)
  | _, _, .nil => []
  | u, _, .cons (v := Sum.inl u₂) hadj q' =>
      let e := Classical.choose (expand_adj_inl_inl hadj).2
      (e, u, u₂) :: collapseExpandWalk q'
  | u, _, .cons (v := Sum.inr e) _ (.cons (v := Sum.inl u₂) _ q'') =>
      (e.1, u, u₂) :: collapseExpandWalk q''
  | _, _, .cons (v := Sum.inr _) _ (.cons (v := Sum.inr _) hadj₂ _) =>
      False.elim (expand_not_adj_inr_inr _ _ hadj₂)

omit [DecidableEq E] in
/-- Key invariants of `collapseExpandWalk`:
1. Every step `(e, x, y)` has `x ∈ K.verts e`, `y ∈ K.verts e`, `x ≠ y` (when `q.edges.Nodup`).
2. Step edges are chained (`x₀ = u`, `y_{k-1} = w`, `y_r = x_{r+1}`).
3. If `q` is a trail with `q.support.tail.Nodup` and `K.expand.ends` is injective, then the
   hyperedges in `collapseExpandWalk q` are pairwise distinct, and the target vertices
   `steps.map (·.2.2)` are a sublist of `q.support.tail` (mapped from `Sum.inl`), hence `Nodup`! -/
private theorem collapseExpandWalk_spec {K : Hypergraph3 V E}
    (_hinj : Function.Injective K.expand.ends) :
    ∀ {u w : V} (q : (K.expand.toSimpleGraph K.expand_isLoopless).Walk (Sum.inl u) (Sum.inl w)),
      q.edges.Nodup →
      q.support.tail.Nodup →
      let steps := collapseExpandWalk q
      -- (a) Each step is a valid pair in `K`:
      (∀ t ∈ steps, t.2.1 ∈ K.verts t.1 ∧ t.2.2 ∈ K.verts t.1 ∧ t.2.1 ≠ t.2.2) ∧
      -- (b) Hyperedges are `Nodup`:
      (steps.map Prod.fst).Nodup ∧
      -- (c) Target vertices mapped by `Sum.inl` are a sublist of `q.support.tail`:
      (steps.map (fun t => Sum.inl t.2.2 : E × V × V → K.ExpandVert)).Sublist q.support.tail ∧
      -- (d) Every hyperedge in `steps` either has a `2`-edge in `q.edges` (with `|e|=2`) or `Sum.inr e ∈ q.support.tail` (with `|e|=3`):
      (∀ t ∈ steps,
        (∃ h2 : (K.verts t.1).card = 2, K.expand.ends (Sum.inl ⟨t.1, h2⟩) ∈ q.edges) ∨
        (∃ h3 : (K.verts t.1).card = 3, Sum.inr ⟨t.1, h3⟩ ∈ q.support.tail)) ∧
      -- (e) Chain property: `steps = [] → u = w`, and if `steps ≠ []` then first `.2.1 = u`, last `.2.2 = w`, adjacent match:
      (steps = [] → u = w) ∧
      (∀ hne : steps ≠ [], (steps.head hne).2.1 = u ∧ (steps.getLast hne).2.2 = w) ∧
      (steps.IsChain (fun t₁ t₂ => t₁.2.2 = t₂.2.1)) := by
  intro u w q
  -- Structural recursion matching `collapseExpandWalk` via strong induction on `q.length`:
  induction hn : q.length using Nat.strong_induction_on generalizing u w with
  | ind n ih =>
    intro hnd_e hnd_s
    cases q with
    | nil =>
      simp [collapseExpandWalk]
    | @cons _ v _ hadj q' =>
      cases v with
      | inl u₂ =>
        have hspec := expand_adj_inl_inl hadj
        set e := Classical.choose hspec.2
        obtain ⟨h2, hverts, hend_e⟩ := Classical.choose_spec hspec.2
        have huv : u ≠ u₂ := hspec.1
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd_e
        rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd_s
        have hlen' : q'.length < n := by rw [← hn, SimpleGraph.Walk.length_cons]; omega
        have hnd_s' : q'.support.tail.Nodup := by
          cases q' with
          | nil => simp
          | cons _ _ =>
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_s
            exact hnd_s.2
        obtain ⟨ha, hb, hc, hd, he_nil, hf_hl, hg_ch⟩ := ih _ hlen' q' rfl hnd_e.2 hnd_s'
        have hsteps_eq : collapseExpandWalk (.cons hadj q') = (e, u, u₂) :: collapseExpandWalk q' := by
          rw [collapseExpandWalk]
        rw [hsteps_eq]
        have hu_mem : u ∈ K.verts e := by rw [hverts]; exact Finset.mem_insert_self _ _
        have hu₂_mem : u₂ ∈ K.verts e := by
          rw [hverts]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ⟨hu_mem, hu₂_mem, huv⟩
          · exact ha t ht'
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hb⟩
          intro hmem
          obtain ⟨t, ht, hte⟩ := List.mem_map.mp hmem
          rcases hd t ht with ⟨h2t, hmem_e⟩ | ⟨h3t, _⟩
          · have hsubeq : (⟨t.1, h2t⟩ : {f : E // (K.verts f).card = 2}) = ⟨e, h2⟩ :=
              Subtype.ext hte
            rw [hsubeq, hend_e] at hmem_e
            exact hnd_e.1 hmem_e
          · dsimp only at hte; have h2e : (K.verts e).card = 2 := h2; rw [hte] at h3t; omega
        · rw [List.map_cons, SimpleGraph.Walk.support_cons, List.tail_cons]
          cases q' with
          | nil => simp [collapseExpandWalk]
          | cons _ _ =>
            rw [SimpleGraph.Walk.support_cons]
            exact List.Sublist.cons_cons _ hc
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact Or.inl ⟨h2, by rw [SimpleGraph.Walk.edges_cons, hend_e]; exact List.mem_cons_self ..⟩
          · rcases hd t ht' with ⟨h2t, hm⟩ | ⟨h3t, hm⟩
            · exact Or.inl ⟨h2t, by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hm⟩
            · refine Or.inr ⟨h3t, ?_⟩
              rw [SimpleGraph.Walk.support_cons, List.tail_cons]
              exact List.mem_of_mem_tail hm
        · intro h; simp at h
        · intro _
          refine ⟨rfl, ?_⟩
          by_cases hq_nil : collapseExpandWalk q' = []
          · simp only [hq_nil, List.getLast_singleton]; exact he_nil hq_nil
          · rw [List.getLast_cons hq_nil]; exact (hf_hl hq_nil).2
        · rw [List.isChain_cons]
          refine ⟨?_, hg_ch⟩
          intro t ht
          have hne' : collapseExpandWalk q' ≠ [] := by
            intro h; rw [h] at ht; simp at ht
          have hhead : (collapseExpandWalk q').head hne' = t :=
            Option.some.inj ((List.head?_eq_some_head hne').symm.trans (Option.mem_def.mp ht))
          rw [← hhead]
          exact (hf_hl hne').1.symm
      | inr e =>
        cases q' with
        | @cons _ v₂ _ hadj₂ q'' =>
          cases v₂ with
          | inr e₂ => exact False.elim (expand_not_adj_inr_inr e e₂ hadj₂)
          | inl u₂ =>
            have hu_mem : u ∈ K.verts e.1 := expand_adj_inl_inr hadj
            have hu₂_mem : u₂ ∈ K.verts e.1 := expand_adj_inl_inr hadj₂.symm
            rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons,
              List.nodup_cons, List.nodup_cons] at hnd_e
            have huv : u ≠ u₂ := by
              intro h; subst h
              apply hnd_e.1
              rw [List.mem_cons]; left; exact Sym2.eq_swap
            rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_cons,
              List.nodup_cons] at hnd_s
            have hlen'' : q''.length < n := by
              rw [← hn, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]; omega
            have hnd_s'' : q''.support.tail.Nodup := by
              cases q'' with
              | nil => simp
              | cons _ _ =>
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_s
                exact hnd_s.2.2
            obtain ⟨ha, hb, hc, hd, he_nil, hf_hl, hg_ch⟩ := ih _ hlen'' q'' rfl hnd_e.2.2 hnd_s''
            have hsteps_eq : collapseExpandWalk (.cons hadj (.cons hadj₂ q'')) =
                (e.1, u, u₂) :: collapseExpandWalk q'' := by
              rw [collapseExpandWalk]
            rw [hsteps_eq]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact ⟨hu_mem, hu₂_mem, huv⟩
              · exact ha t ht'
            · rw [List.map_cons, List.nodup_cons]
              refine ⟨?_, hb⟩
              intro hmem
              obtain ⟨t, ht, hte⟩ := List.mem_map.mp hmem
              rcases hd t ht with ⟨h2t, _⟩ | ⟨h3t, hm⟩
              · dsimp only at hte; have := e.2; rw [← hte] at this; omega
              · have hsubeq : (⟨t.1, h3t⟩ : {f : E // (K.verts f).card = 3}) = e := Subtype.ext hte
                rw [hsubeq] at hm
                exact hnd_s.1 (List.mem_of_mem_tail hm)
            · rw [List.map_cons, SimpleGraph.Walk.support_cons, List.tail_cons,
                SimpleGraph.Walk.support_cons]
              apply List.Sublist.cons
              cases q'' with
              | nil => simp [collapseExpandWalk]
              | cons _ _ =>
                rw [SimpleGraph.Walk.support_cons]
                exact List.Sublist.cons_cons _ hc
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · refine Or.inr ⟨e.2, ?_⟩
                rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_cons]
                exact List.mem_cons_self ..
              · rcases hd t ht' with ⟨h2t, hm⟩ | ⟨h3t, hm⟩
                · exact Or.inl ⟨h2t, by
                    rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons]
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)⟩
                · refine Or.inr ⟨h3t, ?_⟩
                  rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_cons]
                  exact List.mem_cons_of_mem _ (List.mem_of_mem_tail hm)
            · intro h; simp at h
            · intro _
              refine ⟨rfl, ?_⟩
              by_cases hq_nil : collapseExpandWalk q'' = []
              · simp only [hq_nil, List.getLast_singleton]; exact he_nil hq_nil
              · rw [List.getLast_cons hq_nil]; exact (hf_hl hq_nil).2
            · rw [List.isChain_cons]
              refine ⟨?_, hg_ch⟩
              intro t ht
              have hne'' : collapseExpandWalk q'' ≠ [] := by
                intro h; rw [h] at ht; simp at ht
              have hhead : (collapseExpandWalk q'').head hne'' = t :=
                Option.some.inj ((List.head?_eq_some_head hne'').symm.trans (Option.mem_def.mp ht))
              rw [← hhead]
              exact (hf_hl hne'').1.symm

omit [DecidableEq V] in
/-- If a `3`-hypergraph `K` is hyperacyclic (`K.IsHyperAcyclic`), then its expansion multigraph
`K.expand` (`Gr(K)`) is acyclic! -/
theorem Hypergraph3.expand_isAcyclic_of_isHyperAcyclic {K : Hypergraph3 V E}
    (hAcyc : K.IsHyperAcyclic) :
    K.expand.IsAcyclic K.expand_isLoopless := by
  classical
  -- Part 1: `K.expand.ends` is injective.
  have hinj : Function.Injective K.expand.ends := by
    intro a b hab
    rcases a with ⟨e₁, h2₁⟩ | ⟨e₁, v₁⟩ <;>
    rcases b with ⟨e₂, h2₂⟩ | ⟨e₂, v₂⟩
    · simp only [Hypergraph3.expand] at hab
      have hsym : finsetPairSym2 (K.verts e₁) h2₁ = finsetPairSym2 (K.verts e₂) h2₂ := by
        apply Sym2.ext; intro x
        have hm : (Sum.inl x : K.ExpandVert) ∈ Sym2.map Sum.inl (finsetPairSym2 (K.verts e₁) h2₁) ↔
            (Sum.inl x : K.ExpandVert) ∈ Sym2.map Sum.inl (finsetPairSym2 (K.verts e₂) h2₂) := by
          rw [hab]
        simpa [Sym2.mem_map] using hm
      have hveq : K.verts e₁ = K.verts e₂ := (finsetPairSym2_eq_iff h2₁ h2₂).mp hsym
      by_cases he : e₁ = e₂
      · subst he; rfl
      · exfalso
        apply hAcyc
        let γ : Quasigraph K :=
          { rep := fun f => if f = e₁ ∨ f = e₂ then K.verts f else ∅
            rep_sub := fun f => by split_ifs <;> simp
            rep_card := fun f => by
              split_ifs with h
              · rcases h with rfl | rfl
                · exact Or.inr h2₁
                · exact Or.inr h2₂
              · exact Or.inl rfl }
        refine ⟨γ, Or.inl ⟨e₁, e₂, he, ?_, ?_, ?_⟩⟩
        · simp [γ, Quasigraph.used, Finset.card_pos.mp (by omega : 0 < (K.verts e₁).card)]
        · simp [γ, hveq]
        · intro f hf
          simp only [γ, Quasigraph.used] at hf
          by_contra hnot
          push Not at hnot
          simp [hnot.1, hnot.2] at hf
    · exfalso
      simp only [Hypergraph3.expand] at hab
      have hm : (Sum.inr e₂ : K.ExpandVert) ∈
          Sym2.map Sum.inl (finsetPairSym2 (K.verts e₁) h2₁) := by
        rw [hab]; exact Sym2.mem_mk_right _ _
      obtain ⟨_, _, h⟩ := Sym2.mem_map.mp hm
      exact Sum.inl_ne_inr h
    · exfalso
      simp only [Hypergraph3.expand] at hab
      have hm : (Sum.inr e₁ : K.ExpandVert) ∈
          Sym2.map Sum.inl (finsetPairSym2 (K.verts e₂) h2₂) := by
        rw [← hab]; exact Sym2.mem_mk_right _ _
      obtain ⟨_, _, h⟩ := Sym2.mem_map.mp hm
      exact Sum.inl_ne_inr h
    · simp only [Hypergraph3.expand] at hab
      rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hv : v₁.1 = v₂.1 := Sum.inl.inj h1
        have he : e₁ = e₂ := Sum.inr.inj h2
        subst he
        rcases v₁ with ⟨x₁, hx₁⟩; rcases v₂ with ⟨x₂, hx₂⟩
        dsimp only at hv; subst hv; rfl
      · exact absurd h1 Sum.inl_ne_inr
  refine ⟨hinj, ?_⟩
  -- Part 2: `K.expand.toSimpleGraph` is acyclic.
  intro w₀ p₀ hp₀
  -- Rotate `p₀` to start at some `Sum.inl v₀`!
  have hex_inl : ∃ v₀ : V, (Sum.inl v₀ : K.ExpandVert) ∈ p₀.support := by
    cases p₀ with
    | nil => exact absurd rfl hp₀.ne_nil
    | @cons _ w₁ _ hadj _ =>
      cases w₀ with
      | inl v₀ => exact ⟨v₀, SimpleGraph.Walk.start_mem_support _⟩
      | inr e₀ =>
        cases w₁ with
        | inl v₁ =>
          exact ⟨v₁, by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)⟩
        | inr e₁ => exact absurd hadj (expand_not_adj_inr_inr e₀ e₁)
  obtain ⟨v₀, hv₀_mem⟩ := hex_inl
  let p := p₀.rotate (Sum.inl v₀) hv₀_mem
  have hp : p.IsCycle := hp₀.rotate hv₀_mem
  obtain ⟨ha, hb, hc, _, _, hf_hl, hg_ch⟩ :=
    collapseExpandWalk_spec hinj p hp.edges_nodup hp.support_nodup
  set steps := collapseExpandWalk p
  -- Check `2 ≤ steps.length`:
  have hlen_ge2 : 2 ≤ steps.length := by
    cases hst : steps with
    | nil =>
      exfalso
      -- `steps = []` means `p = .nil`, contradicting `hp.ne_nil`!
      have hst' : collapseExpandWalk p = [] := hst
      cases hpeq : p with
      | nil => exact hp.ne_nil hpeq
      | @cons _ w₁ _ hadj q' =>
        rw [hpeq] at hst'
        cases w₁ with
        | inl u₂ => rw [collapseExpandWalk] at hst'; exact List.cons_ne_nil _ _ hst'
        | inr e =>
          cases q' with
          | @cons _ w₂ _ hadj₂ q'' =>
            cases w₂ with
            | inl u₂ => rw [collapseExpandWalk] at hst'; exact List.cons_ne_nil _ _ hst'
            | inr e₂ => exact absurd hadj₂ (expand_not_adj_inr_inr e e₂)
    | cons t₁ rest =>
      cases rest with
      | nil =>
        have hne : steps ≠ [] := by rw [hst]; exact List.cons_ne_nil _ _
        obtain ⟨hstart, hend⟩ := hf_hl hne
        simp only [hst, List.head_cons, List.getLast_singleton] at hstart hend
        have ht₁ := ha t₁ (by rw [hst]; exact List.mem_cons_self ..)
        exact absurd (hstart.trans hend.symm) ht₁.2.2
      | cons t₂ rest' => simp
  -- Build the quasigraph `γ : Quasigraph K` directly from `steps`!
  let γ : Quasigraph K :=
    { rep := fun f =>
        match steps.find? (fun t => decide (t.1 = f)) with
        | some t => {t.2.1, t.2.2}
        | none => ∅
      rep_sub := fun f => by
        cases hfind : steps.find? (fun t => decide (t.1 = f)) with
        | none => exact Finset.empty_subset _
        | some t =>
          have hmem := List.mem_of_find?_eq_some hfind
          have hdec : decide (t.1 = f) = true :=
            List.find?_some (p := fun s : E × V × V => decide (s.1 = f)) hfind
          have hte : t.1 = f := of_decide_eq_true hdec
          have ht := ha t hmem
          subst hte
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact ht.1; exact ht.2.1
      rep_card := fun f => by
        cases hfind : steps.find? (fun t => decide (t.1 = f)) with
        | none => exact Or.inl rfl
        | some t =>
          have hmem := List.mem_of_find?_eq_some hfind
          exact Or.inr (Finset.card_pair (ha t hmem).2.2) }
  -- Helper: for any `t ∈ steps`, `γ.rep t.1 = {t.2.1, t.2.2}` (by `hb : (steps.map Prod.fst).Nodup`)!
  have hrep_step : ∀ t ∈ steps, γ.rep t.1 = {t.2.1, t.2.2} := by
    intro t ht
    have hfind : steps.find? (fun s => decide (s.1 = t.1)) = some t := by
      have hex : ∃ s, steps.find? (fun s => decide (s.1 = t.1)) = some s := by
        cases hf : steps.find? (fun s => decide (s.1 = t.1)) with
        | some s => exact ⟨s, rfl⟩
        | none =>
          have := (List.find?_eq_none.mp hf) t ht
          simp at this
      obtain ⟨s, hs⟩ := hex
      have hs_mem := List.mem_of_find?_eq_some hs
      have hdec : decide (s.1 = t.1) = true :=
        List.find?_some (p := fun r : E × V × V => decide (r.1 = t.1)) hs
      have hse : s.1 = t.1 := of_decide_eq_true hdec
      have hst_eq : s = t := by
        have huniq : ∀ l : List (E × V × V), (l.map Prod.fst).Nodup → s ∈ l → t ∈ l → s = t := by
          intro l
          induction l with
          | nil => intro _ h; simp at h
          | cons a l ihl =>
            intro hnd hs' ht'
            rw [List.map_cons, List.nodup_cons] at hnd
            rcases List.mem_cons.mp hs' with rfl | hs'' <;>
            rcases List.mem_cons.mp ht' with rfl | ht''
            · rfl
            · exact absurd (List.mem_map.mpr ⟨t, ht'', hse.symm⟩) hnd.1
            · exact absurd (List.mem_map.mpr ⟨s, hs'', hse⟩) hnd.1
            · exact ihl hnd.2 hs'' ht''
        exact huniq steps hb hs_mem ht
      rwa [hst_eq] at hs
    simp [γ, hfind]
  have hused_iff : ∀ f : E, γ.used f ↔ ∃ t ∈ steps, t.1 = f := by
    intro f
    constructor
    · intro hf
      cases hfind : steps.find? (fun t => decide (t.1 = f)) with
      | none => simp [γ, Quasigraph.used, hfind] at hf
      | some t =>
        have hdec : decide (t.1 = f) = true :=
          List.find?_some (p := fun s : E × V × V => decide (s.1 = f)) hfind
        exact ⟨t, List.mem_of_find?_eq_some hfind, of_decide_eq_true hdec⟩
    · rintro ⟨t, ht, rfl⟩
      rw [Quasigraph.used, hrep_step t ht]
      exact ⟨t.2.1, Finset.mem_insert_self _ _⟩
  -- Target vertices `steps.map (·.2.2)` are `Nodup`!
  have htargets_nodup : (steps.map (fun t => t.2.2)).Nodup := by
    have hnd_inl : (steps.map (fun t => (Sum.inl t.2.2 : K.ExpandVert))).Nodup :=
      hc.nodup hp.support_nodup
    have hmap : steps.map (fun t => (Sum.inl t.2.2 : K.ExpandVert)) =
        (steps.map (fun t => t.2.2)).map Sum.inl := by
      simp [List.map_map, Function.comp_def]
    rw [hmap] at hnd_inl
    exact List.Nodup.of_map _ hnd_inl
  -- Now finish `hAcyc ⟨γ, ...⟩` by splitting `steps.length = 2` vs `3 ≤ steps.length`!
  apply hAcyc
  refine ⟨γ, ?_⟩
  cases hst : steps with
  | nil => rw [hst] at hlen_ge2; simp at hlen_ge2
  | cons t₁ rest =>
    cases rest with
    | nil => rw [hst] at hlen_ge2; simp at hlen_ge2
    | cons t₂ rest' =>
      cases rest' with
      | nil =>
        -- 2-quasicycle: `steps = [t₁, t₂]` with `t₁.1 ≠ t₂.1` and `{t₁.2.1, t₁.2.2} = {t₂.2.1, t₂.2.2}`!
        left
        have ht₁_mem : t₁ ∈ steps := by rw [hst]; exact List.mem_cons_self ..
        have ht₂_mem : t₂ ∈ steps := by rw [hst]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have hne12 : t₁.1 ≠ t₂.1 := by
          rw [hst, List.map_cons, List.map_cons, List.nodup_cons] at hb
          intro h; exact hb.1 (by simp [h])
        have hne : steps ≠ [] := by rw [hst]; exact List.cons_ne_nil _ _
        obtain ⟨hstart, hend⟩ := hf_hl hne
        simp only [hst, List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hstart hend
        have hch12 : t₁.2.2 = t₂.2.1 := by
          rw [hst, List.isChain_cons_cons] at hg_ch; exact hg_ch.1
        refine ⟨t₁.1, t₂.1, hne12, (hused_iff t₁.1).mpr ⟨t₁, ht₁_mem, rfl⟩, ?_, ?_⟩
        · rw [hrep_step t₁ ht₁_mem, hrep_step t₂ ht₂_mem, hstart, hend, hch12, Finset.pair_comm]
        · intro f hf
          obtain ⟨t, ht, rfl⟩ := (hused_iff f).mp hf
          rw [hst, List.mem_cons, List.mem_singleton] at ht
          rcases ht with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      | cons t₃ rest'' =>
        -- Simple quasicycle of length ≥ 3!
        right
        -- Build the walk in `γ.simpleGraph` directly from any chained sublist of `steps`!
        have hadj_of_mem : ∀ t ∈ steps, γ.simpleGraph.Adj t.2.1 t.2.2 := by
          intro t ht
          refine ⟨(ha t ht).2.2, t.1, ?_, ?_⟩
          · rw [hrep_step t ht]; exact Finset.mem_insert_self _ _
          · rw [hrep_step t ht]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hbuild : ∀ (l : List (E × V × V)) (a b : V),
            (∀ t ∈ l, t ∈ steps) →
            l.IsChain (fun s₁ s₂ => s₁.2.2 = s₂.2.1) →
            (l = [] → a = b) →
            (∀ hne : l ≠ [], (l.head hne).2.1 = a ∧ (l.getLast hne).2.2 = b) →
            ∃ q : γ.simpleGraph.Walk a b,
              q.support.tail = l.map (fun t => t.2.2) ∧
              q.edges = l.map (fun t => s(t.2.1, t.2.2)) := by
          intro l
          induction l with
          | nil =>
            intro a b _ _ hnil _
            have hab := hnil rfl
            subst hab
            exact ⟨.nil, rfl, rfl⟩
          | cons t l' ihl =>
            intro a b hsub hch _ hhl
            have hhead : t.2.1 = a := (hhl (List.cons_ne_nil _ _)).1
            subst hhead
            have ht_in : t ∈ steps := hsub t (List.mem_cons_self ..)
            have hch' : l'.IsChain (fun s₁ s₂ => s₁.2.2 = s₂.2.1) :=
              (List.isChain_cons.mp hch).2
            have hnil' : l' = [] → t.2.2 = b := by
              intro hl'
              have := (hhl (List.cons_ne_nil _ _)).2
              simpa [hl'] using this
            have hhl' : ∀ hne' : l' ≠ [], (l'.head hne').2.1 = t.2.2 ∧ (l'.getLast hne').2.2 = b := by
              intro hne'
              refine ⟨?_, ?_⟩
              · cases l' with
                | nil => exact absurd rfl hne'
                | cons t' l'' =>
                  rw [List.isChain_cons_cons] at hch
                  exact hch.1.symm
              · have := (hhl (List.cons_ne_nil _ _)).2
                rwa [List.getLast_cons hne'] at this
            obtain ⟨q', hsup', hed'⟩ :=
              ihl t.2.2 b (fun s hs => hsub s (List.mem_cons_of_mem _ hs)) hch' hnil' hhl'
            refine ⟨.cons (hadj_of_mem t ht_in) q', ?_, ?_⟩
            · rw [SimpleGraph.Walk.support_cons, List.tail_cons, List.map_cons]
              cases q' with
              | nil =>
                simp only [SimpleGraph.Walk.support_nil] at hsup'
                have hl'_nil : l' = [] := List.map_eq_nil_iff.mp hsup'.symm
                simp [hl'_nil]
              | cons _ _ =>
                rw [SimpleGraph.Walk.support_cons] at hsup' ⊢
                rw [List.tail_cons] at hsup'
                rw [hsup']
            · rw [SimpleGraph.Walk.edges_cons, List.map_cons, hed']
        have hne_st : steps ≠ [] := by rw [hst]; simp
        obtain ⟨q, hq_sup, hq_ed⟩ := hbuild steps v₀ v₀ (fun _ h => h) hg_ch
          (fun h => absurd h hne_st) hf_hl
        have hq_len : 3 ≤ q.length := by
          have : q.edges.length = steps.length := by rw [hq_ed, List.length_map]
          rw [SimpleGraph.Walk.length_edges] at this
          rw [this, hst]; simp
        -- Show `q.IsCycle`: `q.support.tail.Nodup` and `3 ≤ q.length`!
        have hq_isCycle : q.IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def]
          refine ⟨?_, ?_, ?_⟩
          · -- `q.IsTrail` (i.e. `q.edges.Nodup`):
            -- Since `q.support.tail = steps.map (·.2.2)` is `Nodup` and `3 ≤ steps.length`,
            -- no two distinct steps can share the same unordered edge `{x, y}`!
            rw [SimpleGraph.Walk.isTrail_def]
            -- Prove directly: for a closed chain of length ≥ 3 with `Nodup` target vertices,
            -- consecutive endpoints `{x_i, y_i}` are pairwise distinct!
            rw [hq_ed]
            have hstep_idx : ∀ i j : Fin steps.length,
                s((steps[i]).2.1, (steps[i]).2.2) = s((steps[j]).2.1, (steps[j]).2.2) → i = j := by
              -- Relate `(steps[i]).2.1` to the cyclic predecessor target vertex!
              have hpred : ∀ k : Fin steps.length,
                  (steps[k]).2.1 = (steps[(k.1 + steps.length - 1) % steps.length]'(Nat.mod_lt _ (by omega))).2.2 := by
                intro k
                by_cases hk0 : k.1 = 0
                · have hmod : (k.1 + steps.length - 1) % steps.length = steps.length - 1 := by
                    rw [hk0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
                  have h1 : (steps[k]).2.1 = v₀ := by
                    have hhd := (hf_hl hne_st).1
                    rw [List.head_eq_getElem_zero] at hhd
                    simpa [hk0] using hhd
                  have h2 : (steps[steps.length - 1]'(by omega)).2.2 = v₀ := by
                    have hgl := (hf_hl hne_st).2
                    rw [List.getLast_eq_getElem] at hgl
                    exact hgl
                  simp only [hmod, h1, h2]
                · have hmod : (k.1 + steps.length - 1) % steps.length = k.1 - 1 := by
                    have : k.1 + steps.length - 1 = (k.1 - 1) + steps.length := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  simp only [hmod]
                  have hch_idx := List.isChain_iff_getElem.mp hg_ch (k.1 - 1) (by omega)
                  have hk_eq : k.1 - 1 + 1 = k.1 := by omega
                  simpa [hk_eq] using hch_idx.symm
              have htarget_inj : ∀ i j : Fin steps.length,
                  (steps[i]).2.2 = (steps[j]).2.2 → i = j := by
                intro i j hij
                have hnd := List.nodup_iff_injective_getElem.mp htargets_nodup
                have hlen_m : (steps.map (fun t => t.2.2)).length = steps.length := List.length_map _
                have hfin := @hnd ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (by simpa using hij)
                exact Fin.ext (congrArg (Fin.val : Fin (steps.map (fun t => t.2.2)).length → ℕ) hfin)
              intro i j heq
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
              · exact htarget_inj i j h2
              · -- `x_i = y_j` and `y_i = x_j` means `pred(i) = j` and `pred(j) = i`, impossible since `3 ≤ steps.length`!
                have hp_i := htarget_inj ⟨(i.1 + steps.length - 1) % steps.length, Nat.mod_lt _ (by omega)⟩ j
                  ((hpred i).symm.trans h1)
                have hp_j := htarget_inj ⟨(j.1 + steps.length - 1) % steps.length, Nat.mod_lt _ (by omega)⟩ i
                  ((hpred j).symm.trans h2.symm)
                have hvi : (i.1 + steps.length - 1) % steps.length = j.1 := congrArg Fin.val hp_i
                have hvj : (j.1 + steps.length - 1) % steps.length = i.1 := congrArg Fin.val hp_j
                have hge3 : 3 ≤ steps.length := by rw [hst]; simp
                have hi_lt := i.2; have hj_lt := j.2
                -- `j ≡ i - 1` and `i ≡ j - 1` mod `L ≥ 3` → contradiction!
                have h1' : (i.1 = 0 ∧ j.1 = steps.length - 1) ∨ (1 ≤ i.1 ∧ j.1 = i.1 - 1) := by
                  by_cases hi0 : i.1 = 0
                  · left; refine ⟨hi0, ?_⟩
                    rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hvi; exact hvi.symm
                  · right; refine ⟨by omega, ?_⟩
                    have : i.1 + steps.length - 1 = (i.1 - 1) + steps.length := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hvi; exact hvi.symm
                have h2' : (j.1 = 0 ∧ i.1 = steps.length - 1) ∨ (1 ≤ j.1 ∧ i.1 = j.1 - 1) := by
                  by_cases hj0 : j.1 = 0
                  · left; refine ⟨hj0, ?_⟩
                    rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)] at hvj; exact hvj.symm
                  · right; refine ⟨by omega, ?_⟩
                    have : j.1 + steps.length - 1 = (j.1 - 1) + steps.length := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hvj; exact hvj.symm
                omega
            rw [List.nodup_iff_injective_getElem]
            intro ⟨a, ha⟩ ⟨b, hb⟩ hab
            rw [List.length_map] at ha hb
            simp only [List.getElem_map] at hab
            exact Fin.ext (congrArg (Fin.val : Fin steps.length → ℕ) (hstep_idx ⟨a, ha⟩ ⟨b, hb⟩ hab))
          · intro hnil; rw [hnil, SimpleGraph.Walk.length_nil] at hq_len; omega
          · rw [hq_sup]; exact htargets_nodup
        -- Show `γ.toMultigraph.ends` is injective (follows from `q.edges.Nodup`!) and `hedges`:
        have hγ_inj : Function.Injective γ.toMultigraph.ends := by
          rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hend
          obtain ⟨t₁, ht₁, rfl⟩ := (hused_iff e₁).mp he₁
          obtain ⟨t₂, ht₂, rfl⟩ := (hused_iff e₂).mp he₂
          have h1 : γ.toMultigraph.ends ⟨t₁.1, he₁⟩ = s(t₁.2.1, t₁.2.2) :=
            finsetPairSym2_eq_mk ((γ.used_iff_card_eq_two t₁.1).mp he₁) (hrep_step t₁ ht₁)
          have h2 : γ.toMultigraph.ends ⟨t₂.1, he₂⟩ = s(t₂.2.1, t₂.2.2) :=
            finsetPairSym2_eq_mk ((γ.used_iff_card_eq_two t₂.1).mp he₂) (hrep_step t₂ ht₂)
          have hseq : s(t₁.2.1, t₁.2.2) = s(t₂.2.1, t₂.2.2) := h1.symm.trans (hend.trans h2)
          -- `q.edges = steps.map (fun t => s(t.2.1, t.2.2))` is `Nodup`, so `t₁ = t₂`!
          have hnd_q : (steps.map (fun t => s(t.2.1, t.2.2))).Nodup := hq_ed ▸ hq_isCycle.edges_nodup
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht₁
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht₂
          have hinj_m := List.nodup_iff_injective_getElem.mp hnd_q
          have hlen_m : (steps.map (fun t => s(t.2.1, t.2.2))).length = steps.length := List.length_map _
          have hij := @hinj_m ⟨i, by omega⟩ ⟨j, by omega⟩ (by simpa using hseq)
          have hij' : i = j := congrArg Fin.val hij
          subst hij'
          rfl
        refine ⟨hγ_inj, v₀, q, hq_isCycle, fun s => ?_⟩
        rw [hq_ed, List.mem_map]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have ht_used : γ.used t.1 := (hused_iff t.1).mpr ⟨t, ht, rfl⟩
          exact ⟨⟨t.1, ht_used⟩, finsetPairSym2_eq_mk ((γ.used_iff_card_eq_two t.1).mp ht_used)
            (hrep_step t ht)⟩
        · rintro ⟨⟨f, hf⟩, rfl⟩
          obtain ⟨t, ht, rfl⟩ := (hused_iff f).mp hf
          exact ⟨t, ht, (finsetPairSym2_eq_mk ((γ.used_iff_card_eq_two t.1).mp hf)
            (hrep_step t ht)).symm⟩

/-- Counting inequality for any hyperacyclic `3`-hypergraph `K` on a nonempty finite vertex set:
`m₂(K) + 2 * m₃(K) + 1 ≤ |V(K)|`, with equality iff `K.expand` is connected! -/
theorem Hypergraph3.card_expand_bound [Fintype V] [Fintype E] [Nonempty V]
    (K : Hypergraph3 V E) (hAcyc : K.IsHyperAcyclic) :
    let m₂ := (Finset.univ.filter fun e : E => (K.verts e).card = 2).card
    let m₃ := (Finset.univ.filter fun e : E => (K.verts e).card = 3).card
    m₂ + 2 * m₃ + 1 ≤ Fintype.card V ∧
    (m₂ + 2 * m₃ + 1 = Fintype.card V ↔ K.expand.IsConnected K.expand_isLoopless) := by
  classical
  have hEA := K.expand_isAcyclic_of_isHyperAcyclic hAcyc
  have : Nonempty K.ExpandVert := ⟨Sum.inl (Classical.arbitrary V)⟩
  have hle := K.expand.card_edges_add_one_le K.expand_isLoopless hEA
  have hiff := K.expand.isConnected_iff_card_edges_add_one K.expand_isLoopless hEA
  set m₂ := (Finset.univ.filter fun e : E => (K.verts e).card = 2).card
  set m₃ := (Finset.univ.filter fun e : E => (K.verts e).card = 3).card
  have hV : Fintype.card K.ExpandVert = Fintype.card V + m₃ := by
    rw [Fintype.card_sum, Fintype.card_subtype]
  have hE : Fintype.card K.ExpandEdge = m₂ + 3 * m₃ := by
    rw [Fintype.card_sum, Fintype.card_subtype]
    congr 1
    rw [Fintype.card_sigma]
    have hbij : (∑ e : {e : E // (K.verts e).card = 3}, Fintype.card ↥(K.verts e.1)) =
        ∑ e : {e : E // (K.verts e).card = 3}, (K.verts e.1).card :=
      Finset.sum_congr rfl (fun e _ => Fintype.card_coe (K.verts e.1))
    rw [hbij]
    have hconst : ∑ e : {e : E // (K.verts e).card = 3}, (K.verts e.1).card =
        ∑ _e : {e : E // (K.verts e).card = 3}, 3 :=
      Finset.sum_congr rfl (fun e _ => e.2)
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_subtype, smul_eq_mul, Nat.mul_comm]
  rw [hV, hE] at hle hiff
  refine ⟨by omega, ?_⟩
  rw [hiff]
  omega

omit [DecidableEq E] in
/-- If `P` is `π`-solid and `(π.contract P).complement.expand` is connected, then `π` is
anticonnected on `Finset.univ`! -/
theorem anticonnectedOn_univ_of_complement_expand_connected [Fintype V] [Fintype E]
    {H : Hypergraph3 V E} {π : Quasigraph H} {P : VPart V}
    (hSolid : IsSolid H π P)
    (hConn : (π.contract P).complement.expand.IsConnected
      (π.contract P).complement.expand_isLoopless) :
    AnticonnectedOn H π Finset.univ := by
  intro R hRne
  -- Case 1: some part `X ∈ P.parts` crosses `R`!
  by_cases hcross : ∃ X ∈ P.parts, Crosses R X
  · obtain ⟨X, hX, hXcross⟩ := hcross
    have hXne : X.Nonempty := P.nonempty_of_mem_parts hX
    let R_X : Finpartition X := R.restrict (Finset.subset_univ X)
    have hRX_ne_top : R_X ≠ ⊤ := by
      intro htop
      obtain ⟨A, hA, B, hB, hAB, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hXcross
      simp only [Finset.mem_inter] at ha hb
      have hA' : A ∩ X ∈ R_X.parts := by
        simp only [R_X, Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
        exact ⟨Finset.Nonempty.ne_empty ⟨a, Finset.mem_inter.mpr ⟨ha.2, ha.1⟩⟩, A, hA, rfl⟩
      have hB' : B ∩ X ∈ R_X.parts := by
        simp only [R_X, Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
        exact ⟨Finset.Nonempty.ne_empty ⟨b, Finset.mem_inter.mpr ⟨hb.2, hb.1⟩⟩, B, hB, rfl⟩
      rw [htop] at hA' hB'
      have hBX : B ∩ X = X := (Finpartition.mem_parts_top.mp hB').1
      have haBX : a ∈ B ∩ X := hBX.symm ▸ ha.1
      exact hAB (R.eq_of_mem_parts hA hB ha.2 (Finset.mem_inter.mp haBX).1)
    obtain ⟨e, he_cross_RX, A', hA', hsub⟩ := (hSolid X hX).2 R_X hRX_ne_top
    have he_cross_R : Crosses R (H.verts e) :=
      finpartition_restrict_crosses (Finset.subset_univ X) R he_cross_RX
    simp only [R_X, Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hA'
    obtain ⟨_, A, hA, rfl⟩ := hA'
    exact ⟨e, he_cross_R, A, hA, hsub.trans Finset.inter_subset_left⟩
  · -- Case 2: no part of `P` crosses `R`, so `P ≤ R`!
    push Not at hcross
    have hPR : P ≤ R := by
      intro X hX
      rcases (not_crosses_iff_exists_part_subset R X).mp (hcross X hX) with hemp | hex
      · exact absurd hemp (P.nonempty_of_mem_parts hX).ne_empty
      · exact hex
    -- Since `R ≠ ⊤`, there exist `X, Y ∈ P.parts` contained in DIFFERENT parts of `R`!
    have hex_diff : ∃ (X Y : {C : Finset V // C ∈ P.parts}),
        ∃ x ∈ X.1, ∃ y ∈ Y.1, R.part x ≠ R.part y := by
      by_contra hall
      push Not at hall
      -- Every two vertices in `V` have the same `R.part`, so `R = ⊤`!
      apply hRne
      have : Nonempty V := by
        by_contra hEmpty
        rw [not_nonempty_iff] at hEmpty
        have h1 : (Finset.univ : Finset V) = ∅ := Finset.univ_eq_empty_iff.mpr hEmpty
        apply hRne
        apply Finpartition.ext
        ext A
        constructor
        · intro hA
          exfalso
          obtain ⟨v, _⟩ := R.nonempty_of_mem_parts hA
          exact IsEmpty.false v
        · intro hA
          exfalso
          obtain ⟨v, _⟩ := (⊤ : VPart V).nonempty_of_mem_parts hA
          exact IsEmpty.false v
      inhabit V
      rw [finpartition_eq_top_iff (Finset.univ_nonempty_iff.mpr ⟨default⟩)]
      have hpart_univ : R.part default = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        let Xd : {C : Finset V // C ∈ P.parts} := ⟨P.part default, P.part_mem.mpr (Finset.mem_univ _)⟩
        let Xv : {C : Finset V // C ∈ P.parts} := ⟨P.part v, P.part_mem.mpr (Finset.mem_univ _)⟩
        have heq := hall Xd Xv default (P.mem_part_self.mpr (Finset.mem_univ _))
          v (P.mem_part_self.mpr (Finset.mem_univ _))
        rw [heq]
        exact R.mem_part_self.mpr (Finset.mem_univ v)
      have hm := R.part_mem.mpr (Finset.mem_univ default)
      rwa [hpart_univ] at hm
    obtain ⟨X, Y, x₀, hx₀, y₀, hy₀, hRne_xy⟩ := hex_diff
    -- Every `A : P.parts` has a unique `R`-part `rPart A ∈ R.parts` containing `A.1`!
    have hrPart : ∀ A : {C : Finset V // C ∈ P.parts}, ∃ B ∈ R.parts, A.1 ⊆ B := fun A => hPR A.2
    choose rPart hrPart_mem hrPart_sub using hrPart
    have hrPart_ne : rPart X ≠ rPart Y := by
      intro heq
      apply hRne_xy
      rw [R.part_eq_of_mem (hrPart_mem X) (hrPart_sub X hx₀),
          R.part_eq_of_mem (hrPart_mem Y) (hrPart_sub Y hy₀), heq]
    -- Walk from `Sum.inl X` to `Sum.inl Y` in `Gr((π.contract P).complement)`!
    let K := (π.contract P).complement
    rw [Multigraph.IsConnected] at hConn
    obtain ⟨q⟩ := hConn (Sum.inl X) (Sum.inl Y)
    -- Extract an edge of `K` whose vertices in `P.parts` do not all map to the same `rPart`!
    have hex_edge : ∀ {A B : {C : Finset V // C ∈ P.parts}},
        (K.expand.toSimpleGraph K.expand_isLoopless).Walk (Sum.inl A) (Sum.inl B) →
        rPart A ≠ rPart B →
        ∃ (e : {e : {e : E // Crosses P (H.verts e)} // ¬ (π.contract P).used e})
          (C₁ C₂ : {C : Finset V // C ∈ P.parts}),
          C₁ ∈ K.verts e ∧ C₂ ∈ K.verts e ∧ rPart C₁ ≠ rPart C₂ := by
      intro A B w
      induction hn : w.length using Nat.strong_induction_on generalizing A B with
      | ind n ih =>
        intro hne_AB
        cases w with
        | nil => exact absurd rfl hne_AB
        | @cons _ z _ hadj w' =>
          cases z with
          | inl A' =>
            by_cases hAA' : rPart A ≠ rPart A'
            · obtain ⟨_, e, _, hverts, _⟩ := expand_adj_inl_inl hadj
              refine ⟨e, A, A', ?_, ?_, hAA'⟩
              · rw [hverts]; exact Finset.mem_insert_self _ _
              · rw [hverts]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · push Not at hAA'
              exact ih _ (by rw [← hn, SimpleGraph.Walk.length_cons]; omega) w' rfl (hAA' ▸ hne_AB)
          | inr e =>
            cases w' with
            | @cons _ z₂ _ hadj₂ w'' =>
              cases z₂ with
              | inr e₂ => exact absurd hadj₂ (expand_not_adj_inr_inr e e₂)
              | inl A' =>
                by_cases hAA' : rPart A ≠ rPart A'
                · exact ⟨e.1, A, A', expand_adj_inl_inr hadj, expand_adj_inl_inr hadj₂.symm, hAA'⟩
                · push Not at hAA'
                  exact ih _ (by rw [← hn, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]; omega)
                    w'' rfl (hAA' ▸ hne_AB)
    obtain ⟨e, C₁, C₂, hC₁, hC₂, hne_C⟩ := hex_edge q hrPart_ne
    -- `e.1.1` crosses `R`!
    simp only [K, Quasigraph.complement, Hypergraph3.contract, imageParts, Finset.mem_filter,
      Finset.mem_attach, true_and] at hC₁ hC₂
    obtain ⟨w₁, hw₁⟩ := hC₁; obtain ⟨w₂, hw₂⟩ := hC₂
    simp only [Finset.mem_inter] at hw₁ hw₂
    have he_cross : Crosses R (H.verts e.1.1) :=
      ⟨rPart C₁, hrPart_mem C₁, rPart C₂, hrPart_mem C₂, hne_C,
        ⟨w₁, Finset.mem_inter.mpr ⟨hw₁.1, hrPart_sub C₁ hw₁.2⟩⟩,
        ⟨w₂, Finset.mem_inter.mpr ⟨hw₂.1, hrPart_sub C₂ hw₂.2⟩⟩⟩
    -- And since `¬ (π.contract P).used e.1`, `π.rep e.1.1` does NOT cross `P`, so either
    -- `π.rep e.1.1 = ∅` or `π.rep e.1.1 ⊆ Z ⊆ rPart Z ∈ R.parts`!
    have hnc_P : ¬ Crosses P (π.rep e.1.1) := by
      intro hc
      apply e.2
      dsimp only [Quasigraph.used, Quasigraph.contract]
      simp only [hc, ↓reduceIte]
      have h2 := (crosses_iff_two_le_card_imageParts P (π.rep e.1.1)).mp hc
      exact Finset.card_pos.mp (by omega)
    refine ⟨e.1.1, he_cross, ?_⟩
    rcases (not_crosses_iff_exists_part_subset P (π.rep e.1.1)).mp hnc_P with hemp | ⟨Z, hZ, hsubZ⟩
    · exact ⟨rPart X, hrPart_mem X, hemp ▸ Finset.empty_subset _⟩
    · exact ⟨rPart ⟨Z, hZ⟩, hrPart_mem ⟨Z, hZ⟩, hsubZ.trans (hrPart_sub ⟨Z, hZ⟩)⟩

end ExpandAcyclic

/-! ### Unified Counting Theorem (Theorem 4 & Section 9) -/

section Counting

open scoped Classical

variable {V E E' : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype E'] [DecidableEq E']
omit [DecidableEq E] in
/-- Exact identity between contracted vertex degree and cut size in `H`:
`(H.contract P).degree A = (H.cutEdges A.1).card`. -/
theorem Hypergraph3.degree_contract_eq_card_cutEdges (H : Hypergraph3 V E) (P : VPart V)
    (A : {C : Finset V // C ∈ P.parts}) :
    (H.contract P).degree A = (H.cutEdges A.1).card := by
  unfold Hypergraph3.degree Hypergraph3.cutEdges
  refine Finset.card_bij
    (fun e _ => e.1)
    (fun e he => ?_) (fun e₁ _ e₂ _ h => Subtype.ext h) (fun e he => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Hypergraph3.contract, imageParts,
      Finset.mem_attach] at he ⊢
    obtain ⟨u, hu⟩ := he
    simp only [Finset.mem_inter] at hu
    refine ⟨⟨u, hu.1, hu.2⟩, ?_⟩
    obtain ⟨B₁, hB₁, B₂, hB₂, hBne, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := e.2
    simp only [Finset.mem_inter] at hw₁ hw₂
    by_cases h1 : B₁ = A.1
    · refine ⟨w₂, hw₂.1, fun hw₂A => hBne (h1.trans (P.eq_of_mem_parts A.2 hB₂ hw₂A hw₂.2))⟩
    · refine ⟨w₁, hw₁.1, fun hw₁A => h1 (P.eq_of_mem_parts hB₁ A.2 hw₁.2 hw₁A)⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨⟨w₁, hw₁, hw₁A⟩, ⟨w₂, hw₂, hw₂nA⟩⟩ := he
    let B := P.part w₂
    have hB : B ∈ P.parts := P.part_mem.mpr (Finset.mem_univ w₂)
    have hw₂B : w₂ ∈ B := P.mem_part_self.mpr (Finset.mem_univ w₂)
    have hAB : A.1 ≠ B := fun h => hw₂nA (h ▸ hw₂B)
    have hcross : Crosses P (H.verts e) :=
      ⟨A.1, A.2, B, hB, hAB, ⟨w₁, Finset.mem_inter.mpr ⟨hw₁, hw₁A⟩⟩,
        ⟨w₂, Finset.mem_inter.mpr ⟨hw₂, hw₂B⟩⟩⟩
    refine ⟨⟨e, hcross⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Hypergraph3.contract, imageParts,
      Finset.mem_attach]
    exact ⟨w₁, Finset.mem_inter.mpr ⟨hw₁, hw₁A⟩⟩

omit [DecidableEq E] in
/-- **Unified Deficit Counting Theorem (Kaiser–Vrána 2012, Theorem 4 & Section 9):**
Suppose `H` is a `4`-edge-connected `3`-hypergraph on a finite nonempty vertex set `V`,
and `H'` is a `3`-hypergraph on `V` such that for every nontrivial partition `P` of `V`
(`2 ≤ P.parts.card`):
1. `∑ A ∈ P.parts, (H.contract P).degree A ≤ (∑ A ∈ P.parts, (H'.contract P).degree A) + d`
   for some `d ≤ 5`;
2. Every `3`-hyperedge `e'` of `H'.contract P` is only incident to classes `A` with
   `5 ≤ (H.contract P).degree A`.
Then `H'` admits an anticonnected quasitree `π` (`π.IsQuasitree ∧ AnticonnectedOn H' π Finset.univ`). -/
theorem exists_anticonnected_quasitree_of_deficit [Nonempty V]
    (H : Hypergraph3 V E) (H' : Hypergraph3 V E')
    (hConn4 : H.IsKEdgeConnected 4)
    (d : ℕ) (hd : d ≤ 5)
    (hdef : ∀ P : VPart V, 2 ≤ P.parts.card →
      (∑ A : {C : Finset V // C ∈ P.parts}, (H.contract P).degree A) ≤
      (∑ A : {C : Finset V // C ∈ P.parts}, (H'.contract P).degree A) + d)
    (h3deg : ∀ (P : VPart V), 2 ≤ P.parts.card →
      ∀ e' : {e : E' // Crosses P (H'.verts e)}, ((H'.contract P).verts e').card = 3 →
        ∀ A ∈ (H'.contract P).verts e', 5 ≤ (H.contract P).degree A) :
    ∃ π : Quasigraph H', π.IsQuasitree ∧ AnticonnectedOn H' π Finset.univ := by
  classical
  obtain ⟨π, P, hπAcyc, hπSkel⟩ := exists_acyclic_skeletal H'
  refine ⟨π, ?_⟩
  have hSolid : IsSolid H' π P := hπSkel.1
  have hCompAcyc : (π.contract P).complement.IsHyperAcyclic := hπSkel.2
  have hConAcyc : (π.contract P).IsAcyclic := π.contract_isAcyclic hπAcyc hSolid
  set n := P.parts.card
  have hn_pos : 1 ≤ n := by
    inhabit V
    exact Finset.card_pos.mpr ⟨P.part default, P.part_mem.mpr (Finset.mem_univ default)⟩
  have : Nonempty {C : Finset V // C ∈ P.parts} := by
    inhabit V
    exact ⟨⟨P.part default, P.part_mem.mpr (Finset.mem_univ default)⟩⟩
  have hcard_P : Fintype.card {C : Finset V // C ∈ P.parts} = n := Fintype.card_coe P.parts
  -- Case `n = 1`: `P = ⊤`, so `IsSolid H' π ⊤` directly gives connectedness AND anticonnectedness!
  by_cases hn1 : n = 1
  · have huniv_mem : (Finset.univ : Finset V) ∈ P.parts := by
      obtain ⟨A, hA_eq⟩ := Finset.card_eq_one.mp hn1
      have hA_mem : A ∈ P.parts := by rw [hA_eq]; exact Finset.mem_singleton_self A
      have hA_univ : A = Finset.univ := by
        ext v; simp only [Finset.mem_univ, iff_true]
        have hv : P.part v ∈ P.parts := P.part_mem.mpr (Finset.mem_univ v)
        rw [hA_eq, Finset.mem_singleton] at hv
        rw [← hv]; exact P.mem_part_self.mpr (Finset.mem_univ v)
      exact hA_univ ▸ hA_mem
    have hsolid_univ := hSolid Finset.univ huniv_mem
    refine ⟨⟨?_, hπAcyc⟩, hsolid_univ.2⟩
    rw [Multigraph.IsConnected, π.toMultigraph_toSimpleGraph]
    refine ⟨fun u v => ?_⟩
    have hp := hsolid_univ.1.2 u (Finset.mem_univ u) v (Finset.mem_univ v)
    induction hp with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hs ih => exact ih.trans hs.2.2.reachable
  -- Case `2 ≤ n`: apply the Kaiser–Vrána counting argument to `H'/P`!
  have hn2 : 2 ≤ n := by omega
  let HP' := H'.contract P
  let πP := π.contract P
  let K := πP.complement
  -- Define `m₂, m₃` (used 2- and 3-edges of `πP`) and `mb₂, mb₃` (unused 2- and 3-edges of `K`).
  set m₂ := (Finset.univ.filter fun e : {e : E' // Crosses P (H'.verts e)} =>
    πP.used e ∧ (HP'.verts e).card = 2).card
  set m₃ := (Finset.univ.filter fun e : {e : E' // Crosses P (H'.verts e)} =>
    πP.used e ∧ (HP'.verts e).card = 3).card
  set mb₂ := (Finset.univ.filter fun e : {e : {e : E' // Crosses P (H'.verts e)} // ¬ πP.used e} =>
    (K.verts e).card = 2).card
  set mb₃ := (Finset.univ.filter fun e : {e : {e : E' // Crosses P (H'.verts e)} // ¬ πP.used e} =>
    (K.verts e).card = 3).card
  -- Bound 1: `m₂ + m₃ + 1 ≤ n`, with equality iff `πP.toMultigraph.IsConnected`.
  have hused_card : Fintype.card {e : {e : E' // Crosses P (H'.verts e)} // πP.used e} = m₂ + m₃ := by
    rw [Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      have hge := HP'.card_verts_ge_two e
      have hle := HP'.card_verts_le_three e
      constructor
      · intro hu; rcases (show (HP'.verts e).card = 2 ∨ (HP'.verts e).card = 3 by omega) with h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  have hbound_tree : m₂ + m₃ + 1 ≤ n := by
    have h := πP.toMultigraph.card_edges_add_one_le πP.toMultigraph_isLoopless hConAcyc
    simpa [hused_card, hcard_P] using h
  have hiff_tree : πP.toMultigraph.IsConnected πP.toMultigraph_isLoopless ↔ m₂ + m₃ + 1 = n := by
    have h := πP.toMultigraph.isConnected_iff_card_edges_add_one πP.toMultigraph_isLoopless hConAcyc
    simpa [hused_card, hcard_P] using h
  -- Bound 2: `mb₂ + 2 * mb₃ + 1 ≤ n`, with equality iff `K.expand.IsConnected`.
  obtain ⟨hbound_comp, hiff_comp⟩ := K.card_expand_bound hCompAcyc
  rw [hcard_P] at hbound_comp hiff_comp
  -- Handshaking on `H'/P`: `∑ deg_{H'/P} = 2*(m₂ + mb₂) + 3*(m₃ + mb₃)`.
  have hdeg_sum_H' : (∑ A : {C : Finset V // C ∈ P.parts}, HP'.degree A) =
      2 * (m₂ + mb₂) + 3 * (m₃ + mb₃) := by
    rw [HP'.sum_degree]
    -- Partition edges of `HP'` into 4 disjoint buckets: `(used/unused) × (card 2 / card 3)`.
    have hmb2_eq : mb₂ = (Finset.univ.filter fun e : {e : E' // Crosses P (H'.verts e)} =>
        ¬ πP.used e ∧ (HP'.verts e).card = 2).card := by
      refine Finset.card_bij (fun e _ => e.1)
        (fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨e.2, he⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact ⟨⟨e, he.1⟩, by simpa [K, Quasigraph.complement] using he.2, rfl⟩)
    have hmb3_eq : mb₃ = (Finset.univ.filter fun e : {e : E' // Crosses P (H'.verts e)} =>
        ¬ πP.used e ∧ (HP'.verts e).card = 3).card := by
      refine Finset.card_bij (fun e _ => e.1)
        (fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨e.2, he⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact ⟨⟨e, he.1⟩, by simpa [K, Quasigraph.complement] using he.2, rfl⟩)
    set S2 := Finset.univ.filter fun e : {e : E' // Crosses P (H'.verts e)} => (HP'.verts e).card = 2
    set S3 := Finset.univ.filter fun e : {e : E' // Crosses P (H'.verts e)} => (HP'.verts e).card = 3
    have hS2_card : S2.card = m₂ + mb₂ := by
      rw [hmb2_eq, ← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2.1 h1.1
    have hS3_card : S3.card = m₃ + mb₃ := by
      rw [hmb3_eq, ← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2.1 h1.1
    have hunion : S2 ∪ S3 = Finset.univ := by
      ext e; simp only [S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hge := HP'.card_verts_ge_two e; have hle := HP'.card_verts_le_three e; omega
    have hdisj : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [S2, S3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [← hunion, Finset.sum_union hdisj]
    have hs2 : ∑ e ∈ S2, (HP'.verts e).card = 2 * S2.card := by
      calc ∑ e ∈ S2, (HP'.verts e).card = ∑ _e ∈ S2, 2 :=
            Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2)
        _ = 2 * S2.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hs3 : ∑ e ∈ S3, (HP'.verts e).card = 3 * S3.card := by
      calc ∑ e ∈ S3, (HP'.verts e).card = ∑ _e ∈ S3, 3 :=
            Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2)
        _ = 3 * S3.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [hs2, hs3, hS2_card, hS3_card]
  -- Lower bound on `∑ deg_{H/P}`: every class `A ∈ P` has `deg_{H/P}(A) ≥ 4` (since `n ≥ 2` and `H` is 4-edge-connected)!
  set S5 := Finset.univ.filter fun A : {C : Finset V // C ∈ P.parts} => 5 ≤ (H.contract P).degree A
  set n5 := S5.card
  have hdeg_ge4 : ∀ A : {C : Finset V // C ∈ P.parts}, 4 ≤ (H.contract P).degree A := by
    intro A
    rw [H.degree_contract_eq_card_cutEdges P A]
    have hne_univ : A.1 ≠ Finset.univ := by
      intro huniv
      obtain ⟨B₁, hB₁, B₂, hB₂, hBne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.parts.card)
      obtain ⟨B, hB, hBA⟩ : ∃ B ∈ P.parts, B ≠ A.1 := by
        by_cases h1 : B₁ = A.1; exact ⟨B₂, hB₂, h1 ▸ hBne.symm⟩; exact ⟨B₁, hB₁, h1⟩
      obtain ⟨w, hw⟩ := P.nonempty_of_mem_parts hB
      have hwA : w ∈ A.1 := by rw [huniv]; exact Finset.mem_univ w
      exact hBA (P.eq_of_mem_parts hB A.2 hw hwA)
    exact hConn4 A.1 (P.nonempty_of_mem_parts A.2) hne_univ
  have hdeg_sum_H : 4 * n + n5 ≤ ∑ A : {C : Finset V // C ∈ P.parts}, (H.contract P).degree A := by
    have hterm : ∀ A : {C : Finset V // C ∈ P.parts},
        (4 + if A ∈ S5 then 1 else 0) ≤ (H.contract P).degree A := by
      intro A
      split_ifs with hA
      · simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and] at hA; omega
      · have := hdeg_ge4 A; omega
    calc 4 * n + n5
        = ∑ A : {C : Finset V // C ∈ P.parts}, (4 + if A ∈ S5 then 1 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard_P, smul_eq_mul,
              Nat.mul_comm, Finset.sum_boole, Nat.cast_id]
            congr 1
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ ∑ A : {C : Finset V // C ∈ P.parts}, (H.contract P).degree A :=
            Finset.sum_le_sum (fun A _ => hterm A)
  -- Bound 3: `m₃ ≤ n5` (all used `3`-hyperedges of `πP` have BOTH endpoints in `S5`, forming an acyclic subgraph on `S5`)!
  have hm3_le_n5 : m₃ ≤ n5 := by
    let G5 := πP.simpleGraph.induce (S5 : Set {C : Finset V // C ∈ P.parts})
    have hG5Acyc : G5.IsAcyclic := by
      have hSGA : πP.simpleGraph.IsAcyclic := by
        rw [← πP.toMultigraph_toSimpleGraph]; exact hConAcyc.2
      exact hSGA.induce _
    have hle_G5 : G5.edgeFinset.card ≤ n5 := by
      have hle := isAcyclic_card_edgeFinset_le G5 hG5Acyc
      have hcard_S5 : Fintype.card (S5 : Set {C : Finset V // C ∈ P.parts}) = n5 := by
        change Fintype.card ↥S5 = S5.card
        exact Fintype.card_coe S5
      omega
    refine le_trans ?_ hle_G5
    -- Inject `F₃` into `G5.edgeFinset`!
    set F3 := Finset.univ.filter fun e : {e : E' // Crosses P (H'.verts e)} =>
      πP.used e ∧ (HP'.verts e).card = 3
    have hsub_S5 : ∀ e ∈ F3, ∀ A ∈ πP.rep e, A ∈ S5 := by
      intro e he A hA
      simp only [F3, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3deg P hn2 e he.2 A (πP.rep_sub e hA)
    have hpair_of_F3 : ∀ e ∈ F3, ∃ A B : {A // A ∈ S5},
        A ≠ B ∧ πP.rep e = {A.1, B.1} ∧ s(A, B) ∈ G5.edgeFinset := by
      intro e he
      have hu : πP.used e := (Finset.mem_filter.mp he).2.1
      have h2 := (πP.used_iff_card_eq_two e).mp hu
      obtain ⟨A, B, hAB, hrep⟩ := Finset.card_eq_two.mp h2
      have hAS5 : A ∈ S5 := hsub_S5 e he A (by rw [hrep]; exact Finset.mem_insert_self _ _)
      have hBS5 : B ∈ S5 := hsub_S5 e he B (by rw [hrep]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      refine ⟨⟨A, hAS5⟩, ⟨B, hBS5⟩, fun h => hAB (congrArg Subtype.val h), hrep, ?_⟩
      simp only [SimpleGraph.mem_edgeFinset, G5]
      exact ⟨hAB, e, by rw [hrep]; exact Finset.mem_insert_self _ _,
        by rw [hrep]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    -- Inject `F₃` into `G5.edgeFinset` via subtype injection (no dummy element needed)!
    have hmap_ex : ∀ e : F3,
        ∃ s : G5.edgeFinset,
          Sym2.map Subtype.val s.1 = πP.toMultigraph.ends ⟨e.1, (Finset.mem_filter.mp e.2).2.1⟩ := by
      intro ⟨e, he⟩
      obtain ⟨A, B, _, hrep, hmem⟩ := hpair_of_F3 e he
      refine ⟨⟨s(A, B), hmem⟩, ?_⟩
      simp only [Sym2.map_mk, Quasigraph.toMultigraph]
      exact (finsetPairSym2_eq_mk ((πP.used_iff_card_eq_two e).mp (Finset.mem_filter.mp he).2.1) hrep).symm
    have hcard_le : Fintype.card F3 ≤ Fintype.card G5.edgeFinset := by
      refine Fintype.card_le_of_injective (fun e => Classical.choose (hmap_ex e)) ?_
      intro e₁ e₂ heq
      dsimp only at heq
      have h1 := Classical.choose_spec (hmap_ex e₁)
      have h2 := Classical.choose_spec (hmap_ex e₂)
      have hend : πP.toMultigraph.ends ⟨e₁.1, (Finset.mem_filter.mp e₁.2).2.1⟩ =
          πP.toMultigraph.ends ⟨e₂.1, (Finset.mem_filter.mp e₂.2).2.1⟩ := by
        rw [← h1, ← h2, heq]
      exact Subtype.ext (congrArg
        (fun x : {e : {e : E' // Crosses P (H'.verts e)} // πP.used e} => x.1) (hConAcyc.1 hend))
    simpa only [Fintype.card_coe] using hcard_le
  -- Final arithmetic: if EITHER `m₂ + m₃ + 1 < n` OR `mb₂ + 2 * mb₃ + 1 < n`, contradiction!
  have hdefP := hdef P hn2
  rw [hdeg_sum_H'] at hdefP
  have hboth_eq : m₂ + m₃ + 1 = n ∧ mb₂ + 2 * mb₃ + 1 = n := by
    by_contra hnot
    have hstrict : (m₂ + m₃ + 1) + (mb₂ + 2 * mb₃ + 1) ≤ 2 * n - 1 := by omega
    -- `4*n + n5 ≤ 2*(m₂ + mb₂) + 3*(m₃ + mb₃) + d = 2*(m₂ + m₃ + mb₂ + 2*mb₃) + m₃ - mb₃ + d`
    -- `≤ 2*(2*n - 3) + m₃ - mb₃ + 5 = 4*n - 1 + m₃ - mb₃`, contradicting `m₃ ≤ n5`!
    omega
  exact ⟨π.isQuasitree_of_contract_connected hπAcyc hSolid (hiff_tree.mpr hboth_eq.1),
    anticonnectedOn_univ_of_complement_expand_connected hSolid (hiff_comp.mp hboth_eq.2)⟩

/-- **Theorem 4 (`t:spanning-tree`, Kaiser–Vrána 2012):**
Every `4`-edge-connected `3`-hypergraph `H` on a finite nonempty vertex set `V` in which no
`3`-hyperedge belongs to a `4`-edge-cut contains an anticonnected quasitree `π`
(`π.IsQuasitree ∧ AnticonnectedOn H π Finset.univ`). -/
theorem kaiser_vrana_spanning_quasitree [Nonempty V] (H : Hypergraph3 V E)
    (hConn4 : H.IsKEdgeConnected 4) (hNo3 : H.NoThreeEdgeInCutOfSize 4) :
    ∃ π : Quasigraph H, π.IsQuasitree ∧ AnticonnectedOn H π Finset.univ := by
  refine exists_anticonnected_quasitree_of_deficit H H hConn4 0 (by omega)
    (fun _ _ => by omega) (fun P hn2 e h3 A hA => ?_)
  rw [H.degree_contract_eq_card_cutEdges P A]
  have hne_univ : A.1 ≠ Finset.univ := by
    intro huniv
    obtain ⟨B₁, hB₁, B₂, hB₂, hBne⟩ := Finset.one_lt_card.mp (by omega : 1 < P.parts.card)
    obtain ⟨B, hB, hBA⟩ : ∃ B ∈ P.parts, B ≠ A.1 := by
      by_cases h1 : B₁ = A.1; exact ⟨B₂, hB₂, h1 ▸ hBne.symm⟩; exact ⟨B₁, hB₁, h1⟩
    obtain ⟨w, hw⟩ := P.nonempty_of_mem_parts hB
    exact hBA (P.eq_of_mem_parts hB A.2 hw (by rw [huniv]; exact Finset.mem_univ w))
  have hge4 : 4 ≤ (H.cutEdges A.1).card := hConn4 A.1 (P.nonempty_of_mem_parts A.2) hne_univ
  have he_card3 : (H.verts e.1).card = 3 := by
    have hle := H.card_verts_le_three e.1
    have hge : 3 ≤ (H.verts e.1).card := h3 ▸ card_imageParts_le P (H.verts e.1)
    omega
  have he_in_cut : e.1 ∈ H.cutEdges A.1 := by
    simp only [Hypergraph3.cutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Hypergraph3.contract, imageParts, Finset.mem_filter, Finset.mem_attach, true_and] at hA
    obtain ⟨u, hu⟩ := hA
    simp only [Finset.mem_inter] at hu
    refine ⟨⟨u, hu.1, hu.2⟩, ?_⟩
    obtain ⟨B₁, hB₁, B₂, hB₂, hBne, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := e.2
    simp only [Finset.mem_inter] at hw₁ hw₂
    by_cases h1 : B₁ = A.1
    · exact ⟨w₂, hw₂.1, fun hw₂A => hBne (h1.trans (P.eq_of_mem_parts A.2 hB₂ hw₂A hw₂.2))⟩
    · exact ⟨w₁, hw₁.1, fun hw₁A => h1 (P.eq_of_mem_parts hB₁ A.2 hw₁.2 hw₁A)⟩
  have hne4 : (H.cutEdges A.1).card ≠ 4 := fun h4 =>
    hNo3 A.1 (P.nonempty_of_mem_parts A.2) hne_univ h4 e.1 he_in_cut he_card3
  omega

end Counting

end KaiserVrana
