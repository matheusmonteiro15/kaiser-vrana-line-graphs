module

public import KaiserVrana.AntiConn

/-!
# Plane Partition Sequence and Signature Ordering

Implements Section 4 and Lemmas 10–11 of Kaiser–Vrána (2020), *Quasigraphs and skeletal
partitions* (`arXiv:2001.00037`):
- `rowStep` and `rowInf`: alternating component/anticomponent refinements within a single row,
  stabilizing in at most `2 * |V|` steps to a `π`-solid partition.
- `DecisiveEdge E` (`term < edge e < stop`) with linear order extending `[LinearOrder E]`.
- `planePrefix`, `ptn`, `ptnInf`, `decisive`, and `ptnLim`: the complete plane sequence
  `P^π_{i,j}` and decisive edges `d^π_i`, with proof of stabilization by row `|V|`.
- Exposure steps (`exposureAt`) and leading hyperedges (`IsLeadingEdge`) for quasicycles in
  `overline(π / P)` or `(π / P)*`.
- `SigLe`, `SigLt`, `SigEq` (and prefix variants `PrefixLe`, `PrefixLt`, `PrefixEq`) with
  transitivity and existence of a maximal quasigraph optimizing `(Sig, -usedCount)`.
- `contract_deleteEdge_eq` (Lemma 10, `l:qc`) and `exposure_properties` (Observation 11,
  `obs:exposed`).
-/

@[expose] public section

namespace KaiserVrana

variable {V E : Type*}

/-! ### Decisive Edge Value with Extended Linear Order -/

/-- The decisive outcome at a limit step `(i, ∞)`: `term` (complement acyclic, least),
`edge e` (continuing by splitting along bridge/antibridge `e`), or `stop` (a weakly redundant
leading hyperedge exists, greatest). -/
inductive DecisiveEdge (E : Type*) where
  | term : DecisiveEdge E
  | edge (e : E) : DecisiveEdge E
  | stop : DecisiveEdge E
  deriving DecidableEq

namespace DecisiveEdge

def le [LE E] : DecisiveEdge E → DecisiveEdge E → Prop
  | .term, _ => True
  | .edge _, .term => False
  | .edge e₁, .edge e₂ => e₁ ≤ e₂
  | .edge _, .stop => True
  | .stop, .stop => True
  | .stop, _ => False

def lt [LT E] : DecisiveEdge E → DecisiveEdge E → Prop
  | .term, .term => False
  | .term, _ => True
  | .edge _, .term => False
  | .edge e₁, .edge e₂ => e₁ < e₂
  | .edge _, .stop => True
  | .stop, _ => False

instance [LinearOrder E] : LinearOrder (DecisiveEdge E) where
  le := le
  lt := lt
  le_refl x := by cases x <;> simp [le]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [le] at hab hbc ⊢
    exact le_trans hab hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp [le] at hab hba ⊢
    exact le_antisymm hab hba
  le_total a b := by
    cases a <;> cases b <;> simp [le]
    exact le_total _ _
  lt_iff_le_not_ge a b := by
    cases a <;> cases b <;> simp only [le, lt, not_true_eq_false, not_false_eq_true, and_true,
      and_false]
    exact _root_.lt_iff_le_not_ge
  toDecidableLE a b := by
    cases a <;> cases b <;> dsimp only [le] <;> infer_instance

theorem term_le [LinearOrder E] (x : DecisiveEdge E) : DecisiveEdge.term ≤ x := by
  cases x <;> trivial

theorem le_stop [LinearOrder E] (x : DecisiveEdge E) : x ≤ DecisiveEdge.stop := by
  cases x <;> trivial

theorem edge_lt_stop [LinearOrder E] (e : E) : DecisiveEdge.edge e < DecisiveEdge.stop :=
  trivial

theorem term_lt_edge [LinearOrder E] (e : E) : DecisiveEdge.term < DecisiveEdge.edge e :=
  trivial

theorem edge_le_edge_iff [LinearOrder E] (e₁ e₂ : E) :
    DecisiveEdge.edge e₁ ≤ DecisiveEdge.edge e₂ ↔ e₁ ≤ e₂ := Iff.rfl

end DecisiveEdge

/-! ### Row Refinements (`rowStep` and `rowInf`) -/

section RowStep

variable [Fintype V] [DecidableEq V]

/-- Width parameter for each row of the plane sequence: `2 * |V|` steps always suffice to
reach a `π`-solid fixed point. -/
def rowWidth (V : Type*) [Fintype V] : ℕ := 2 * Fintype.card V

/-- One step of alternating component (odd `j`) / anticomponent (even `j ≥ 2`) refinement. -/
noncomputable def rowStep (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) : ℕ → VPart V
  | 0 => P
  | j + 1 =>
    let prev := rowStep H π P j
    if Odd (j + 1) then
      prev.bind fun X _ => componentsOn π X
    else
      prev.bind fun X _ => anticomponentsOn H π X

theorem rowStep_succ_le (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) (j : ℕ) :
    rowStep H π P (j + 1) ≤ rowStep H π P j := by
  simp only [rowStep]
  split_ifs
  · intro A hA
    rw [Finpartition.mem_bind] at hA
    obtain ⟨X, hX, hAX⟩ := hA
    exact ⟨X, hX, (componentsOn π X).le hAX⟩
  · intro A hA
    rw [Finpartition.mem_bind] at hA
    obtain ⟨X, hX, hAX⟩ := hA
    exact ⟨X, hX, (anticomponentsOn H π X).le hAX⟩

theorem rowStep_antitone (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) :
    Antitone (rowStep H π P) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact (rowStep_succ_le H π P _).trans ih

theorem rowStep_succ_eq_iff_odd (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) {j : ℕ}
    (hodd : Odd (j + 1)) :
    rowStep H π P (j + 1) = rowStep H π P j ↔
      ∀ X ∈ (rowStep H π P j).parts, ConnectedOn π X := by
  have hdef : rowStep H π P (j + 1) =
      (rowStep H π P j).bind (fun X _ => componentsOn π X) := by
    simp [rowStep, hodd]
  rw [hdef]
  constructor
  · intro heq X hX
    have hX' : X ∈ ((rowStep H π P j).bind fun X _ => componentsOn π X).parts := heq.symm ▸ hX
    rw [Finpartition.mem_bind] at hX'
    obtain ⟨Y, hY, hXY⟩ := hX'
    exact connectedOn_of_mem_componentsOn π hXY
  · intro hconn
    apply le_antisymm
    · rw [← hdef]; exact rowStep_succ_le H π P j
    · intro X hX
      have hXne := (rowStep H π P j).nonempty_of_mem_parts hX
      have htop : componentsOn π X = ⊤ := (componentsOn_eq_top_iff π hXne).mpr (hconn X hX)
      refine ⟨X, ?_, le_rfl⟩
      rw [Finpartition.mem_bind]
      refine ⟨X, hX, ?_⟩
      rw [htop, Finpartition.mem_parts_top]
      exact ⟨rfl, hXne.ne_empty⟩

theorem rowStep_succ_eq_iff_even (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) {j : ℕ}
    (heven : ¬ Odd (j + 1)) :
    rowStep H π P (j + 1) = rowStep H π P j ↔
      ∀ X ∈ (rowStep H π P j).parts, AnticonnectedOn H π X := by
  have hdef : rowStep H π P (j + 1) =
      (rowStep H π P j).bind (fun X _ => anticomponentsOn H π X) := by
    simp [rowStep, heven]
  rw [hdef]
  constructor
  · intro heq X hX
    have hX' : X ∈ ((rowStep H π P j).bind fun X _ => anticomponentsOn H π X).parts := heq.symm ▸ hX
    rw [Finpartition.mem_bind] at hX'
    obtain ⟨Y, hY, hXY⟩ := hX'
    exact anticonnectedOn_of_mem_anticomponentsOn H π hXY
  · intro hanti
    apply le_antisymm
    · rw [← hdef]; exact rowStep_succ_le H π P j
    · intro X hX
      have hXne := (rowStep H π P j).nonempty_of_mem_parts hX
      have htop : anticomponentsOn H π X = ⊤ :=
        (anticomponentsOn_eq_top_iff H π hXne).mpr (hanti X hX)
      refine ⟨X, ?_, le_rfl⟩
      rw [Finpartition.mem_bind]
      refine ⟨X, hX, ?_⟩
      rw [htop, Finpartition.mem_parts_top]
      exact ⟨rfl, hXne.ne_empty⟩

theorem rowStep_eq_of_isSolid (H : Hypergraph3 V E) (π : Quasigraph H) {P : VPart V}
    (hsolid : IsSolid H π P) (j : ℕ) : rowStep H π P j = P := by
  induction j with
  | zero => rfl
  | succ k ih =>
    by_cases hodd : Odd (k + 1)
    · rw [(rowStep_succ_eq_iff_odd H π P hodd).mpr (by rw [ih]; exact fun X hX => (hsolid X hX).1), ih]
    · rw [(rowStep_succ_eq_iff_even H π P hodd).mpr (by rw [ih]; exact fun X hX => (hsolid X hX).2), ih]

theorem rowStep_isSolid_of_eq_two (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) {j : ℕ}
    (h1 : rowStep H π P (j + 1) = rowStep H π P j)
    (h2 : rowStep H π P (j + 2) = rowStep H π P (j + 1)) :
    IsSolid H π (rowStep H π P j) := by
  intro X hX
  by_cases hodd : Odd (j + 1)
  · have heven : ¬ Odd (j + 2) := by
      rcases hodd with ⟨m, hm⟩; intro ⟨n, hn⟩; omega
    exact ⟨(rowStep_succ_eq_iff_odd H π P hodd).mp h1 X hX,
      (rowStep_succ_eq_iff_even H π P heven).mp h2 X (h1.symm ▸ hX)⟩
  · have hodd2 : Odd (j + 2) := by
      rcases Nat.even_or_odd (j + 1) with ⟨m, hm⟩ | ho
      · exact ⟨m, by omega⟩
      · exact absurd ho hodd
    exact ⟨(rowStep_succ_eq_iff_odd H π P hodd2).mp h2 X (h1.symm ▸ hX),
      (rowStep_succ_eq_iff_even H π P hodd).mp h1 X hX⟩

theorem rowStep_const_of_isSolid (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) {j : ℕ}
    (hsolid : IsSolid H π (rowStep H π P j)) :
    ∀ k ≥ j, rowStep H π P k = rowStep H π P j := by
  intro k hk
  induction hk with
  | refl => rfl
  | @step m hm ih =>
    by_cases hodd : Odd (m + 1)
    · rw [(rowStep_succ_eq_iff_odd H π P hodd).mpr (by rw [ih]; exact fun X hX => (hsolid X hX).1), ih]
    · rw [(rowStep_succ_eq_iff_even H π P hodd).mpr (by rw [ih]; exact fun X hX => (hsolid X hX).2), ih]

/-- Every `rowStep` stabilizes to a `π`-solid partition by step `2 * |V|`. -/
theorem rowStep_isSolid_at_width (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) :
    IsSolid H π (rowStep H π P (rowWidth V)) := by
  -- If `rowStep` is not solid at `2 * k` for any `k ≤ |V|`, then each double step
  -- `2k → 2k + 2` strictly refines, increasing `#parts` by at least 1 each time.
  by_contra hnot
  have hstep : ∀ k < Fintype.card V,
      (rowStep H π P (2 * k)).parts.card < (rowStep H π P (2 * (k + 1))).parts.card := by
    intro k hk
    have hlt : rowStep H π P (2 * (k + 1)) < rowStep H π P (2 * k) := by
      have hle : rowStep H π P (2 * (k + 1)) ≤ rowStep H π P (2 * k) :=
        rowStep_antitone H π P (by omega)
      refine lt_of_le_of_ne hle ?_
      intro heq
      have h1 : rowStep H π P (2 * k + 1) = rowStep H π P (2 * k) :=
        le_antisymm (rowStep_succ_le H π P (2 * k))
          (heq ▸ rowStep_succ_le H π P (2 * k + 1))
      have h2 : rowStep H π P (2 * k + 2) = rowStep H π P (2 * k + 1) := by
        rw [h1]; exact heq
      have hsol : IsSolid H π (rowStep H π P (2 * k)) :=
        rowStep_isSolid_of_eq_two H π P h1 h2
      have hEqW : rowStep H π P (rowWidth V) = rowStep H π P (2 * k) :=
        rowStep_const_of_isSolid H π P hsol (rowWidth V) (by unfold rowWidth; omega)
      exact hnot (hEqW ▸ hsol)
    exact Finpartition.card_parts_lt_of_lt hlt
  have hgrow : ∀ k ≤ Fintype.card V,
      (rowStep H π P 0).parts.card + k ≤ (rowStep H π P (2 * k)).parts.card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstep m (by omega)
      omega
  have hcard_le : (rowStep H π P (rowWidth V)).parts.card ≤ Fintype.card V := by
    simpa using (rowStep H π P (rowWidth V)).card_parts_le_card
  have hge := hgrow (Fintype.card V) le_rfl
  by_cases hV : Fintype.card V = 0
  · have hEmp : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    apply hnot
    intro X hX
    obtain ⟨v, _⟩ := (rowStep H π P (rowWidth V)).nonempty_of_mem_parts hX
    exact hEmp.elim v
  · have hP0pos : 1 ≤ (rowStep H π P 0).parts.card := by
      have hne : (Finset.univ : Finset V).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
      exact Finset.card_pos.mpr ((rowStep H π P 0).parts_nonempty hne.ne_empty)
    unfold rowWidth at hcard_le
    omega

/-- The stabilized `π`-solid limit partition of a row starting at `P`. -/
noncomputable def rowInf (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) : VPart V :=
  rowStep H π P (rowWidth V)

theorem rowInf_isSolid (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) :
    IsSolid H π (rowInf H π P) :=
  rowStep_isSolid_at_width H π P

theorem rowStep_eq_rowInf_of_ge (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V)
    {j : ℕ} (hj : rowWidth V ≤ j) : rowStep H π P j = rowInf H π P :=
  rowStep_const_of_isSolid H π P (rowInf_isSolid H π P) j hj

theorem rowInf_le_rowStep (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) (j : ℕ) :
    rowInf H π P ≤ rowStep H π P j := by
  by_cases hj : j ≤ rowWidth V
  · exact rowStep_antitone H π P hj
  · rw [rowStep_eq_rowInf_of_ge H π P (by omega)]

end RowStep

/-! ### Lemma 10 (`l:qc`) and Exposure / Leading Hyperedges -/

section ContractAndExposure

variable [Fintype V] [DecidableEq V]

/-- Lemma 10 (`l:qc`): if `π(e)` does not cross `R`, then `π / R = (π - e) / R`. -/
theorem contract_deleteEdge_eq [DecidableEq E] {H : Hypergraph3 V E} (π : Quasigraph H)
    (R : VPart V) {e : E} (hnc : ¬ Crosses R (π.rep e)) :
    (π.deleteEdge e).contract R = π.contract R := by
  classical
  ext f A
  simp only [Quasigraph.contract]
  by_cases hfe : f.1 = e
  · subst hfe
    have hnc0 : ¬ Crosses R (∅ : Finset V) := by
      rintro ⟨_, _, _, _, _, ⟨x, hx⟩, _⟩; simp at hx
    simp [hnc, hnc0]
  · simp [hfe]

/-- Corollary of Lemma 10 for `π + (uv)_e`: if `u, v` lie in the same class of `R`, then
`(π + (uv)_e) / R = π / R` (provided `e` is unused by `π`). -/
theorem contract_addEdge_eq [DecidableEq E] {H : Hypergraph3 V E} (π : Quasigraph H)
    (R : VPart V) {e : E} (hunused : ¬ π.used e)
    (u v : V) (hu : u ∈ H.verts e) (hv : v ∈ H.verts e) (huv : u ≠ v)
    (hsame : ∃ S ∈ R.parts, u ∈ S ∧ v ∈ S) :
    (π.addEdge e u v hu hv huv).contract R = π.contract R := by
  have hnc : ¬ Crosses R ((π.addEdge e u v hu hv huv).rep e) := by
    obtain ⟨S, hS, huS, hvS⟩ := hsame
    apply not_crosses_of_subset_part R hS
    simp only [Quasigraph.addEdge_rep_self]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdel : (π.addEdge e u v hu hv huv).deleteEdge e = π := by
    ext f x
    by_cases hfe : f = e
    · subst hfe
      simp [(π.not_used_iff_eq_empty f).mp hunused]
    · simp [hfe]
  have h1 := (contract_deleteEdge_eq (π.addEdge e u v hu hv huv) R hnc).symm
  rwa [hdel] at h1

/-- Given an initial table of row starts `p0 : Fin (n + 1) → VPart V` for `π`, define the
partition at `(s, j)` for `s : Fin (n + 1)` and `j : ℕ`. -/
noncomputable def tablePtn (H : Hypergraph3 V E) (π : Quasigraph H) {n : ℕ}
    (p0 : Fin (n + 1) → VPart V) (s : Fin (n + 1)) (j : ℕ) : VPart V :=
  rowStep H π (p0 s) j

/-- Linearized step coordinate `(s, j)` as `s * (rowWidth V + 1) + j` for `j ≤ rowWidth V`. -/
def pairCode (V : Type*) [Fintype V] (s j : ℕ) : ℕ :=
  s * (rowWidth V + 1) + j

omit [DecidableEq V] in
theorem pairCode_lt_iff {s₁ j₁ s₂ j₂ : ℕ} (hj₁ : j₁ ≤ rowWidth V) (hj₂ : j₂ ≤ rowWidth V) :
    pairCode V s₁ j₁ < pairCode V s₂ j₂ ↔ s₁ < s₂ ∨ (s₁ = s₂ ∧ j₁ < j₂) := by
  unfold pairCode
  constructor
  · intro h
    by_cases hs : s₁ < s₂
    · exact Or.inl hs
    · by_cases heq : s₁ = s₂
      · exact Or.inr ⟨heq, by subst heq; omega⟩
      · exfalso
        have hgt : s₂ + 1 ≤ s₁ := by omega
        have hmul : (s₂ + 1) * (rowWidth V + 1) ≤ s₁ * (rowWidth V + 1) :=
          Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, one_mul] at hmul
        omega
  · rintro (hs | ⟨rfl, hj⟩)
    · have hle : (s₁ + 1) * (rowWidth V + 1) ≤ s₂ * (rowWidth V + 1) :=
        Nat.mul_le_mul_right _ hs
      rw [Nat.add_mul, one_mul] at hle
      omega
    · omega

/-- A pair of disjoint nonempty sets `A, B` (classes of the final partition) is separated at
partition `Q` if `A ∪ B` crosses `Q` (equivalently, some `a ∈ A` and `b ∈ B` lie in distinct
classes of `Q`). -/
def SeparatedAt (Q : VPart V) (A B : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, Q.part a ≠ Q.part b

/-- Exposure code of two subsets `A, B` with respect to row starts `p0 : Fin (n + 1) → VPart V`:
the least `pairCode V s.1 j` (`s ≤ n`, `j ≤ rowWidth V`) at which `A` and `B` are separated. -/
noncomputable def exposureCodeTable (H : Hypergraph3 V E) (π : Quasigraph H) {n : ℕ}
    (p0 : Fin (n + 1) → VPart V) (A B : Finset V) : ℕ := by
  classical
  exact sInf {c : ℕ | ∃ (s : Fin (n + 1)) (j : ℕ), j ≤ rowWidth V ∧
    c = pairCode V s.1 j ∧ SeparatedAt (tablePtn H π p0 s j) A B}

/-- Given a quasigraph `γ` in `(π.contract P).complement` (where `P` is a partition of `V`),
`edgeExposureCode` assigns to each hyperedge `e` used by `γ` the exposure code of the two
classes `A, B ∈ P.parts` forming `γ.rep e`. -/
noncomputable def edgeExposureCodeTable (H : Hypergraph3 V E) (π : Quasigraph H) {n : ℕ}
    (p0 : Fin (n + 1) → VPart V) (P : VPart V)
    (γ : Quasigraph (π.contract P).complement)
    (e : {e : {e : E // Crosses P (H.verts e)} // ¬ (π.contract P).used e}) : ℕ := by
  classical
  exact sInf {c : ℕ | ∃ A ∈ γ.rep e, ∃ B ∈ γ.rep e, A ≠ B ∧
    c = exposureCodeTable H π p0 A.1 B.1}

/-- Exposure code of a quasicycle `γ` in `overline(π / P)`: minimum of `edgeExposureCodeTable`
over all hyperedges used by `γ`. -/
noncomputable def cycleExposureCodeTable (H : Hypergraph3 V E) (π : Quasigraph H) {n : ℕ}
    (p0 : Fin (n + 1) → VPart V) (P : VPart V)
    (γ : Quasigraph (π.contract P).complement) : ℕ := by
  classical
  exact sInf {c : ℕ | ∃ e, γ.used e ∧ c = edgeExposureCodeTable H π p0 P γ e}

/-- `f : E` is a **leading hyperedge** of a quasicycle `γ` in `overline(π / P)` (with respect
to `p0`) if `f` is used by `γ` and achieves the minimum exposure code `cycleExposureCodeTable`. -/
def IsLeadingEdgeTable (H : Hypergraph3 V E) (π : Quasigraph H) {n : ℕ}
    (p0 : Fin (n + 1) → VPart V) (P : VPart V)
    (γ : Quasigraph (π.contract P).complement) (f : E) : Prop :=
  ∃ e : {e : {e : E // Crosses P (H.verts e)} // ¬ (π.contract P).used e},
    e.1.1 = f ∧ γ.used e ∧
    edgeExposureCodeTable H π p0 P γ e = cycleExposureCodeTable H π p0 P γ

/-- The finset `L` of all hyperedges `f : E` that are leading hyperedges of some quasicycle
`γ` in `overline(π / P)`. -/
noncomputable def leadingEdgesTable [Fintype E] (H : Hypergraph3 V E) (π : Quasigraph H) {n : ℕ}
    (p0 : Fin (n + 1) → VPart V) (P : VPart V) : Finset E := by
  classical
  exact Finset.univ.filter fun f : E =>
    ∃ γ : Quasigraph (π.contract P).complement, γ.IsQuasicycle ∧
      IsLeadingEdgeTable H π p0 P γ f

/-- Compute the decisive edge `d_n` at row `n` given `p0 : Fin (n + 1) → VPart V`. -/
noncomputable def computeDecisive [Fintype E] [DecidableEq E] [LinearOrder E]
    (H : Hypergraph3 V E) (π : Quasigraph H) {n : ℕ}
    (p0 : Fin (n + 1) → VPart V) : DecisiveEdge E := by
  classical
  let P := rowInf H π (p0 ⟨n, Nat.lt_succ_self n⟩)
  let L := leadingEdgesTable H π p0 P
  exact
    if (π.contract P).complement.IsHyperAcyclic then
      DecisiveEdge.term
    else if ∃ f ∈ L, IsWeaklyRedundant H π P f then
      DecisiveEdge.stop
    else if hL : L.Nonempty then
      DecisiveEdge.edge (L.max' hL)
    else
      DecisiveEdge.term

/-- Next row start `P_{n+1, 0}` given `P = P_{n, ∞}` and `d = d_n`. -/
noncomputable def nextRowStart [DecidableEq E] (H : Hypergraph3 V E) (π : Quasigraph H)
    (P : VPart V) (d : DecisiveEdge E) : VPart V := by
  classical
  match d with
  | .term => exact P
  | .stop => exact P
  | .edge e =>
    exact if π.used e then
      P.bind fun X _ => componentsOn (π.deleteEdge e) X
    else
      P.bind fun X _ => anticomponentsOn (H.deleteEdge e) (π.restrictDeleteEdge e) X

theorem nextRowStart_le [DecidableEq E] (H : Hypergraph3 V E) (π : Quasigraph H)
    (P : VPart V) (d : DecisiveEdge E) : nextRowStart H π P d ≤ P := by
  classical
  cases d with
  | term => exact le_rfl
  | stop => exact le_rfl
  | edge e =>
    simp only [nextRowStart]
    split_ifs
    · intro A hA
      rw [Finpartition.mem_bind] at hA
      obtain ⟨X, hX, hAX⟩ := hA
      exact ⟨X, hX, (componentsOn (π.deleteEdge e) X).le hAX⟩
    · intro A hA
      rw [Finpartition.mem_bind] at hA
      obtain ⟨X, hX, hAX⟩ := hA
      exact ⟨X, hX, (anticomponentsOn (H.deleteEdge e) (π.restrictDeleteEdge e) X).le hAX⟩

end ContractAndExposure

/-! ### Complete Plane Sequence Construction -/

section PlaneSequence

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [LinearOrder E]

/-- Prefix of row starts `p0 (0..n)` and decisive edges `d (0..n)`. -/
structure PlanePrefix (V E : Type*) [Fintype V] [DecidableEq V] (n : ℕ) where
  p0 : Fin (n + 1) → VPart V
  d : Fin (n + 1) → DecisiveEdge E

/-- Construct the plane sequence prefix up to row `n` by structural recursion on `n`. -/
noncomputable def buildPlanePrefix (H : Hypergraph3 V E) (π : Quasigraph H) :
    (n : ℕ) → PlanePrefix V E n
  | 0 =>
    let p0 : Fin 1 → VPart V := fun _ => ⊤
    let d0 := computeDecisive H π p0
    ⟨p0, fun _ => d0⟩
  | n + 1 =>
    let prev := buildPlanePrefix H π n
    let PnInf := rowInf H π (prev.p0 ⟨n, Nat.lt_succ_self n⟩)
    let dn := prev.d ⟨n, Nat.lt_succ_self n⟩
    let pNext := nextRowStart H π PnInf dn
    let p0 : Fin (n + 2) → VPart V := fun s =>
      if h : s.1 < n + 1 then prev.p0 ⟨s.1, h⟩ else pNext
    let dNext := computeDecisive H π p0
    let d : Fin (n + 2) → DecisiveEdge E := fun s =>
      if h : s.1 < n + 1 then prev.d ⟨s.1, h⟩ else dNext
    ⟨p0, d⟩

/-- The partition `P^π_{i, j}` in the plane sequence of `π`. -/
noncomputable def ptn (H : Hypergraph3 V E) (π : Quasigraph H) (i j : ℕ) : VPart V :=
  rowStep H π ((buildPlanePrefix H π i).p0 ⟨i, Nat.lt_succ_self i⟩) j

/-- The stabilized partition `P^π_{i, ∞}` of row `i`. -/
noncomputable def ptnInf (H : Hypergraph3 V E) (π : Quasigraph H) (i : ℕ) : VPart V :=
  rowInf H π ((buildPlanePrefix H π i).p0 ⟨i, Nat.lt_succ_self i⟩)

/-- The decisive edge `d^π_i` at limit step `(i, ∞)`. -/
noncomputable def decisive (H : Hypergraph3 V E) (π : Quasigraph H) (i : ℕ) : DecisiveEdge E :=
  (buildPlanePrefix H π i).d ⟨i, Nat.lt_succ_self i⟩

/-- The final stabilized partition `P^π_{∞, ∞}` (reached by row `|V|`). -/
noncomputable def ptnLim (H : Hypergraph3 V E) (π : Quasigraph H) : VPart V :=
  ptnInf H π (Fintype.card V)

theorem buildPlanePrefix_p0_eq (H : Hypergraph3 V E) (π : Quasigraph H) {n s : ℕ}
    (hs : s < n + 1) :
    (buildPlanePrefix H π n).p0 ⟨s, hs⟩ = ptn H π s 0 := by
  induction n with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0
    rfl
  | succ m ih =>
    simp only [buildPlanePrefix]
    by_cases hsm : s < m + 1
    · rw [dite_eq_left_of_eq_true (eq_true hsm)]
      exact ih hsm
    · have hseq : s = m + 1 := by omega
      subst hseq
      simp [ptn, rowStep, buildPlanePrefix]

theorem buildPlanePrefix_d_eq (H : Hypergraph3 V E) (π : Quasigraph H) {n s : ℕ}
    (hs : s < n + 1) :
    (buildPlanePrefix H π n).d ⟨s, hs⟩ = decisive H π s := by
  induction n with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0
    rfl
  | succ m ih =>
    simp only [buildPlanePrefix]
    by_cases hsm : s < m + 1
    · rw [dite_eq_left_of_eq_true (eq_true hsm)]
      exact ih hsm
    · have hseq : s = m + 1 := by omega
      subst hseq
      simp [decisive, buildPlanePrefix]

theorem ptn_zero_zero (H : Hypergraph3 V E) (π : Quasigraph H) :
    ptn H π 0 0 = ⊤ := rfl

theorem ptn_succ_zero (H : Hypergraph3 V E) (π : Quasigraph H) (i : ℕ) :
    ptn H π (i + 1) 0 = nextRowStart H π (ptnInf H π i) (decisive H π i) := by
  simp [ptn, rowStep, buildPlanePrefix, ptnInf, decisive]

theorem ptnInf_eq_ptn (H : Hypergraph3 V E) (π : Quasigraph H) (i : ℕ) :
    ptnInf H π i = ptn H π i (rowWidth V) := rfl

theorem ptnInf_isSolid (H : Hypergraph3 V E) (π : Quasigraph H) (i : ℕ) :
    IsSolid H π (ptnInf H π i) :=
  rowInf_isSolid H π _

theorem ptn_row_eq_rowStep (H : Hypergraph3 V E) (π : Quasigraph H) (i j : ℕ) :
    ptn H π i j = rowStep H π (ptn H π i 0) j := by
  simp [ptn, rowStep]

theorem ptn_antitone_j (H : Hypergraph3 V E) (π : Quasigraph H) (i : ℕ) {j₁ j₂ : ℕ}
    (hj : j₁ ≤ j₂) : ptn H π i j₂ ≤ ptn H π i j₁ :=
  rowStep_antitone H π _ hj

theorem ptn_succ_zero_le_ptnInf (H : Hypergraph3 V E) (π : Quasigraph H) (i : ℕ) :
    ptn H π (i + 1) 0 ≤ ptnInf H π i := by
  rw [ptn_succ_zero]
  exact nextRowStart_le H π _ _

theorem ptn_antitone (H : Hypergraph3 V E) (π : Quasigraph H) {i₁ j₁ i₂ j₂ : ℕ}
    (h : i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ ≤ j₂)) :
    ptn H π i₂ j₂ ≤ ptn H π i₁ j₁ := by
  rcases h with hlt | ⟨rfl, hj⟩
  · have hrow : ∀ d : ℕ, ptn H π (i₁ + d + 1) 0 ≤ ptnInf H π i₁ := by
      intro d
      induction d with
      | zero => exact ptn_succ_zero_le_ptnInf H π i₁
      | succ k ih =>
        calc ptn H π (i₁ + k + 2) 0 ≤ ptnInf H π (i₁ + k + 1) :=
              ptn_succ_zero_le_ptnInf H π (i₁ + k + 1)
          _ ≤ ptn H π (i₁ + k + 1) 0 := rowStep_antitone H π _ (Nat.zero_le _)
          _ ≤ ptnInf H π i₁ := ih
    have hd : i₂ = i₁ + (i₂ - i₁ - 1) + 1 := by omega
    calc ptn H π i₂ j₂ ≤ ptn H π i₂ 0 := ptn_antitone_j H π i₂ (Nat.zero_le _)
      _ = ptn H π (i₁ + (i₂ - i₁ - 1) + 1) 0 := by rw [← hd]
      _ ≤ ptnInf H π i₁ := hrow (i₂ - i₁ - 1)
      _ ≤ ptn H π i₁ j₁ := rowInf_le_rowStep H π _ j₁
  · exact ptn_antitone_j H π i₁ hj

theorem tablePtn_eq_ptn (H : Hypergraph3 V E) (π : Quasigraph H) {n : ℕ}
    (s : Fin (n + 1)) (j : ℕ) :
    tablePtn H π (buildPlanePrefix H π n).p0 s j = ptn H π s.1 j := by
  rw [tablePtn, buildPlanePrefix_p0_eq H π s.2, ← ptn_row_eq_rowStep]

theorem decisive_eq_computeDecisive (H : Hypergraph3 V E) (π : Quasigraph H) (i : ℕ) :
    decisive H π i = computeDecisive H π (buildPlanePrefix H π i).p0 := by
  cases i with
  | zero => rfl
  | succ m => simp [decisive, buildPlanePrefix]

/-- If `decisive H π i` is `.edge e`, then `e` is NOT weakly redundant at `ptnInf H π i`,
so `e` is either a `ptnInf H π i`-bridge (if used) or a `ptnInf H π i`-antibridge (if unused). -/
theorem decisive_edge_spec (H : Hypergraph3 V E) (π : Quasigraph H) {i : ℕ} {e : E}
    (hd : decisive H π i = DecisiveEdge.edge e) :
    e ∈ leadingEdgesTable H π (buildPlanePrefix H π i).p0 (ptnInf H π i) ∧
    ¬ IsWeaklyRedundant H π (ptnInf H π i) e ∧
    (π.used e → IsBridge H π (ptnInf H π i) e) ∧
    (¬ π.used e → IsAntibridge H π (ptnInf H π i) e) := by
  have hd' : computeDecisive H π (buildPlanePrefix H π i).p0 = DecisiveEdge.edge e :=
    (decisive_eq_computeDecisive H π i).symm.trans hd
  simp only [computeDecisive] at hd'
  set P := rowInf H π ((buildPlanePrefix H π i).p0 ⟨i, Nat.lt_succ_self i⟩) with hP_def
  set L := leadingEdgesTable H π (buildPlanePrefix H π i).p0 P with hL_def
  split_ifs at hd' with h1 h2 h3
  injection hd' with heq
  subst heq
  have hmem : L.max' h3 ∈ L := Finset.max'_mem L h3
  have hnwr : ¬ IsWeaklyRedundant H π P (L.max' h3) := fun hwr => h2 ⟨L.max' h3, hmem, hwr⟩
  have hcross : Crosses P (H.verts (L.max' h3)) := by
    simp only [hL_def, leadingEdgesTable, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨γ, _, ⟨⟨⟨f, hfcross⟩, _⟩, rfl, _, _⟩⟩ := hmem
    exact hfcross
  change L.max' h3 ∈ L ∧ ¬ IsWeaklyRedundant H π P (L.max' h3) ∧
    (π.used (L.max' h3) → IsBridge H π P (L.max' h3)) ∧
    (¬ π.used (L.max' h3) → IsAntibridge H π P (L.max' h3))
  refine ⟨hmem, hnwr, ?_, ?_⟩
  · intro hused
    by_contra hnb
    exact hnwr (Or.inr ⟨hcross, hused, hnb⟩)
  · intro hunused
    by_contra hnab
    exact hnwr (Or.inl ⟨hcross, hunused, hnab⟩)

/-- Whenever `decisive H π i = .edge e`, the next row start `ptn H π (i+1) 0` strictly refines
`ptnInf H π i`. -/
theorem ptn_succ_zero_lt_of_decisive_edge (H : Hypergraph3 V E) (π : Quasigraph H) {i : ℕ} {e : E}
    (hd : decisive H π i = DecisiveEdge.edge e) :
    ptn H π (i + 1) 0 < ptnInf H π i := by
  refine lt_of_le_of_ne (ptn_succ_zero_le_ptnInf H π i) ?_
  intro heq
  rw [ptn_succ_zero, hd] at heq
  obtain ⟨_, _, hbr, habr⟩ := decisive_edge_spec H π hd
  by_cases hused : π.used e
  · obtain ⟨X, hX, hXbr⟩ := hbr hused
    simp only [nextRowStart, hused, ↓reduceIte] at heq
    have hX' : X ∈ ((ptnInf H π i).bind fun X _ => componentsOn (π.deleteEdge e) X).parts :=
      heq.symm ▸ hX
    rw [Finpartition.mem_bind] at hX'
    obtain ⟨Y, _, hXY⟩ := hX'
    exact hXbr.2.2.2 (connectedOn_of_mem_componentsOn (π.deleteEdge e) hXY)
  · obtain ⟨X, hX, hXabr⟩ := habr hused
    simp only [nextRowStart, hused, ↓reduceIte] at heq
    have hX' : X ∈ ((ptnInf H π i).bind fun X _ =>
        anticomponentsOn (H.deleteEdge e) (π.restrictDeleteEdge e) X).parts :=
      heq.symm ▸ hX
    rw [Finpartition.mem_bind] at hX'
    obtain ⟨Y, _, hXY⟩ := hX'
    exact hXabr.2.2 (anticonnectedOn_of_mem_anticomponentsOn (H.deleteEdge e)
      (π.restrictDeleteEdge e) hXY)

/-- If `decisive H π i` is `.term` or `.stop`, then all subsequent partitions and decisive edges
remain frozen at `(ptnInf H π i, decisive H π i)`. -/
theorem frozen_of_decisive_term_or_stop (H : Hypergraph3 V E) (π : Quasigraph H) {i : ℕ}
    (hf : decisive H π i = DecisiveEdge.term ∨ decisive H π i = DecisiveEdge.stop) :
    ptn H π (i + 1) 0 = ptnInf H π i ∧
    (∀ j, ptn H π (i + 1) j = ptnInf H π i) ∧
    ptnInf H π (i + 1) = ptnInf H π i ∧
    decisive H π (i + 1) = decisive H π i := by
  have hp0 : ptn H π (i + 1) 0 = ptnInf H π i := by
    rw [ptn_succ_zero]
    rcases hf with h | h <;> simp [h, nextRowStart]
  have hpj : ∀ j, ptn H π (i + 1) j = ptnInf H π i := by
    intro j
    rw [ptn_row_eq_rowStep, hp0]
    exact rowStep_eq_of_isSolid H π (ptnInf_isSolid H π i) j
  have hpinf : ptnInf H π (i + 1) = ptnInf H π i := hpj (rowWidth V)
  refine ⟨hp0, hpj, hpinf, ?_⟩
  -- For `decisive (i + 1) = decisive i`: the partition `P` is identical, and exposure codes
  -- on `Fin (i + 2)` equal those on `Fin (i + 1)` because row `i + 1` introduces no new separations.
  have hexp_eq : ∀ (A B : Finset V),
      exposureCodeTable H π (buildPlanePrefix H π (i + 1)).p0 A B =
      exposureCodeTable H π (buildPlanePrefix H π i).p0 A B := by
    intro A B
    unfold exposureCodeTable
    have hset_sub1 :
        {c : ℕ | ∃ (s : Fin (i + 1)) (j : ℕ), j ≤ rowWidth V ∧
          c = pairCode V s.1 j ∧ SeparatedAt (tablePtn H π (buildPlanePrefix H π i).p0 s j) A B} ⊆
        {c : ℕ | ∃ (s : Fin (i + 2)) (j : ℕ), j ≤ rowWidth V ∧
          c = pairCode V s.1 j ∧ SeparatedAt (tablePtn H π (buildPlanePrefix H π (i + 1)).p0 s j) A B} := by
      rintro c ⟨s, j, hj, rfl, hsep⟩
      refine ⟨⟨s.1, by omega⟩, j, hj, rfl, ?_⟩
      rw [tablePtn_eq_ptn] at hsep ⊢
      exact hsep
    by_cases hne : ({c : ℕ | ∃ (s : Fin (i + 1)) (j : ℕ), j ≤ rowWidth V ∧
        c = pairCode V s.1 j ∧ SeparatedAt (tablePtn H π (buildPlanePrefix H π i).p0 s j) A B}).Nonempty
    · apply le_antisymm
      · exact csInf_le_csInf (OrderBot.bddBelow _) hne hset_sub1
      · refine le_csInf (hne.mono hset_sub1) ?_
        rintro c ⟨s, j, hj, rfl, hsep⟩
        rw [tablePtn_eq_ptn] at hsep
        by_cases hsi : s.1 < i + 1
        · exact Nat.sInf_le ⟨⟨s.1, hsi⟩, j, hj, rfl, by rwa [tablePtn_eq_ptn]⟩
        · have hs_eq : s.1 = i + 1 := by omega
          rw [hs_eq, hpj j, ptnInf_eq_ptn] at hsep
          have hmem : pairCode V i (rowWidth V) ∈
              {c : ℕ | ∃ (s : Fin (i + 1)) (j : ℕ), j ≤ rowWidth V ∧
                c = pairCode V s.1 j ∧
                SeparatedAt (tablePtn H π (buildPlanePrefix H π i).p0 s j) A B} :=
            ⟨⟨i, Nat.lt_succ_self i⟩, rowWidth V, le_rfl, rfl, by rwa [tablePtn_eq_ptn]⟩
          have hlt : pairCode V i (rowWidth V) < pairCode V (i + 1) j :=
            (pairCode_lt_iff le_rfl hj).mpr (Or.inl (Nat.lt_succ_self i))
          exact (Nat.sInf_le hmem).trans (by rw [hs_eq]; exact hlt.le)
    · have hne2 : ¬ ({c : ℕ | ∃ (s : Fin (i + 2)) (j : ℕ), j ≤ rowWidth V ∧
          c = pairCode V s.1 j ∧
          SeparatedAt (tablePtn H π (buildPlanePrefix H π (i + 1)).p0 s j) A B}).Nonempty := by
        rintro ⟨c, s, j, hj, rfl, hsep⟩
        rw [tablePtn_eq_ptn] at hsep
        by_cases hsi : s.1 < i + 1
        · exact hne ⟨pairCode V s.1 j, ⟨s.1, hsi⟩, j, hj, rfl, by rwa [tablePtn_eq_ptn]⟩
        · have hs_eq : s.1 = i + 1 := by omega
          rw [hs_eq, hpj j, ptnInf_eq_ptn] at hsep
          exact hne ⟨pairCode V i (rowWidth V), ⟨i, Nat.lt_succ_self i⟩, rowWidth V, le_rfl, rfl,
            by rwa [tablePtn_eq_ptn]⟩
      rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hne2]
  have hL_eq : leadingEdgesTable H π (buildPlanePrefix H π (i + 1)).p0 (ptnInf H π i) =
      leadingEdgesTable H π (buildPlanePrefix H π i).p0 (ptnInf H π i) := by
    classical
    ext f
    simp [leadingEdgesTable, IsLeadingEdgeTable, cycleExposureCodeTable, edgeExposureCodeTable, hexp_eq]
  rw [decisive_eq_computeDecisive H π (i + 1), decisive_eq_computeDecisive H π i]
  classical
  unfold computeDecisive
  change (if (π.contract (ptnInf H π (i + 1))).complement.IsHyperAcyclic then DecisiveEdge.term
    else if ∃ f ∈ leadingEdgesTable H π (buildPlanePrefix H π (i + 1)).p0 (ptnInf H π (i + 1)),
        IsWeaklyRedundant H π (ptnInf H π (i + 1)) f then DecisiveEdge.stop
    else if hL : (leadingEdgesTable H π (buildPlanePrefix H π (i + 1)).p0 (ptnInf H π (i + 1))).Nonempty
      then DecisiveEdge.edge ((leadingEdgesTable H π (buildPlanePrefix H π (i + 1)).p0
        (ptnInf H π (i + 1))).max' hL)
    else DecisiveEdge.term) =
    (if (π.contract (ptnInf H π i)).complement.IsHyperAcyclic then DecisiveEdge.term
    else if ∃ f ∈ leadingEdgesTable H π (buildPlanePrefix H π i).p0 (ptnInf H π i),
        IsWeaklyRedundant H π (ptnInf H π i) f then DecisiveEdge.stop
    else if hL : (leadingEdgesTable H π (buildPlanePrefix H π i).p0 (ptnInf H π i)).Nonempty
      then DecisiveEdge.edge ((leadingEdgesTable H π (buildPlanePrefix H π i).p0
        (ptnInf H π i)).max' hL)
    else DecisiveEdge.term)
  have hAcyc : (π.contract (ptnInf H π (i + 1))).complement.IsHyperAcyclic ↔
      (π.contract (ptnInf H π i)).complement.IsHyperAcyclic := by rw [hpinf]
  simp only [hpinf, hL_eq]
  by_cases h1 : (π.contract (ptnInf H π i)).complement.IsHyperAcyclic
  · have h1' : (π.contract (ptnInf H π (i + 1))).complement.IsHyperAcyclic := hAcyc.mpr h1
    simp [h1, h1']
  · have h1' : ¬ (π.contract (ptnInf H π (i + 1))).complement.IsHyperAcyclic := fun h => h1 (hAcyc.mp h)
    simp [h1, h1']

/-- By row `|V|`, the decisive edge is guaranteed to be either `.term` or `.stop`. -/
theorem decisive_at_card_term_or_stop (H : Hypergraph3 V E) (π : Quasigraph H) :
    decisive H π (Fintype.card V) = DecisiveEdge.term ∨
    decisive H π (Fintype.card V) = DecisiveEdge.stop := by
  by_contra hnot
  have hedge : ∀ s ≤ Fintype.card V, ∃ e : E, decisive H π s = DecisiveEdge.edge e := by
    intro s hs
    cases hds : decisive H π s with
    | edge e => exact ⟨e, rfl⟩
    | term =>
      exfalso
      have hfr : ∀ k, decisive H π (s + k) = DecisiveEdge.term := by
        intro k
        induction k with
        | zero => simpa using hds
        | succ m ih => exact (frozen_of_decisive_term_or_stop H π (Or.inl ih)).2.2.2.trans ih
      have := hfr (Fintype.card V - s)
      rw [Nat.add_sub_of_le hs] at this
      exact hnot (Or.inl this)
    | stop =>
      exfalso
      have hfr : ∀ k, decisive H π (s + k) = DecisiveEdge.stop := by
        intro k
        induction k with
        | zero => simpa using hds
        | succ m ih => exact (frozen_of_decisive_term_or_stop H π (Or.inr ih)).2.2.2.trans ih
      have := hfr (Fintype.card V - s)
      rw [Nat.add_sub_of_le hs] at this
      exact hnot (Or.inr this)
  have hgrow : ∀ k ≤ Fintype.card V,
      (ptnInf H π 0).parts.card + k ≤ (ptnInf H π k).parts.card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨e, hde⟩ := hedge m (by omega)
      have hlt : ptnInf H π (m + 1) < ptnInf H π m :=
        lt_of_le_of_lt (rowStep_antitone H π _ (Nat.zero_le _))
          (ptn_succ_zero_lt_of_decisive_edge H π hde)
      have hcard : (ptnInf H π m).parts.card < (ptnInf H π (m + 1)).parts.card :=
        Finpartition.card_parts_lt_of_lt hlt
      have := ih (by omega)
      omega
  by_cases hV : Fintype.card V = 0
  · have hEmp : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    obtain ⟨e, hde⟩ := hedge 0 (Nat.zero_le _)
    obtain ⟨hmem, _, _, _⟩ := decisive_edge_spec H π hde
    simp only [leadingEdgesTable, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨_, _, ⟨⟨⟨_, hcross⟩, _⟩, _, _, _⟩⟩ := hmem
    obtain ⟨_, _, _, _, _, ⟨v, _⟩, _⟩ := hcross
    exact hEmp.elim v
  · have hP0pos : 1 ≤ (ptnInf H π 0).parts.card := by
      have hne : (Finset.univ : Finset V).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
      exact Finset.card_pos.mpr ((ptnInf H π 0).parts_nonempty hne.ne_empty)
    have hcard_le : (ptnInf H π (Fintype.card V)).parts.card ≤ Fintype.card V := by
      simpa using (ptnInf H π (Fintype.card V)).card_parts_le_card
    have := hgrow (Fintype.card V) le_rfl
    omega

/-- `ptnLim H π` is `π`-solid. -/
theorem ptnLim_isSolid (H : Hypergraph3 V E) (π : Quasigraph H) :
    IsSolid H π (ptnLim H π) :=
  ptnInf_isSolid H π (Fintype.card V)

omit [DecidableEq E] [LinearOrder E] in
/-- Every quasicycle `γ` in `overline(π / P)` uses at least one hyperedge, hence has a
leading hyperedge. -/
theorem exists_leadingEdgeTable_of_isQuasicycle {n : ℕ} (H : Hypergraph3 V E) (π : Quasigraph H)
    (p0 : Fin (n + 1) → VPart V) (P : VPart V)
    (γ : Quasigraph (π.contract P).complement) (hγ : γ.IsQuasicycle) :
    ∃ f : E, IsLeadingEdgeTable H π p0 P γ f := by
  classical
  have hne : (Finset.univ.filter fun e => γ.used e).Nonempty := by
    rcases hγ with ⟨e₁, _, _, he₁, _, _⟩ | ⟨_, v, p, hp, hedges⟩
    · exact ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩⟩
    · have hplen : 0 < p.edges.length := by
        rw [SimpleGraph.Walk.length_edges]; exact Nat.lt_of_lt_of_le (by omega) hp.three_le_length
      have hpne : p.edges ≠ [] := List.ne_nil_of_length_pos hplen
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil p.edges hpne
      obtain ⟨⟨e, he⟩, _⟩ := (hedges s).mp hs
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  let S := (Finset.univ.filter fun e => γ.used e).image (edgeExposureCodeTable H π p0 P γ)
  have hSne : S.Nonempty := hne.image _
  let m := S.min' hSne
  have hm_mem : m ∈ S := Finset.min'_mem S hSne
  obtain ⟨e, he_flt, he_eq⟩ := Finset.mem_image.mp hm_mem
  have he_used : γ.used e := (Finset.mem_filter.mp he_flt).2
  have hcyc_eq : cycleExposureCodeTable H π p0 P γ = m := by
    unfold cycleExposureCodeTable
    apply le_antisymm
    · exact Nat.sInf_le ⟨e, he_used, he_eq.symm⟩
    · refine le_csInf ⟨m, e, he_used, he_eq.symm⟩ ?_
      rintro c ⟨e', he', rfl⟩
      exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩, rfl⟩)
  exact ⟨e.1.1, e, rfl, he_used, he_eq.trans hcyc_eq.symm⟩

/-- If `ptnLim H π` is NOT `π`-skeletal, then `decisive H π (Fintype.card V) = .stop`, and
there is a least row `s₀ ≤ |V|` with `ptnInf H π s₀ = ptnLim H π` and `decisive H π s₀ = .stop`. -/
theorem exists_stop_of_not_isSkeletal (H : Hypergraph3 V E) (π : Quasigraph H)
    (hns : ¬ IsSkeletal H π (ptnLim H π)) :
    ∃ s₀ ≤ Fintype.card V,
      ptnInf H π s₀ = ptnLim H π ∧
      decisive H π s₀ = DecisiveEdge.stop ∧
      (∀ s < s₀, ∃ e : E, decisive H π s = DecisiveEdge.edge e) ∧
      ∃ (γ : Quasigraph (π.contract (ptnLim H π)).complement) (e : E),
        γ.IsQuasicycle ∧
        IsLeadingEdgeTable H π (buildPlanePrefix H π s₀).p0 (ptnLim H π) γ e ∧
        IsWeaklyRedundant H π (ptnLim H π) e := by
  have hnotAcyc : ¬ (π.contract (ptnLim H π)).complement.IsHyperAcyclic :=
    fun ha => hns ⟨ptnLim_isSolid H π, ha⟩
  have hnotTerm : ∀ s ≤ Fintype.card V, decisive H π s ≠ DecisiveEdge.term := by
    intro s hs ht
    have hfr : ∀ k, ptnInf H π (s + k) = ptnInf H π s ∧ decisive H π (s + k) = DecisiveEdge.term := by
      intro k
      induction k with
      | zero => exact ⟨rfl, ht⟩
      | succ m ih =>
        have hf := frozen_of_decisive_term_or_stop H π (Or.inl ih.2)
        exact ⟨hf.2.2.1.trans ih.1, hf.2.2.2.trans ih.2⟩
    have hlim := hfr (Fintype.card V - s)
    rw [Nat.add_sub_of_le hs] at hlim
    -- At row `s`, `decisive H π s = .term` implies either `IsHyperAcyclic` or `L = ∅` (impossible if not acyclic)
    have hd_s : computeDecisive H π (buildPlanePrefix H π s).p0 = DecisiveEdge.term :=
      (decisive_eq_computeDecisive H π s).symm.trans ht
    simp only [computeDecisive] at hd_s
    have hPs : rowInf H π ((buildPlanePrefix H π s).p0 ⟨s, Nat.lt_succ_self s⟩) = ptnLim H π :=
      hlim.1.symm
    rw [hPs] at hd_s
    by_cases h1 : (π.contract (ptnLim H π)).complement.IsHyperAcyclic
    · exact hnotAcyc h1
    · simp only [h1, ↓reduceIte] at hd_s
      by_cases h2 : ∃ f ∈ leadingEdgesTable H π (buildPlanePrefix H π s).p0 (ptnLim H π),
          IsWeaklyRedundant H π (ptnLim H π) f
      · simp only [h2, ↓reduceIte] at hd_s; cases hd_s
      · simp only [h2, ↓reduceIte] at hd_s
        simp only [Hypergraph3.IsHyperAcyclic, not_not] at hnotAcyc
        obtain ⟨γ, hγ⟩ := hnotAcyc
        obtain ⟨f, hf⟩ := exists_leadingEdgeTable_of_isQuasicycle H π (buildPlanePrefix H π s).p0
          (ptnLim H π) γ hγ
        have h3 : (leadingEdgesTable H π (buildPlanePrefix H π s).p0 (ptnLim H π)).Nonempty := by
          classical
          exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ, hγ, hf⟩⟩
        rw [dite_eq_left_of_eq_true (eq_true h3)] at hd_s
        cases hd_s
  have hstopCard : decisive H π (Fintype.card V) = DecisiveEdge.stop := by
    rcases decisive_at_card_term_or_stop H π with h | h
    · exact absurd h (hnotTerm _ le_rfl)
    · exact h
  -- Take the least `s₀` with `decisive H π s₀ = .stop`.
  have hex : ∃ s, decisive H π s = DecisiveEdge.stop := ⟨Fintype.card V, hstopCard⟩
  classical
  let s₀ := Nat.find hex
  have hs₀_stop : decisive H π s₀ = DecisiveEdge.stop := Nat.find_spec hex
  have hs₀_le : s₀ ≤ Fintype.card V := Nat.find_min' hex hstopCard
  have hs₀_prev : ∀ s < s₀, ∃ e : E, decisive H π s = DecisiveEdge.edge e := by
    intro s hs
    have hns' : decisive H π s ≠ DecisiveEdge.stop := Nat.find_min hex hs
    have hnt' : decisive H π s ≠ DecisiveEdge.term := hnotTerm s (by omega)
    cases hds : decisive H π s with
    | term => exact absurd hds hnt'
    | stop => exact absurd hds hns'
    | edge e => exact ⟨e, rfl⟩
  have hfr_lim : ptnInf H π s₀ = ptnLim H π := by
    have hfr : ∀ k, ptnInf H π (s₀ + k) = ptnInf H π s₀ ∧
        decisive H π (s₀ + k) = DecisiveEdge.stop := by
      intro k
      induction k with
      | zero => exact ⟨rfl, hs₀_stop⟩
      | succ m ih =>
        have hf := frozen_of_decisive_term_or_stop H π (Or.inr ih.2)
        exact ⟨hf.2.2.1.trans ih.1, hf.2.2.2.trans ih.2⟩
    have := (hfr (Fintype.card V - s₀)).1
    rw [Nat.add_sub_of_le hs₀_le] at this
    exact this.symm
  -- Extract `(γ, e)` from `computeDecisive = .stop` at row `s₀`.
  have hd_s₀ : computeDecisive H π (buildPlanePrefix H π s₀).p0 = DecisiveEdge.stop :=
    (decisive_eq_computeDecisive H π s₀).symm.trans hs₀_stop
  simp only [computeDecisive] at hd_s₀
  have hPs₀ : rowInf H π ((buildPlanePrefix H π s₀).p0 ⟨s₀, Nat.lt_succ_self s₀⟩) = ptnLim H π :=
    hfr_lim
  rw [hPs₀] at hd_s₀
  by_cases h1 : (π.contract (ptnLim H π)).complement.IsHyperAcyclic
  · exact absurd h1 hnotAcyc
  · simp only [h1, ↓reduceIte] at hd_s₀
    by_cases h2 : ∃ f ∈ leadingEdgesTable H π (buildPlanePrefix H π s₀).p0 (ptnLim H π),
        IsWeaklyRedundant H π (ptnLim H π) f
    · obtain ⟨e, heL, hwr⟩ := h2
      simp only [leadingEdgesTable, Finset.mem_filter, Finset.mem_univ, true_and] at heL
      obtain ⟨γ, hγ, hlead⟩ := heL
      exact ⟨s₀, hs₀_le, hfr_lim, hs₀_stop, hs₀_prev, γ, e, hγ, hlead, hwr⟩
    · simp only [h2, ↓reduceIte] at hd_s₀
      split_ifs at hd_s₀

/-! ### Lexicographic Signature Order (`SigLe`, `SigLt`, `SigEq`) -/

/-- Number of signature coordinates per row: `rowWidth V + 1` partitions `P_{i, 0..2|V|}` plus
`1` decisive edge `d_i`. -/
def rowStride (V : Type*) [Fintype V] : ℕ := rowWidth V + 2

/-- Total number of coordinates in the finite stabilized signature (rows `0..|V|`). -/
def sigLen (V : Type*) [Fintype V] : ℕ := (Fintype.card V + 1) * rowStride V

/-- Index of partition `(i, j)` (for `j ≤ rowWidth V`) in the linearized signature. -/
def ptnIdx (V : Type*) [Fintype V] (i j : ℕ) : ℕ := i * rowStride V + j

/-- Index of decisive edge `d_i` in the linearized signature. -/
def decIdx (V : Type*) [Fintype V] (i : ℕ) : ℕ := i * rowStride V + (rowWidth V + 1)

/-- Coordinate-wise equality at signature index `k`. -/
def EntryEq (H : Hypergraph3 V E) (π ρ : Quasigraph H) (k : ℕ) : Prop :=
  let i := k / rowStride V
  let r := k % rowStride V
  if r ≤ rowWidth V then ptn H π i r = ptn H ρ i r
  else decisive H π i = decisive H ρ i

/-- Coordinate-wise strict inequality at signature index `k`. -/
def EntryLt (H : Hypergraph3 V E) (π ρ : Quasigraph H) (k : ℕ) : Prop :=
  let i := k / rowStride V
  let r := k % rowStride V
  if r ≤ rowWidth V then ptn H π i r < ptn H ρ i r
  else decisive H π i < decisive H ρ i

/-- Coordinate-wise non-strict inequality at signature index `k`. -/
def EntryLe (H : Hypergraph3 V E) (π ρ : Quasigraph H) (k : ℕ) : Prop :=
  let i := k / rowStride V
  let r := k % rowStride V
  if r ≤ rowWidth V then ptn H π i r ≤ ptn H ρ i r
  else decisive H π i ≤ decisive H ρ i

theorem entryLt_iff (H : Hypergraph3 V E) (π ρ : Quasigraph H) (k : ℕ) :
    EntryLt H π ρ k ↔ EntryLe H π ρ k ∧ ¬ EntryEq H π ρ k := by
  simp only [EntryLt, EntryLe, EntryEq]
  split_ifs
  · exact lt_iff_le_and_ne
  · exact lt_iff_le_and_ne

theorem entryEq_symm {H : Hypergraph3 V E} {π ρ : Quasigraph H} {k : ℕ}
    (h : EntryEq H π ρ k) : EntryEq H ρ π k := by
  simp only [EntryEq] at h ⊢
  split_ifs at h ⊢ <;> exact h.symm

theorem entryEq_trans {H : Hypergraph3 V E} {π ρ σ : Quasigraph H} {k : ℕ}
    (h1 : EntryEq H π ρ k) (h2 : EntryEq H ρ σ k) : EntryEq H π σ k := by
  simp only [EntryEq] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> exact h1.trans h2

theorem entryLt_trans {H : Hypergraph3 V E} {π ρ σ : Quasigraph H} {k : ℕ}
    (h1 : EntryLt H π ρ k) (h2 : EntryLt H ρ σ k) : EntryLt H π σ k := by
  simp only [EntryLt] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> exact lt_trans h1 h2

theorem entryLt_of_eq_of_lt {H : Hypergraph3 V E} {π ρ σ : Quasigraph H} {k : ℕ}
    (h1 : EntryEq H π ρ k) (h2 : EntryLt H ρ σ k) : EntryLt H π σ k := by
  simp only [EntryEq, EntryLt] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> rwa [h1]

theorem entryLt_of_lt_of_eq {H : Hypergraph3 V E} {π ρ σ : Quasigraph H} {k : ℕ}
    (h1 : EntryLt H π ρ k) (h2 : EntryEq H ρ σ k) : EntryLt H π σ k := by
  simp only [EntryEq, EntryLt] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> rwa [← h2]

theorem entryLt_irrefl (H : Hypergraph3 V E) (π : Quasigraph H) (k : ℕ) :
    ¬ EntryLt H π π k := by
  simp only [EntryLt]
  split_ifs <;> exact lt_irrefl _

/-- Prefix equality up to (and including) coordinate `k`. -/
def PrefixEq (H : Hypergraph3 V E) (π ρ : Quasigraph H) (k : ℕ) : Prop :=
  ∀ m ≤ k, EntryEq H π ρ m

/-- Prefix strict inequality up to (and including) coordinate `k`. -/
def PrefixLt (H : Hypergraph3 V E) (π ρ : Quasigraph H) (k : ℕ) : Prop :=
  ∃ m ≤ k, (∀ m' < m, EntryEq H π ρ m') ∧ EntryLt H π ρ m

/-- Prefix non-strict inequality up to (and including) coordinate `k`. -/
def PrefixLe (H : Hypergraph3 V E) (π ρ : Quasigraph H) (k : ℕ) : Prop :=
  PrefixEq H π ρ k ∨ PrefixLt H π ρ k

/-- Full signature equality, strict order, and non-strict order. -/
def SigEq (H : Hypergraph3 V E) (π ρ : Quasigraph H) : Prop :=
  PrefixEq H π ρ (sigLen V)

def SigLt (H : Hypergraph3 V E) (π ρ : Quasigraph H) : Prop :=
  PrefixLt H π ρ (sigLen V)

def SigLe (H : Hypergraph3 V E) (π ρ : Quasigraph H) : Prop :=
  PrefixLe H π ρ (sigLen V)

theorem prefixLt_mono {H : Hypergraph3 V E} {π ρ : Quasigraph H} {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) (hlt : PrefixLt H π ρ k₁) : PrefixLt H π ρ k₂ := by
  obtain ⟨m, hm, heq, hltm⟩ := hlt
  exact ⟨m, hm.trans h, heq, hltm⟩

theorem sigLt_of_prefixLt {H : Hypergraph3 V E} {π ρ : Quasigraph H} {k : ℕ}
    (hk : k ≤ sigLen V) (hlt : PrefixLt H π ρ k) : SigLt H π ρ :=
  prefixLt_mono hk hlt

theorem prefixLe_succ_of_le {H : Hypergraph3 V E} {π ρ : Quasigraph H} {k : ℕ}
    (hprev : PrefixLe H π ρ k)
    (hstep : PrefixEq H π ρ k → EntryLe H π ρ (k + 1)) :
    PrefixLe H π ρ (k + 1) := by
  rcases hprev with heq | hlt
  · have hle := hstep heq
    by_cases heqk : EntryEq H π ρ (k + 1)
    · left
      intro m hm
      rcases lt_or_eq_of_le hm with hmlt | rfl
      · exact heq m (Nat.lt_succ_iff.mp hmlt)
      · exact heqk
    · right
      exact ⟨k + 1, le_rfl, fun m' hm' => heq m' (Nat.lt_succ_iff.mp hm'),
        (entryLt_iff H π ρ (k + 1)).mpr ⟨hle, heqk⟩⟩
  · exact Or.inr (prefixLt_mono (Nat.le_succ k) hlt)

theorem prefixLt_succ_of_lt {H : Hypergraph3 V E} {π ρ : Quasigraph H} {k : ℕ}
    (hprev : PrefixLe H π ρ k)
    (hstep : PrefixEq H π ρ k → EntryLt H π ρ (k + 1)) :
    PrefixLt H π ρ (k + 1) := by
  rcases hprev with heq | hlt
  · exact ⟨k + 1, le_rfl, fun m' hm' => heq m' (Nat.lt_succ_iff.mp hm'), hstep heq⟩
  · exact prefixLt_mono (Nat.le_succ k) hlt

theorem prefixLt_irrefl (H : Hypergraph3 V E) (π : Quasigraph H) (k : ℕ) :
    ¬ PrefixLt H π π k := by
  rintro ⟨m, _, _, hlt⟩
  exact entryLt_irrefl H π m hlt

theorem prefixLt_trans {H : Hypergraph3 V E} {π ρ σ : Quasigraph H} {k : ℕ}
    (h1 : PrefixLt H π ρ k) (h2 : PrefixLt H ρ σ k) : PrefixLt H π σ k := by
  obtain ⟨m₁, hm₁, heq₁, hlt₁⟩ := h1
  obtain ⟨m₂, hm₂, heq₂, hlt₂⟩ := h2
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact ⟨m₁, hm₁, fun m' hm' => entryEq_trans (heq₁ m' hm') (heq₂ m' (hm'.trans hlt)),
      entryLt_of_lt_of_eq hlt₁ (heq₂ m₁ hlt)⟩
  · exact ⟨m₁, hm₁, fun m' hm' => entryEq_trans (heq₁ m' hm') (heq₂ m' hm'),
      entryLt_trans hlt₁ hlt₂⟩
  · exact ⟨m₂, hm₂, fun m' hm' => entryEq_trans (heq₁ m' (hm'.trans hgt)) (heq₂ m' hm'),
      entryLt_of_eq_of_lt (heq₁ m₂ hgt) hlt₂⟩

theorem prefixEq_trans {H : Hypergraph3 V E} {π ρ σ : Quasigraph H} {k : ℕ}
    (h1 : PrefixEq H π ρ k) (h2 : PrefixEq H ρ σ k) : PrefixEq H π σ k :=
  fun m hm => entryEq_trans (h1 m hm) (h2 m hm)

theorem prefixLt_of_eq_of_lt {H : Hypergraph3 V E} {π ρ σ : Quasigraph H} {k : ℕ}
    (h1 : PrefixEq H π ρ k) (h2 : PrefixLt H ρ σ k) : PrefixLt H π σ k := by
  obtain ⟨m, hm, heq, hlt⟩ := h2
  exact ⟨m, hm, fun m' hm' => entryEq_trans (h1 m' (hm'.le.trans hm)) (heq m' hm'),
    entryLt_of_eq_of_lt (h1 m hm) hlt⟩

theorem prefixLt_of_lt_of_eq {H : Hypergraph3 V E} {π ρ σ : Quasigraph H} {k : ℕ}
    (h1 : PrefixLt H π ρ k) (h2 : PrefixEq H ρ σ k) : PrefixLt H π σ k := by
  obtain ⟨m, hm, heq, hlt⟩ := h1
  exact ⟨m, hm, fun m' hm' => entryEq_trans (heq m' hm') (h2 m' (hm'.le.trans hm)),
    entryLt_of_lt_of_eq hlt (h2 m hm)⟩

/-- Combined strict improvement relation from Theorem 7 (`t:enhancing`):
either `π ⊏ ρ`, or `π ≡ ρ` and `ρ.usedCount < π.usedCount`. -/
def Better (H : Hypergraph3 V E) (π ρ : Quasigraph H) : Prop :=
  SigLt H π ρ ∨ (SigEq H π ρ ∧ ρ.usedCount < π.usedCount)

theorem better_irrefl (H : Hypergraph3 V E) (π : Quasigraph H) : ¬ Better H π π := by
  rintro (hlt | ⟨_, hlt⟩)
  · exact prefixLt_irrefl H π (sigLen V) hlt
  · exact Nat.lt_irrefl _ hlt

theorem better_trans {H : Hypergraph3 V E} {π ρ σ : Quasigraph H}
    (h1 : Better H π ρ) (h2 : Better H ρ σ) : Better H π σ := by
  rcases h1 with h1lt | ⟨h1eq, h1c⟩ <;> rcases h2 with h2lt | ⟨h2eq, h2c⟩
  · exact Or.inl (prefixLt_trans h1lt h2lt)
  · exact Or.inl (prefixLt_of_lt_of_eq h1lt h2eq)
  · exact Or.inl (prefixLt_of_eq_of_lt h1eq h2lt)
  · exact Or.inr ⟨prefixEq_trans h1eq h2eq, h2c.trans h1c⟩

/-- Every finite `3`-hypergraph has a `Better`-maximal quasigraph `π`. -/
theorem exists_better_maximal (H : Hypergraph3 V E) :
    ∃ π : Quasigraph H, ¬ ∃ ρ : Quasigraph H, Better H π ρ := by
  classical
  have haux : ∀ (n : ℕ) (π : Quasigraph H),
      (Finset.univ.filter fun ρ : Quasigraph H => Better H π ρ).card ≤ n →
      ∃ π' : Quasigraph H, ¬ ∃ ρ : Quasigraph H, Better H π' ρ := by
    intro n
    induction n with
    | zero =>
      intro π h0
      refine ⟨π, ?_⟩
      rintro ⟨ρ, hρ⟩
      have hpos : 0 < (Finset.univ.filter fun σ : Quasigraph H => Better H π σ).card :=
        Finset.card_pos.mpr ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩⟩
      omega
    | succ k ih =>
      intro π hk
      by_cases hex : ∃ ρ : Quasigraph H, Better H π ρ
      · obtain ⟨ρ, hρ⟩ := hex
        have hssub : (Finset.univ.filter fun σ : Quasigraph H => Better H ρ σ) ⊂
            (Finset.univ.filter fun σ : Quasigraph H => Better H π σ) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun σ hσ => ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
            exact better_trans hρ hσ
          · intro heq
            have hmem : ρ ∈ Finset.univ.filter fun σ : Quasigraph H => Better H ρ σ := by
              rw [heq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact better_irrefl H ρ hmem
        have hlt := Finset.card_lt_card hssub
        exact ih ρ (by omega)
      · exact ⟨π, hex⟩
  exact haux (Fintype.card (Quasigraph H)) (Quasigraph.empty H)
    (Finset.card_le_univ _)

/-! ### Helper Lemmas Linking `ptnIdx` / `decIdx` and `PrefixEq` -/

omit [DecidableEq V] in
theorem ptnIdx_div_mod (i j : ℕ) (hj : j ≤ rowWidth V) :
    ptnIdx V i j / rowStride V = i ∧ ptnIdx V i j % rowStride V = j := by
  have hlt : j < rowStride V := by unfold rowStride; omega
  have hpos : 0 < rowStride V := by unfold rowStride; omega
  constructor
  · unfold ptnIdx
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  · unfold ptnIdx
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

omit [DecidableEq V] in
theorem decIdx_div_mod (i : ℕ) :
    decIdx V i / rowStride V = i ∧ decIdx V i % rowStride V = rowWidth V + 1 := by
  have hlt : rowWidth V + 1 < rowStride V := by unfold rowStride; omega
  have hpos : 0 < rowStride V := by unfold rowStride; omega
  constructor
  · unfold decIdx
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  · unfold decIdx
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem entryEq_ptnIdx (H : Hypergraph3 V E) (π ρ : Quasigraph H) (i j : ℕ)
    (hj : j ≤ rowWidth V) :
    EntryEq H π ρ (ptnIdx V i j) ↔ ptn H π i j = ptn H ρ i j := by
  obtain ⟨hd, hm⟩ := ptnIdx_div_mod (V := V) i j hj
  simp [EntryEq, hd, hm, hj]

theorem entryLe_ptnIdx (H : Hypergraph3 V E) (π ρ : Quasigraph H) (i j : ℕ)
    (hj : j ≤ rowWidth V) :
    EntryLe H π ρ (ptnIdx V i j) ↔ ptn H π i j ≤ ptn H ρ i j := by
  obtain ⟨hd, hm⟩ := ptnIdx_div_mod (V := V) i j hj
  simp [EntryLe, hd, hm, hj]

theorem entryLt_ptnIdx (H : Hypergraph3 V E) (π ρ : Quasigraph H) (i j : ℕ)
    (hj : j ≤ rowWidth V) :
    EntryLt H π ρ (ptnIdx V i j) ↔ ptn H π i j < ptn H ρ i j := by
  obtain ⟨hd, hm⟩ := ptnIdx_div_mod (V := V) i j hj
  simp [EntryLt, hd, hm, hj]

theorem entryEq_decIdx (H : Hypergraph3 V E) (π ρ : Quasigraph H) (i : ℕ) :
    EntryEq H π ρ (decIdx V i) ↔ decisive H π i = decisive H ρ i := by
  obtain ⟨hd, hm⟩ := decIdx_div_mod (V := V) i
  have hnot : ¬ rowWidth V + 1 ≤ rowWidth V := by omega
  simp [EntryEq, hd, hm, hnot]

theorem entryLe_decIdx (H : Hypergraph3 V E) (π ρ : Quasigraph H) (i : ℕ) :
    EntryLe H π ρ (decIdx V i) ↔ decisive H π i ≤ decisive H ρ i := by
  obtain ⟨hd, hm⟩ := decIdx_div_mod (V := V) i
  have hnot : ¬ rowWidth V + 1 ≤ rowWidth V := by omega
  simp [EntryLe, hd, hm, hnot]

theorem entryLt_decIdx (H : Hypergraph3 V E) (π ρ : Quasigraph H) (i : ℕ) :
    EntryLt H π ρ (decIdx V i) ↔ decisive H π i < decisive H ρ i := by
  obtain ⟨hd, hm⟩ := decIdx_div_mod (V := V) i
  have hnot : ¬ rowWidth V + 1 ≤ rowWidth V := by omega
  simp [EntryLt, hd, hm, hnot]

/-- If `PrefixEq H π ρ (ptnIdx V i (rowWidth V))`, then all partitions `ptn H π s j` and
`ptn H ρ s j` coincide for `s ≤ i` and `j ≤ rowWidth V`, so `exposureCodeTable` coincides! -/
theorem exposureCodeTable_eq_of_prefixEq {H : Hypergraph3 V E} {π ρ : Quasigraph H} {i : ℕ}
    (heq : PrefixEq H π ρ (ptnIdx V i (rowWidth V))) (A B : Finset V) :
    exposureCodeTable H π (buildPlanePrefix H π i).p0 A B =
    exposureCodeTable H ρ (buildPlanePrefix H ρ i).p0 A B := by
  have hptn_eq : ∀ (s : Fin (i + 1)) (j : ℕ), j ≤ rowWidth V →
      tablePtn H π (buildPlanePrefix H π i).p0 s j =
      tablePtn H ρ (buildPlanePrefix H ρ i).p0 s j := by
    intro s j hj
    rw [tablePtn_eq_ptn, tablePtn_eq_ptn]
    have hk : ptnIdx V s.1 j ≤ ptnIdx V i (rowWidth V) := by
      unfold ptnIdx
      have hs : s.1 ≤ i := Nat.lt_succ_iff.mp s.2
      have hmul : s.1 * rowStride V ≤ i * rowStride V := Nat.mul_le_mul_right _ hs
      omega
    exact (entryEq_ptnIdx H π ρ s.1 j hj).mp (heq (ptnIdx V s.1 j) hk)
  unfold exposureCodeTable
  congr 1
  ext c
  constructor <;> (rintro ⟨s, j, hj, rfl, hsep⟩; refine ⟨s, j, hj, rfl, ?_⟩)
  · rwa [← hptn_eq s j hj]
  · rwa [hptn_eq s j hj]

/-! ### Predecessor of a Partition Step and Observation 11 (`obs:exposed`) -/

/-- The predecessor partition of `ptn H π i j` (valid whenever `(i, j) ≠ (0, 0)`). -/
noncomputable def predPtn (H : Hypergraph3 V E) (π : Quasigraph H) (i j : ℕ) : VPart V :=
  if j = 0 then ptnInf H π (i - 1) else ptn H π i (j - 1)

theorem ptn_le_predPtn (H : Hypergraph3 V E) (π : Quasigraph H) {i j : ℕ}
    (h0 : i ≠ 0 ∨ j ≠ 0) : ptn H π i j ≤ predPtn H π i j := by
  unfold predPtn
  split_ifs with hj
  · subst hj
    have hi : 1 ≤ i := by rcases h0 with h | h; omega; exact absurd rfl h
    have heq : i = (i - 1) + 1 := by omega
    conv_lhs => rw [heq]
    exact ptn_succ_zero_le_ptnInf H π (i - 1)
  · exact ptn_antitone_j H π i (Nat.sub_le j 1)

/-- Observation 11 (`obs:exposed`): if `(i, j)` is the exposure step of two classes `A, B` of
`ptnInf H π n` (with `i ≤ n, j ≤ rowWidth V`), then:
1. `(i, j) ≠ (0, 0)` and `ptn H π i j < predPtn H π i j` (strictly finer than predecessor);
2. `A` and `B` are separated at `ptn H π i j`, and contained in the SAME class `X` of
   `predPtn H π i j`;
3. For all `s < i`, `decisive H π s` is an `.edge _` (neither `.term` nor `.stop`);
4. If `j = 1` and `i ≥ 1`, then `decisive H π (i - 1) = .edge f` for some UNUSED hyperedge `f`!
5. Whenever `j` is odd or `j = 0`, `π` is anticonnected on the predecessor class `X`! -/
theorem exposure_spec (H : Hypergraph3 V E) (π : Quasigraph H) {n : ℕ}
    {A B : Finset V} (hA : A ∈ (ptnInf H π n).parts) (hB : B ∈ (ptnInf H π n).parts) (hAB : A ≠ B) :
    ∃ (i j : ℕ), i ≤ n ∧ j ≤ rowWidth V ∧
      pairCode V i j = exposureCodeTable H π (buildPlanePrefix H π n).p0 A B ∧
      (i ≠ 0 ∨ j ≠ 0) ∧
      SeparatedAt (ptn H π i j) A B ∧
      (∃ X ∈ (predPtn H π i j).parts, A ⊆ X ∧ B ⊆ X) ∧
      (∀ s < i, ∃ f : E, decisive H π s = DecisiveEdge.edge f) ∧
      ((i ≠ 0 ∨ j ≠ 1) → (j = 0 ∨ Odd j) → ∀ X ∈ (predPtn H π i j).parts, AnticonnectedOn H π X) := by
  have hsep_n : SeparatedAt (ptnInf H π n) A B := by
    obtain ⟨a, ha⟩ := (ptnInf H π n).nonempty_of_mem_parts hA
    obtain ⟨b, hb⟩ := (ptnInf H π n).nonempty_of_mem_parts hB
    refine ⟨a, ha, b, hb, ?_⟩
    rw [(ptnInf H π n).part_eq_of_mem hA ha, (ptnInf H π n).part_eq_of_mem hB hb]
    exact hAB
  let S : Set ℕ := {c : ℕ | ∃ (s : Fin (n + 1)) (j : ℕ), j ≤ rowWidth V ∧
    c = pairCode V s.1 j ∧ SeparatedAt (tablePtn H π (buildPlanePrefix H π n).p0 s j) A B}
  have hSne : S.Nonempty := ⟨pairCode V n (rowWidth V), ⟨n, Nat.lt_succ_self n⟩, rowWidth V,
    le_rfl, rfl, by rwa [tablePtn_eq_ptn]⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hSne
  obtain ⟨s, j, hj, hcode, hsep⟩ := hmem
  rw [tablePtn_eq_ptn] at hsep
  have hmin : ∀ (s' : Fin (n + 1)) (j' : ℕ), j' ≤ rowWidth V →
      pairCode V s'.1 j' < pairCode V s.1 j → ¬ SeparatedAt (ptn H π s'.1 j') A B := by
    intro s' j' hj' hlt hsep'
    have hge : sInf S ≤ pairCode V s'.1 j' :=
      Nat.sInf_le ⟨s', j', hj', rfl, by rwa [tablePtn_eq_ptn]⟩
    omega
  have h0 : s.1 ≠ 0 ∨ j ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hs0, hj0⟩
    rw [hs0, hj0, ptn_zero_zero] at hsep
    obtain ⟨a, _, b, _, hne⟩ := hsep
    have hneV : (Finset.univ : Finset V).Nonempty := ⟨a, Finset.mem_univ a⟩
    have ha : (⊤ : VPart V).part a = Finset.univ :=
      (⊤ : VPart V).part_eq_of_mem (Finpartition.mem_parts_top.mpr ⟨rfl, hneV.ne_empty⟩)
        (Finset.mem_univ a)
    have hb : (⊤ : VPart V).part b = Finset.univ :=
      (⊤ : VPart V).part_eq_of_mem (Finpartition.mem_parts_top.mpr ⟨rfl, hneV.ne_empty⟩)
        (Finset.mem_univ b)
    exact hne (ha.trans hb.symm)
  -- Show `¬ SeparatedAt (predPtn H π s.1 j) A B`
  have hnotsep_pred : ¬ SeparatedAt (predPtn H π s.1 j) A B := by
    unfold predPtn
    split_ifs with hj0
    · subst hj0
      have hspos : 1 ≤ s.1 := by rcases h0 with h | h; omega; exact absurd rfl h
      have hltc : pairCode V (s.1 - 1) (rowWidth V) < pairCode V s.1 0 :=
        (pairCode_lt_iff le_rfl (Nat.zero_le _)).mpr (Or.inl (by omega))
      exact hmin ⟨s.1 - 1, by omega⟩ (rowWidth V) le_rfl hltc
    · exact hmin s (j - 1) (by omega)
        ((pairCode_lt_iff (by omega) hj).mpr (Or.inr ⟨rfl, by omega⟩))
  -- From `¬ SeparatedAt predPtn A B` and `ptnInf n ≤ predPtn`, both `A` and `B` lie in one class `X` of `predPtn`.
  have hsameX : ∃ X ∈ (predPtn H π s.1 j).parts, A ⊆ X ∧ B ⊆ X := by
    have hle : ptnInf H π n ≤ predPtn H π s.1 j := by
      unfold predPtn
      split_ifs with hj0
      · subst hj0
        have hspos : 1 ≤ s.1 := by rcases h0 with h | h; omega; exact absurd rfl h
        exact ptn_antitone H π (Or.inl (by omega))
      · by_cases hsn : s.1 < n
        · exact ptn_antitone H π (Or.inl hsn)
        · have hseq : s.1 = n := by omega
          rw [hseq]
          exact ptn_antitone_j H π n (by omega)
    obtain ⟨XA, hXA, hAXA⟩ := hle hA
    obtain ⟨XB, hXB, hBXB⟩ := hle hB
    obtain ⟨a, ha⟩ := (ptnInf H π n).nonempty_of_mem_parts hA
    obtain ⟨b, hb⟩ := (ptnInf H π n).nonempty_of_mem_parts hB
    have hEqX : XA = XB := by
      by_contra hneX
      apply hnotsep_pred
      refine ⟨a, ha, b, hb, ?_⟩
      rw [(predPtn H π s.1 j).part_eq_of_mem hXA (hAXA ha),
          (predPtn H π s.1 j).part_eq_of_mem hXB (hBXB hb)]
      exact hneX
    exact ⟨XA, hXA, hAXA, hEqX ▸ hBXB⟩
  -- For every `r < s.1`, `decisive H π r` cannot be `.term` or `.stop` (otherwise frozen so `ptn s.1 j = ptnInf r`).
  have hprev_edge : ∀ r < s.1, ∃ f : E, decisive H π r = DecisiveEdge.edge f := by
    intro r hr
    cases hdr : decisive H π r with
    | edge f => exact ⟨f, rfl⟩
    | term =>
      exfalso
      have hfr : ∀ k, (∀ j', ptn H π (r + k + 1) j' = ptnInf H π r) ∧
          decisive H π (r + k + 1) = DecisiveEdge.term := by
        intro k
        induction k with
        | zero =>
          have hf := frozen_of_decisive_term_or_stop H π (Or.inl hdr)
          exact ⟨hf.2.1, hf.2.2.2.trans hdr⟩
        | succ m ih =>
          have hf := frozen_of_decisive_term_or_stop H π (Or.inl ih.2)
          exact ⟨fun j' => (hf.2.1 j').trans (ih.1 (rowWidth V)), hf.2.2.2.trans ih.2⟩
      have hd : s.1 = r + (s.1 - r - 1) + 1 := by omega
      have hEq := (hfr (s.1 - r - 1)).1 j
      rw [← hd] at hEq
      rw [hEq] at hsep
      exact hmin ⟨r, by omega⟩ (rowWidth V) le_rfl
        ((pairCode_lt_iff le_rfl hj).mpr (Or.inl hr)) hsep
    | stop =>
      exfalso
      have hfr : ∀ k, (∀ j', ptn H π (r + k + 1) j' = ptnInf H π r) ∧
          decisive H π (r + k + 1) = DecisiveEdge.stop := by
        intro k
        induction k with
        | zero =>
          have hf := frozen_of_decisive_term_or_stop H π (Or.inr hdr)
          exact ⟨hf.2.1, hf.2.2.2.trans hdr⟩
        | succ m ih =>
          have hf := frozen_of_decisive_term_or_stop H π (Or.inr ih.2)
          exact ⟨fun j' => (hf.2.1 j').trans (ih.1 (rowWidth V)), hf.2.2.2.trans ih.2⟩
      have hd : s.1 = r + (s.1 - r - 1) + 1 := by omega
      have hEq := (hfr (s.1 - r - 1)).1 j
      rw [← hd] at hEq
      rw [hEq] at hsep
      exact hmin ⟨r, by omega⟩ (rowWidth V) le_rfl
        ((pairCode_lt_iff le_rfl hj).mpr (Or.inl hr)) hsep
  -- Finally, if `(s, j) ≠ (0, 1)` and (`j = 0` or `Odd j`), every class `X` of `predPtn H π s.1 j` is anticonnected!
  have hanti_pred : (s.1 ≠ 0 ∨ j ≠ 1) → (j = 0 ∨ Odd j) →
      ∀ X ∈ (predPtn H π s.1 j).parts, AnticonnectedOn H π X := by
    intro hne01 hj_par X hX
    rcases hj_par with hj0 | hodd
    · simp only [predPtn, hj0, ↓reduceIte] at hX
      exact (ptnInf_isSolid H π (s.1 - 1) X hX).2
    · have hjpos : j ≠ 0 := by rcases hodd with ⟨m, hm⟩; omega
      simp only [predPtn, hjpos, ↓reduceIte] at hX
      by_cases hj1 : j = 1
      · subst hj1
        have hs_ne0 : s.1 ≠ 0 := by
          rcases hne01 with h | h
          · exact h
          · exact absurd rfl h
        -- `s.1 ≥ 1, j = 1`: `ptn s 0` came from `decisive (s - 1) = .edge f`.
        -- If `f` were used, `ptn s 1 = ptn s 0`, contradicting minimality of `(s, 1)`!
        obtain ⟨f, hdf⟩ := hprev_edge (s.1 - 1) (by omega)
        have hseq : s.1 = (s.1 - 1) + 1 := by omega
        by_cases hused : π.used f
        · exfalso
          have hEq10 : ptn H π s.1 1 = ptn H π s.1 0 := by
            rw [ptn_row_eq_rowStep]
            refine (rowStep_succ_eq_iff_odd H π (ptn H π s.1 0) (by decide)).mpr ?_
            intro Y hY
            simp only [rowStep] at hY
            rw [hseq, ptn_succ_zero, hdf] at hY
            simp only [nextRowStart, hused, ↓reduceIte] at hY
            rw [Finpartition.mem_bind] at hY
            obtain ⟨Z, _, hYZ⟩ := hY
            have hc := connectedOn_of_mem_componentsOn (π.deleteEdge f) hYZ
            refine ⟨hc.1, fun a ha b hb => ?_⟩
            have hp := hc.2 a ha b hb
            clear hb
            induction hp with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hstep ih =>
              refine ih.tail ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_⟩
              obtain ⟨g, hgx, hgy⟩ := hstep.2.2.2
              by_cases hgf : g = f
              · subst hgf; simp at hgx
              · exact ⟨g, by simpa [hgf] using hgx, by simpa [hgf] using hgy⟩
          rw [hEq10] at hsep
          exact hnotsep_pred (by simpa [predPtn] using hsep)
        · -- `f` is unused: `ptn s 0` consists of anticomponents in `H - f`, which are anticonnected in `H`!
          rw [hseq, ptn_succ_zero, hdf] at hX
          simp only [nextRowStart, hused, ↓reduceIte] at hX
          rw [Finpartition.mem_bind] at hX
          obtain ⟨Z, _, hXZ⟩ := hX
          exact anticonnectedOn_of_deleteEdge
            (anticonnectedOn_of_mem_anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) hXZ)
      · -- `j ≥ 3` odd: `j - 1 ≥ 2` is even, so `ptn s (j - 1)` consists of anticomponents!
        have heven : ¬ Odd (j - 1) := by
          rcases hodd with ⟨m, hm⟩; intro ⟨k, hk⟩; omega
        have hj2 : j - 1 = (j - 2) + 1 := by omega
        rw [ptn_row_eq_rowStep, hj2] at hX
        simp only [rowStep, hj2 ▸ heven, ↓reduceIte] at hX
        rw [Finpartition.mem_bind] at hX
        obtain ⟨Z, _, hXZ⟩ := hX
        exact anticonnectedOn_of_mem_anticomponentsOn H π hXZ
  exact ⟨s.1, j, Nat.lt_succ_iff.mp s.2, hj, hcode.symm, h0, hsep, hsameX, hprev_edge, hanti_pred⟩

end PlaneSequence

end KaiserVrana
