module

public import KaiserVrana.Defs

/-!
# Connectivity, Anticonnectivity, Bridges, and Antibridges

Implements Section 3 of Kaiser–Vrána (2020), *Quasigraphs and skeletal partitions*
(`arXiv:2001.00037`):
- `ConnectedOn` and `componentsOn` (connected components of `π*` on a vertex subset `X`).
- `AnticonnectedOn` and `anticomponentsOn` (anticomponents of `π` on `X`, proved to partition
  `X` via `anticonnectedOn_union`).
- Core stability lemmas: `anticonnectedOn_of_eq_on_pairs` (Lemma 3), `anticonnectedOn_deleteEdge`
  (Lemma 4), `anticonnectedOn_addEdge` / `connectedOn_addEdge` (Lemma 5),
  `anticonnectedOn_deleteEdge_rep` / `connectedOn_deleteEdge_rep` (Lemma 6).
- `IsSolid`, `IsBridgeOn`, `IsAntibridgeOn`, `IsRedundant`, `IsWeaklyRedundant`, and
  `not_isAntibridgeOn_of_addEdge` (Observation 12).
-/

@[expose] public section

namespace KaiserVrana

variable {V E : Type*}

/-! ### Partition helper lemmas -/

section PartitionHelpers

theorem Finpartition.card_parts_lt_of_lt [DecidableEq V] {X : Finset V}
    {P Q : Finpartition X} (hPQ : P < Q) : Q.parts.card < P.parts.card := by
  classical
  have hle : P ≤ Q := hPQ.le
  have hchoose : ∀ A : Finset V, A ∈ P.parts → ∃ B ∈ Q.parts, A ⊆ B := fun A hA => hle hA
  let f : Finset V → Finset V := fun A => if h : A ∈ P.parts then (hchoose A h).choose else ∅
  have hf_mem : ∀ A ∈ P.parts, f A ∈ Q.parts := by
    intro A hA
    simp only [f, dite_eq_left_of_eq_true (eq_true hA)]
    exact (hchoose A hA).choose_spec.1
  have hf_sub : ∀ A ∈ P.parts, A ⊆ f A := by
    intro A hA
    simp only [f, dite_eq_left_of_eq_true (eq_true hA)]
    exact (hchoose A hA).choose_spec.2
  have hsurj : Q.parts ⊆ P.parts.image f := by
    intro B hB
    obtain ⟨v, hvB⟩ := Q.nonempty_of_mem_parts hB
    have hvX : v ∈ X := Q.le hB hvB
    obtain ⟨A, hA, hvA⟩ := P.exists_mem hvX
    refine Finset.mem_image.mpr ⟨A, hA, ?_⟩
    exact Q.eq_of_mem_parts (hf_mem A hA) hB (hf_sub A hA hvA) hvB
  have hcard_le : Q.parts.card ≤ P.parts.card :=
    (Finset.card_le_card hsurj).trans Finset.card_image_le
  rcases hcard_le.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hEqImg : Q.parts = P.parts.image f := Finset.eq_of_subset_of_card_le hsurj (by
      calc (P.parts.image f).card ≤ P.parts.card := Finset.card_image_le
        _ = Q.parts.card := heq.symm)
    have hInj : Set.InjOn f (P.parts : Set (Finset V)) := by
      apply Finset.injOn_of_card_image_eq
      rw [← hEqImg, heq]
    have hQleP : Q ≤ P := by
      intro B hB
      have hB' : B ∈ P.parts.image f := hEqImg ▸ hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB'
      refine ⟨A, hA, ?_⟩
      intro v hvB
      have hvX : v ∈ X := Q.le hB hvB
      obtain ⟨A', hA', hvA'⟩ := P.exists_mem hvX
      have hEqf : f A' = f A := Q.eq_of_mem_parts (hf_mem A' hA') hB (hf_sub A' hA' hvA') hvB
      have hAA' : A' = A := hInj hA' hA hEqf
      exact hAA' ▸ hvA'
    exact hPQ.ne (le_antisymm hle hQleP)

/-- Build a `Finpartition X` from a `Setoid` on `{v // v ∈ X}`. -/
noncomputable def finpartitionOfEquivOn [DecidableEq V] (X : Finset V)
    (r : V → V → Prop) (hrefl : ∀ x ∈ X, r x x)
    (hsym : ∀ x ∈ X, ∀ y ∈ X, r x y → r y x)
    (htrans : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r x y → r y z → r x z) : Finpartition X := by
  classical
  let cls : V → Finset V := fun x => X.filter fun y => r x y
  let parts : Finset (Finset V) := X.image cls
  have hcls_mem : ∀ x ∈ X, x ∈ cls x := fun x hx => Finset.mem_filter.mpr ⟨hx, hrefl x hx⟩
  have hcls_sub : ∀ x, cls x ⊆ X := fun x => Finset.filter_subset _ _
  have hcls_eq : ∀ x ∈ X, ∀ y ∈ X, r x y → cls x = cls y := by
    intro x hx y hy hxy
    ext z
    simp only [cls, Finset.mem_filter]
    exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, htrans y hy x hx z hz (hsym x hx y hy hxy) hxz⟩,
      fun ⟨hz, hyz⟩ => ⟨hz, htrans x hx y hy z hz hxy hyz⟩⟩
  refine
    { parts := parts
      supIndep := ?_
      sup_parts := ?_
      bot_notMem := ?_ }
  · rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
    dsimp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro z hzx hzy
    simp only [cls, Finset.mem_filter] at hzx hzy
    exact hAB (hcls_eq x hx y hy (htrans x hx z hzx.1 y hy hzx.2 (hsym y hy z hzy.1 hzy.2)))
  · apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro A hA
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
      exact hcls_sub x
    · intro x hx
      rw [Finset.mem_sup]
      exact ⟨cls x, Finset.mem_image_of_mem cls hx, hcls_mem x hx⟩
  · intro hbot
    obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp hbot
    have : x ∈ (⊥ : Finset V) := hEq ▸ hcls_mem x hx
    exact Finset.notMem_empty x this

theorem mem_finpartitionOfEquivOn [DecidableEq V] (X : Finset V)
    (r : V → V → Prop) (hrefl : ∀ x ∈ X, r x x)
    (hsym : ∀ x ∈ X, ∀ y ∈ X, r x y → r y x)
    (htrans : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r x y → r y z → r x z)
    {A : Finset V} :
    A ∈ (finpartitionOfEquivOn X r hrefl hsym htrans).parts ↔
      ∃ x ∈ X, A = by classical exact X.filter fun y => r x y := by
  classical
  simp only [finpartitionOfEquivOn, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    ext y; simp
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    ext y; simp

theorem finpartition_eq_top_iff [DecidableEq V] {X : Finset V} (hX : X.Nonempty)
    (P : Finpartition X) : P = ⊤ ↔ X ∈ P.parts := by
  constructor
  · rintro rfl
    exact Finpartition.mem_parts_top.mpr ⟨rfl, hX.ne_empty⟩
  · intro hXmem
    apply le_antisymm le_top
    intro A hA
    rw [Finpartition.mem_parts_top] at hA
    exact ⟨X, hXmem, hA.1 ▸ le_rfl⟩

theorem finpartition_restrict_crosses [DecidableEq V] {X Y : Finset V} (hYX : Y ⊆ X)
    (R : Finpartition X) {S : Finset V} (h : Crosses (R.restrict hYX) S) : Crosses R S := by
  classical
  obtain ⟨A, hA, B, hB, hAB, ⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hA hB
  obtain ⟨_, ⟨RA, hRA, rfl⟩⟩ := hA
  obtain ⟨_, ⟨RB, hRB, rfl⟩⟩ := hB
  simp only [Finset.mem_inter] at hu hv
  refine ⟨RA, hRA, RB, hRB, ?_,
    ⟨u, Finset.mem_inter.mpr ⟨hu.1, hu.2.1⟩⟩,
    ⟨v, Finset.mem_inter.mpr ⟨hv.1, hv.2.1⟩⟩⟩
  intro hEq
  subst hEq
  exact hAB rfl

end PartitionHelpers

/-! ### Connectivity on a vertex subset -/

section ConnectedOn

variable {H : Hypergraph3 V E}

/-- Step relation of `π*` restricted to `X`. -/
def StepOn (π : Quasigraph H) (X : Finset V) (a b : V) : Prop :=
  a ∈ X ∧ b ∈ X ∧ π.simpleGraph.Adj a b

/-- `π` is **connected on `X`** if `X` is nonempty and every two vertices of `X` are joined by
a walk in `π*` staying inside `X`. -/
def ConnectedOn (π : Quasigraph H) (X : Finset V) : Prop :=
  X.Nonempty ∧ ∀ u ∈ X, ∀ v ∈ X, Relation.ReflTransGen (StepOn π X) u v

theorem connectedOn_singleton (π : Quasigraph H) (v : V) : ConnectedOn π {v} := by
  refine ⟨Finset.singleton_nonempty v, fun u hu w hw => ?_⟩
  rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]

theorem connectedOn_iff_induce_connected (π : Quasigraph H) (X : Finset V) :
    ConnectedOn π X ↔ (π.simpleGraph.induce (X : Set V)).Connected := by
  constructor
  · rintro ⟨⟨x₀, hx₀⟩, hreach⟩
    have : Nonempty (X : Set V) := ⟨⟨x₀, hx₀⟩⟩
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have hrt := hreach u hu v hv
    revert hv
    induction hrt with
    | refl => intro _; exact SimpleGraph.Reachable.refl _
    | @tail b c _ hstep ih =>
      intro hc
      exact (ih hstep.1).trans (SimpleGraph.Adj.reachable hstep.2.2)
  · intro hconn
    obtain ⟨⟨x₀, hx₀⟩⟩ := hconn.nonempty
    refine ⟨⟨x₀, hx₀⟩, fun u hu v hv => ?_⟩
    obtain ⟨w⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
    have hwalk : ∀ {a b : (X : Set V)}, (π.simpleGraph.induce (X : Set V)).Walk a b →
        Relation.ReflTransGen (StepOn π X) a.1 b.1 := by
      intro a b p
      induction p with
      | nil => exact Relation.ReflTransGen.refl
      | @cons a b c hadj _ ih =>
        exact Relation.ReflTransGen.head ⟨a.2, b.2, hadj⟩ ih
    exact hwalk w

theorem stepOn_symm (π : Quasigraph H) (X : Finset V) {a b : V}
    (h : StepOn π X a b) : StepOn π X b a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem reflTransGen_stepOn_symm (π : Quasigraph H) (X : Finset V) {a b : V}
    (h : Relation.ReflTransGen (StepOn π X) a b) :
    Relation.ReflTransGen (StepOn π X) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (stepOn_symm π X hstep) ih

theorem stepOn_mono (π : Quasigraph H) {Y X : Finset V} (hYX : Y ⊆ X) {a b : V}
    (h : StepOn π Y a b) : StepOn π X a b :=
  ⟨hYX h.1, hYX h.2.1, h.2.2⟩

theorem reflTransGen_stepOn_mono (π : Quasigraph H) {Y X : Finset V} (hYX : Y ⊆ X) {a b : V}
    (h : Relation.ReflTransGen (StepOn π Y) a b) :
    Relation.ReflTransGen (StepOn π X) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (stepOn_mono π hYX hstep)

/-- Partition of `X` into the connected components of `π` on `X`. -/
noncomputable def componentsOn [DecidableEq V] (π : Quasigraph H) (X : Finset V) :
    Finpartition X :=
  finpartitionOfEquivOn X (Relation.ReflTransGen (StepOn π X))
    (fun _ _ => Relation.ReflTransGen.refl)
    (fun _ _ _ _ h => reflTransGen_stepOn_symm π X h)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2)

theorem connectedOn_of_mem_componentsOn [DecidableEq V] (π : Quasigraph H) {X A : Finset V}
    (hA : A ∈ (componentsOn π X).parts) : ConnectedOn π A := by
  classical
  rw [componentsOn, mem_finpartitionOfEquivOn] at hA
  obtain ⟨x, hx, rfl⟩ := hA
  refine ⟨⟨x, Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩⟩, fun u hu v hv => ?_⟩
  simp only [Finset.mem_filter] at hu hv
  have hpath : Relation.ReflTransGen (StepOn π X) u v :=
    (reflTransGen_stepOn_symm π X hu.2).trans hv.2
  have hlift : ∀ {a b : V},
      Relation.ReflTransGen (StepOn π X) x a →
      Relation.ReflTransGen (StepOn π X) a b →
      Relation.ReflTransGen (StepOn π (X.filter fun y => Relation.ReflTransGen (StepOn π X) x y))
        a b := by
    intro a b hxa hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab' hstep ih =>
      rename_i y z
      have hxy : Relation.ReflTransGen (StepOn π X) x y := hxa.trans hab'
      have hxz : Relation.ReflTransGen (StepOn π X) x z := hxy.tail hstep
      exact ih.tail ⟨Finset.mem_filter.mpr ⟨hstep.1, hxy⟩,
        Finset.mem_filter.mpr ⟨hstep.2.1, hxz⟩, hstep.2.2⟩
  exact hlift hu.2 hpath

theorem subset_part_componentsOn_of_connectedOn [DecidableEq V] (π : Quasigraph H)
    {X Y : Finset V} (hYX : Y ⊆ X) (hconn : ConnectedOn π Y) :
    ∃ A ∈ (componentsOn π X).parts, Y ⊆ A := by
  classical
  obtain ⟨x, hxY⟩ := hconn.1
  have hxX : x ∈ X := hYX hxY
  refine ⟨X.filter fun y => Relation.ReflTransGen (StepOn π X) x y, ?_, ?_⟩
  · rw [componentsOn, mem_finpartitionOfEquivOn]
    exact ⟨x, hxX, rfl⟩
  · intro y hyY
    exact Finset.mem_filter.mpr ⟨hYX hyY, reflTransGen_stepOn_mono π hYX (hconn.2 x hxY y hyY)⟩

theorem not_adj_of_ne_componentsOn [DecidableEq V] (π : Quasigraph H) {X A B : Finset V}
    (hA : A ∈ (componentsOn π X).parts) (hB : B ∈ (componentsOn π X).parts) (hAB : A ≠ B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) : ¬ π.simpleGraph.Adj u v := by
  classical
  intro hadj
  rw [componentsOn, mem_finpartitionOfEquivOn] at hA hB
  obtain ⟨x, hx, rfl⟩ := hA
  obtain ⟨y, hy, rfl⟩ := hB
  simp only [Finset.mem_filter] at hu hv
  apply hAB
  ext z
  simp only [Finset.mem_filter]
  have hxy : Relation.ReflTransGen (StepOn π X) x y :=
    (hu.2.tail ⟨hu.1, hv.1, hadj⟩).trans (reflTransGen_stepOn_symm π X hv.2)
  exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, (reflTransGen_stepOn_symm π X hxy).trans hxz⟩,
    fun ⟨hz, hyz⟩ => ⟨hz, hxy.trans hyz⟩⟩

theorem componentsOn_eq_top_iff [DecidableEq V] (π : Quasigraph H) {X : Finset V}
    (hX : X.Nonempty) : componentsOn π X = ⊤ ↔ ConnectedOn π X := by
  rw [finpartition_eq_top_iff hX]
  constructor
  · exact connectedOn_of_mem_componentsOn π
  · intro hconn
    obtain ⟨A, hA, hXA⟩ := subset_part_componentsOn_of_connectedOn π (Finset.Subset.refl X) hconn
    have hEq : A = X := Finset.Subset.antisymm ((componentsOn π X).le hA) hXA
    exact hEq ▸ hA

/-- Lemma 5(ii) (`l:sub-add`): adding an edge preserves connectivity on any `X`. -/
theorem connectedOn_addEdge [DecidableEq V] [DecidableEq E] (π : Quasigraph H) (e : E)
    (u v : V) (hu : u ∈ H.verts e) (hv : v ∈ H.verts e) (huv : u ≠ v)
    (he : ¬ π.used e) {X : Finset V} (hconn : ConnectedOn π X) :
    ConnectedOn (π.addEdge e u v hu hv huv) X := by
  refine ⟨hconn.1, fun a ha b hb => ?_⟩
  have hpath := hconn.2 a ha b hb
  clear hb
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine ih.tail ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_⟩
    obtain ⟨f, hfx, hfy⟩ := hstep.2.2.2
    have hfe : f ≠ e := by
      intro h; subst h; exact he ⟨_, hfx⟩
    exact ⟨f, by simp [hfe, hfx], by simp [hfe, hfy]⟩

/-- Lemma 6(ii) (`l:sub-remove`): if `π` is connected on `X`, `π(e) ⊆ Y ⊆ X`, and `π - e` is
connected on `Y`, then `π - e` is connected on `X`. -/
theorem connectedOn_deleteEdge_rep [DecidableEq E] (π : Quasigraph H) (e : E)
    {Y X : Finset V} (hYX : Y ⊆ X) (heY : π.rep e ⊆ Y)
    (hconnX : ConnectedOn π X) (hconnY : ConnectedOn (π.deleteEdge e) Y) :
    ConnectedOn (π.deleteEdge e) X := by
  refine ⟨hconnX.1, fun a ha b hb => ?_⟩
  have hpath := hconnX.2 a ha b hb
  clear hb
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hstep ih =>
    refine ih.trans ?_
    obtain ⟨hxX, hyX, hxy, f, hfx, hfy⟩ := hstep
    by_cases hfe : f = e
    · subst hfe
      exact reflTransGen_stepOn_mono (π.deleteEdge f) hYX
        (hconnY.2 x (heY hfx) y (heY hfy))
    · exact Relation.ReflTransGen.single ⟨hxX, hyX, hxy, f, by simp [hfe, hfx], by simp [hfe, hfy]⟩

end ConnectedOn

/-! ### Anticonnectivity on a vertex subset -/

section AnticonnectedOn

variable {H : Hypergraph3 V E}

/-- `π` is **anticonnected on `X` in `H`** if for every nontrivial partition `R` of `X`,
there is an `R`-crossing hyperedge `e` of `H` whose representation `π.rep e` is contained
in one of the classes of `R` (this automatically includes `π.rep e = ∅`). -/
def AnticonnectedOn [DecidableEq V] (H : Hypergraph3 V E) (π : Quasigraph H) (X : Finset V) : Prop :=
  ∀ R : Finpartition X, R ≠ ⊤ →
    ∃ e : E, Crosses R (H.verts e) ∧ ∃ A ∈ R.parts, π.rep e ⊆ A

theorem anticonnectedOn_singleton [DecidableEq V] (H : Hypergraph3 V E) (π : Quasigraph H)
    (v : V) : AnticonnectedOn H π {v} := by
  intro R hR
  exfalso
  apply hR
  rw [finpartition_eq_top_iff (Finset.singleton_nonempty v)]
  obtain ⟨A, hA, hvA⟩ := R.exists_mem (Finset.mem_singleton_self v)
  have hsub : A ⊆ {v} := R.le hA
  have hEq : A = {v} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hvA)
  exact hEq ▸ hA

/-- Lemma 2 (`l:union`): if `π` is anticonnected on `X` and on `Y`, and either `X ∩ Y` is
nonempty or some hyperedge `h` intersects both `X` and `Y` with `π(h) ⊆ X ∨ π(h) ⊆ Y`,
then `π` is anticonnected on `X ∪ Y`. -/
theorem anticonnectedOn_union [DecidableEq V] {H : Hypergraph3 V E} {π : Quasigraph H}
    {X Y : Finset V} (hX : AnticonnectedOn H π X) (hY : AnticonnectedOn H π Y)
    (hlink : (X ∩ Y).Nonempty ∨
      ∃ e : E, (H.verts e ∩ X).Nonempty ∧ (H.verts e ∩ Y).Nonempty ∧
        (π.rep e ⊆ X ∨ π.rep e ⊆ Y)) :
    AnticonnectedOn H π (X ∪ Y) := by
  classical
  intro R hR
  have hXsub : X ⊆ X ∪ Y := Finset.subset_union_left
  have hYsub : Y ⊆ X ∪ Y := Finset.subset_union_right
  by_cases hRX : R.restrict hXsub ≠ ⊤
  · obtain ⟨e, hcross, A, hA, hrepA⟩ := hX (R.restrict hXsub) hRX
    have hcross' : Crosses R (H.verts e) := finpartition_restrict_crosses hXsub R hcross
    simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hA
    obtain ⟨_, ⟨RA, hRA, rfl⟩⟩ := hA
    exact ⟨e, hcross', RA, hRA, hrepA.trans Finset.inter_subset_left⟩
  · push Not at hRX
    by_cases hRY : R.restrict hYsub ≠ ⊤
    · obtain ⟨e, hcross, A, hA, hrepA⟩ := hY (R.restrict hYsub) hRY
      have hcross' : Crosses R (H.verts e) := finpartition_restrict_crosses hYsub R hcross
      simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hA
      obtain ⟨_, ⟨RA, hRA, rfl⟩⟩ := hA
      exact ⟨e, hcross', RA, hRA, hrepA.trans Finset.inter_subset_left⟩
    · push Not at hRY
      -- Both R[X] and R[Y] are trivial. If X or Y is empty then R = ⊤.
      by_cases hXne : X.Nonempty
      · by_cases hYne : Y.Nonempty
        · have hXpart : X ∈ (R.restrict hXsub).parts := (finpartition_eq_top_iff hXne _).mp hRX
          have hYpart : Y ∈ (R.restrict hYsub).parts := (finpartition_eq_top_iff hYne _).mp hRY
          simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hXpart hYpart
          obtain ⟨_, ⟨RX, hRXmem, hRXeq⟩⟩ := hXpart
          obtain ⟨_, ⟨RY, hRYmem, hRYeq⟩⟩ := hYpart
          have hXsubRX : X ⊆ RX := by
            intro x hx
            have : x ∈ RX ∩ X := hRXeq.symm ▸ hx
            exact (Finset.mem_inter.mp this).1
          have hYsubRY : Y ⊆ RY := by
            intro y hy
            have : y ∈ RY ∩ Y := hRYeq.symm ▸ hy
            exact (Finset.mem_inter.mp this).1
          by_cases hEq : RX = RY
          · exfalso
            apply hR
            rw [finpartition_eq_top_iff (hXne.mono hXsub)]
            have hsub : X ∪ Y ⊆ RX := Finset.union_subset hXsubRX (hEq ▸ hYsubRY)
            have hRXeq' : RX = X ∪ Y := Finset.Subset.antisymm (R.le hRXmem) hsub
            exact hRXeq' ▸ hRXmem
          · rcases hlink with ⟨z, hz⟩ | ⟨e, heX, heY, hrep⟩
            · exfalso
              simp only [Finset.mem_inter] at hz
              exact hEq (R.eq_of_mem_parts hRXmem hRYmem (hXsubRX hz.1) (hYsubRY hz.2))
            · refine ⟨e, ?_, ?_⟩
              · refine ⟨RX, hRXmem, RY, hRYmem, hEq, ?_, ?_⟩
                · obtain ⟨u, hu⟩ := heX
                  exact ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1,
                    hXsubRX (Finset.mem_inter.mp hu).2⟩⟩
                · obtain ⟨v, hv⟩ := heY
                  exact ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
                    hYsubRY (Finset.mem_inter.mp hv).2⟩⟩
              · rcases hrep with hsubX | hsubY
                · exact ⟨RX, hRXmem, hsubX.trans hXsubRX⟩
                · exact ⟨RY, hRYmem, hsubY.trans hYsubRY⟩
        · exfalso
          have hYe : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hYne
          subst hYe
          apply hR
          have hXpart : X ∈ (R.restrict hXsub).parts := (finpartition_eq_top_iff hXne _).mp hRX
          simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hXpart
          obtain ⟨_, ⟨RX, hRXmem, hRXeq⟩⟩ := hXpart
          rw [finpartition_eq_top_iff (by simpa using hXne)]
          have hsub : X ∪ ∅ ⊆ RX := by
            rw [Finset.union_empty]
            intro x hx
            have : x ∈ RX ∩ X := hRXeq.symm ▸ hx
            exact (Finset.mem_inter.mp this).1
          exact (Finset.Subset.antisymm (R.le hRXmem) hsub) ▸ hRXmem
      · exfalso
        have hXe : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXne
        subst hXe
        by_cases hYne : Y.Nonempty
        · apply hR
          have hYpart : Y ∈ (R.restrict hYsub).parts := (finpartition_eq_top_iff hYne _).mp hRY
          simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hYpart
          obtain ⟨_, ⟨RY, hRYmem, hRYeq⟩⟩ := hYpart
          rw [finpartition_eq_top_iff (by simpa using hYne)]
          have hsub : ∅ ∪ Y ⊆ RY := by
            rw [Finset.empty_union]
            intro y hy
            have : y ∈ RY ∩ Y := hRYeq.symm ▸ hy
            exact (Finset.mem_inter.mp this).1
          exact (Finset.Subset.antisymm (R.le hRYmem) hsub) ▸ hRYmem
        · have hYe : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hYne
          subst hYe
          apply hR
          ext A
          constructor
          · intro hA
            exfalso
            obtain ⟨x, hx⟩ := R.nonempty_of_mem_parts hA
            exact Finset.notMem_empty x (by simpa using R.le hA hx)
          · intro hA
            rw [Finpartition.mem_parts_top] at hA
            exact absurd hA.1 (by simpa using hA.2)

/-- Partition of `X` into the **anticomponents** of `π` on `X` in `H`. -/
noncomputable def anticomponentsOn [DecidableEq V] (H : Hypergraph3 V E) (π : Quasigraph H)
    (X : Finset V) : Finpartition X :=
  finpartitionOfEquivOn X
    (fun x y => ∃ Y : Finset V, Y ⊆ X ∧ x ∈ Y ∧ y ∈ Y ∧ AnticonnectedOn H π Y)
    (fun x hx => ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.mem_singleton_self x,
      Finset.mem_singleton_self x, anticonnectedOn_singleton H π x⟩)
    (fun _ _ _ _ ⟨Y, hYX, hx, hy, hY⟩ => ⟨Y, hYX, hy, hx, hY⟩)
    (fun _ _ y _ _ _ ⟨Y₁, hY₁X, hx, hy₁, hY₁⟩ ⟨Y₂, hY₂X, hy₂, hz, hY₂⟩ =>
      ⟨Y₁ ∪ Y₂, Finset.union_subset hY₁X hY₂X,
        Finset.mem_union_left _ hx, Finset.mem_union_right _ hz,
        anticonnectedOn_union hY₁ hY₂ (Or.inl ⟨y, Finset.mem_inter.mpr ⟨hy₁, hy₂⟩⟩)⟩)

theorem anticonnectedOn_of_mem_anticomponentsOn [DecidableEq V] (H : Hypergraph3 V E)
    (π : Quasigraph H) {X A : Finset V} (hA : A ∈ (anticomponentsOn H π X).parts) :
    AnticonnectedOn H π A := by
  classical
  rw [anticomponentsOn, mem_finpartitionOfEquivOn] at hA
  obtain ⟨x, hx, rfl⟩ := hA
  set r : V → V → Prop := fun a b => ∃ Y : Finset V, Y ⊆ X ∧ a ∈ Y ∧ b ∈ Y ∧ AnticonnectedOn H π Y
  -- Every `y ∈ A` has an anticonnected witness `Y y ⊆ A` containing `x` and `y`.
  have hwit : ∀ y ∈ X.filter (r x),
      ∃ Y : Finset V, Y ⊆ X.filter (r x) ∧ x ∈ Y ∧ y ∈ Y ∧ AnticonnectedOn H π Y := by
    intro y hy
    obtain ⟨Y, hYX, hxY, hyY, hY⟩ := (Finset.mem_filter.mp hy).2
    refine ⟨Y, ?_, hxY, hyY, hY⟩
    intro z hzY
    exact Finset.mem_filter.mpr ⟨hYX hzY, ⟨Y, hYX, hxY, hzY, hY⟩⟩
  -- Prove by induction on `S ⊆ A` containing `x` that `∃ Z`, `S ⊆ Z ⊆ A` and `AnticonnectedOn H π Z`.
  have hmain : ∀ S : Finset V, S ⊆ X.filter (r x) → x ∈ S →
      ∃ Z : Finset V, S ⊆ Z ∧ Z ⊆ X.filter (r x) ∧ AnticonnectedOn H π Z := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ hx; exact absurd hx (Finset.notMem_empty x)
    | @insert a s has ih =>
      intro hsub hxins
      by_cases hxs : x ∈ s
      · obtain ⟨Z, hsZ, hZA, hZanti⟩ := ih ((Finset.subset_insert a s).trans hsub) hxs
        obtain ⟨Y, hYA, hxY, haY, hYanti⟩ := hwit a (hsub (Finset.mem_insert_self a s))
        refine ⟨Z ∪ Y, ?_, Finset.union_subset hZA hYA,
          anticonnectedOn_union hZanti hYanti (Or.inl ⟨x, Finset.mem_inter.mpr ⟨hsZ hxs, hxY⟩⟩)⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · exact Finset.mem_union_right _ haY
        · exact Finset.mem_union_left _ (hsZ hzs)
      · rcases Finset.mem_insert.mp hxins with rfl | h
        · clear ih hxs has
          have hs_sub : s ⊆ X.filter (r x) := (Finset.subset_insert x s).trans hsub
          revert hs_sub
          induction s using Finset.induction_on with
          | empty =>
            intro _
            refine ⟨{x}, Finset.Subset.refl _, Finset.singleton_subset_iff.mpr
              (hsub (Finset.mem_insert_self x ∅)), anticonnectedOn_singleton H π x⟩
          | @insert b t hbt iht =>
            intro hbt_sub
            have ha_mem : x ∈ X.filter (r x) :=
              Finset.mem_filter.mpr ⟨hx, ⟨{x}, Finset.singleton_subset_iff.mpr hx,
                Finset.mem_singleton_self x, Finset.mem_singleton_self x,
                anticonnectedOn_singleton H π x⟩⟩
            obtain ⟨Z, hZsub, hZA, hZanti⟩ := iht
              (Finset.insert_subset ha_mem ((Finset.subset_insert b t).trans hbt_sub))
              (Finset.mem_insert_self x t)
              ((Finset.subset_insert b t).trans hbt_sub)
            obtain ⟨Y, hYA, haY, hbY, hYanti⟩ := hwit b (hbt_sub (Finset.mem_insert_self b t))
            refine ⟨Z ∪ Y, ?_, Finset.union_subset hZA hYA,
              anticonnectedOn_union hZanti hYanti
                (Or.inl ⟨x, Finset.mem_inter.mpr ⟨hZsub (Finset.mem_insert_self x t), haY⟩⟩)⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzt
            · exact Finset.mem_union_left _ (hZsub (Finset.mem_insert_self z t))
            · rcases Finset.mem_insert.mp hzt with rfl | hzt'
              · exact Finset.mem_union_right _ hbY
              · exact Finset.mem_union_left _ (hZsub (Finset.mem_insert_of_mem hzt'))
        · exact absurd h hxs
  have hxA : x ∈ X.filter (r x) := Finset.mem_filter.mpr ⟨hx,
    ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.mem_singleton_self x,
      Finset.mem_singleton_self x, anticonnectedOn_singleton H π x⟩⟩
  obtain ⟨Z, hAZ, hZA, hZanti⟩ := hmain (X.filter (r x)) (Finset.Subset.refl _) hxA
  have hEq : Z = X.filter (r x) := Finset.Subset.antisymm hZA hAZ
  have hAnti' : AnticonnectedOn H π (X.filter (r x)) := hEq ▸ hZanti
  convert hAnti' using 1
  ext y; simp [r]

theorem subset_part_anticomponentsOn_of_anticonnectedOn [DecidableEq V] (H : Hypergraph3 V E)
    (π : Quasigraph H) {X Y : Finset V} (hYX : Y ⊆ X) (hYne : Y.Nonempty)
    (hanti : AnticonnectedOn H π Y) :
    ∃ A ∈ (anticomponentsOn H π X).parts, Y ⊆ A := by
  classical
  obtain ⟨x, hxY⟩ := hYne
  refine ⟨X.filter fun y => ∃ Z : Finset V, Z ⊆ X ∧ x ∈ Z ∧ y ∈ Z ∧ AnticonnectedOn H π Z, ?_, ?_⟩
  · rw [anticomponentsOn, mem_finpartitionOfEquivOn]
    refine ⟨x, hYX hxY, ?_⟩
    ext y; simp
  · intro y hyY
    exact Finset.mem_filter.mpr ⟨hYX hyY, ⟨Y, hYX, hxY, hyY, hanti⟩⟩

theorem anticomponentsOn_eq_top_iff [DecidableEq V] (H : Hypergraph3 V E) (π : Quasigraph H)
    {X : Finset V} (hX : X.Nonempty) :
    anticomponentsOn H π X = ⊤ ↔ AnticonnectedOn H π X := by
  rw [finpartition_eq_top_iff hX]
  constructor
  · exact anticonnectedOn_of_mem_anticomponentsOn H π
  · intro hanti
    obtain ⟨A, hA, hXA⟩ :=
      subset_part_anticomponentsOn_of_anticonnectedOn H π (Finset.Subset.refl X) hX hanti
    have hEq : A = X := Finset.Subset.antisymm ((anticomponentsOn H π X).le hA) hXA
    exact hEq ▸ hA

/-- Two distinct anticomponents of `π` on `X` cannot be linked by a hyperedge `e` with
`π.rep e ⊆ A ∨ π.rep e ⊆ B`. -/
theorem not_link_of_ne_anticomponentsOn [DecidableEq V] (H : Hypergraph3 V E) (π : Quasigraph H)
    {X A B : Finset V} (hA : A ∈ (anticomponentsOn H π X).parts)
    (hB : B ∈ (anticomponentsOn H π X).parts) (hAB : A ≠ B) (e : E)
    (heA : (H.verts e ∩ A).Nonempty) (heB : (H.verts e ∩ B).Nonempty) :
    ¬ (π.rep e ⊆ A ∨ π.rep e ⊆ B) := by
  intro hrep
  have hantiAB : AnticonnectedOn H π (A ∪ B) :=
    anticonnectedOn_union
      (anticonnectedOn_of_mem_anticomponentsOn H π hA)
      (anticonnectedOn_of_mem_anticomponentsOn H π hB)
      (Or.inr ⟨e, heA, heB, hrep⟩)
  have hsubX : A ∪ B ⊆ X := Finset.union_subset ((anticomponentsOn H π X).le hA)
    ((anticomponentsOn H π X).le hB)
  have hne : (A ∪ B).Nonempty := ((anticomponentsOn H π X).nonempty_of_mem_parts hA).mono
    Finset.subset_union_left
  obtain ⟨C, hC, hABC⟩ := subset_part_anticomponentsOn_of_anticonnectedOn H π hsubX hne hantiAB
  obtain ⟨a, ha⟩ := (anticomponentsOn H π X).nonempty_of_mem_parts hA
  obtain ⟨b, hb⟩ := (anticomponentsOn H π X).nonempty_of_mem_parts hB
  have hAC : A = C := (anticomponentsOn H π X).eq_of_mem_parts hA hC ha
    (hABC (Finset.mem_union_left _ ha))
  have hBC : B = C := (anticomponentsOn H π X).eq_of_mem_parts hB hC hb
    (hABC (Finset.mem_union_right _ hb))
  exact hAB (hAC.trans hBC.symm)

/-! ### Stability Lemmas (Lemmas 3, 4, 5, 6 and Observation 12 of Kaiser–Vrána 2020) -/

/-- Lemma 3 (`l:no-change`): anticonnectivity on `Y` depends only on `π(e)` for hyperedges `e`
with `|e ∩ Y| ≥ 2`. -/
theorem anticonnectedOn_of_eq_on_pairs [DecidableEq V] {H : Hypergraph3 V E}
    {π ρ : Quasigraph H} {Y : Finset V}
    (heq : ∀ e : E, 2 ≤ (H.verts e ∩ Y).card → π.rep e = ρ.rep e)
    (hπ : AnticonnectedOn H π Y) : AnticonnectedOn H ρ Y := by
  intro R hR
  obtain ⟨e, hcross, A, hA, hrep⟩ := hπ R hR
  have hcard : 2 ≤ (H.verts e ∩ Y).card := by
    obtain ⟨B₁, hB₁, B₂, hB₂, hne, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hcross
    simp only [Finset.mem_inter] at hu hv
    have huv : u ≠ v := by
      intro h; subst h
      exact hne (R.eq_of_mem_parts hB₁ hB₂ hu.2 hv.2)
    have hsub : {u, v} ⊆ H.verts e ∩ Y := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hu.1, R.le hB₁ hu.2⟩
      · exact Finset.mem_inter.mpr ⟨hv.1, R.le hB₂ hv.2⟩
    calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
      _ ≤ (H.verts e ∩ Y).card := Finset.card_le_card hsub
  exact ⟨e, hcross, A, hA, heq e hcard ▸ hrep⟩

/-- Lemma 4 (`l:H-e`): deleting a hyperedge `e` with `|e ∩ X| ≤ 1` preserves anticonnectivity
on `X`. -/
theorem anticonnectedOn_deleteEdge [DecidableEq V] {H : Hypergraph3 V E} {π : Quasigraph H}
    {X : Finset V} {e : E} (hle : (H.verts e ∩ X).card ≤ 1)
    (hπ : AnticonnectedOn H π X) :
    AnticonnectedOn (H.deleteEdge e) (π.restrictDeleteEdge e) X := by
  intro R hR
  obtain ⟨f, hcross, A, hA, hrep⟩ := hπ R hR
  have hfe : f ≠ e := by
    intro h; subst h
    obtain ⟨B₁, hB₁, B₂, hB₂, hne, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hcross
    simp only [Finset.mem_inter] at hu hv
    have huv : u ≠ v := by
      intro h'; subst h'
      exact hne (R.eq_of_mem_parts hB₁ hB₂ hu.2 hv.2)
    have hsub : {u, v} ⊆ H.verts f ∩ X := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hu.1, R.le hB₁ hu.2⟩
      · exact Finset.mem_inter.mpr ⟨hv.1, R.le hB₂ hv.2⟩
    have h2 : 2 ≤ (H.verts f ∩ X).card := by
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
        _ ≤ (H.verts f ∩ X).card := Finset.card_le_card hsub
    omega
  exact ⟨⟨f, hfe⟩, hcross, A, hA, hrep⟩

/-- Deleting a hyperedge `e` from `H` can only shrink anticonnectivity (monotone in `H`). -/
theorem anticonnectedOn_of_deleteEdge [DecidableEq V] {H : Hypergraph3 V E} {π : Quasigraph H}
    {X : Finset V} {e : E}
    (hπ : AnticonnectedOn (H.deleteEdge e) (π.restrictDeleteEdge e) X) :
    AnticonnectedOn H π X := by
  intro R hR
  obtain ⟨⟨f, _⟩, hcross, A, hA, hrep⟩ := hπ R hR
  exact ⟨f, hcross, A, hA, hrep⟩

/-- Lemma 5(i) (`l:sub-add`): adding `(uv)_e` to `π` preserves anticonnectivity on `X`
provided `u, v ∈ Y ⊆ X` and `π + (uv)_e` is anticonnected on `Y`. -/
theorem anticonnectedOn_addEdge [DecidableEq V] [DecidableEq E] {H : Hypergraph3 V E}
    {π : Quasigraph H} {Y X : Finset V} (hYX : Y ⊆ X)
    (e : E) (u v : V) (hu : u ∈ H.verts e) (hv : v ∈ H.verts e) (huv : u ≠ v)
    (huY : u ∈ Y) (hvY : v ∈ Y)
    (hπX : AnticonnectedOn H π X)
    (hρY : AnticonnectedOn H (π.addEdge e u v hu hv huv) Y) :
    AnticonnectedOn H (π.addEdge e u v hu hv huv) X := by
  classical
  intro R hR
  by_cases hRY : R.restrict hYX ≠ ⊤
  · obtain ⟨f, hcross, A, hA, hrep⟩ := hρY (R.restrict hYX) hRY
    have hcross' : Crosses R (H.verts f) := finpartition_restrict_crosses hYX R hcross
    simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hA
    obtain ⟨_, ⟨RA, hRA, rfl⟩⟩ := hA
    exact ⟨f, hcross', RA, hRA, hrep.trans Finset.inter_subset_left⟩
  · push Not at hRY
    have hYne : Y.Nonempty := ⟨u, huY⟩
    have hYpart : Y ∈ (R.restrict hYX).parts := (finpartition_eq_top_iff hYne _).mp hRY
    simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hYpart
    obtain ⟨_, ⟨RY, hRYmem, hRYeq⟩⟩ := hYpart
    have hYsubRY : Y ⊆ RY := by
      intro y hy
      have : y ∈ RY ∩ Y := hRYeq.symm ▸ hy
      exact (Finset.mem_inter.mp this).1
    obtain ⟨f, hcross, A, hA, hrep⟩ := hπX R hR
    by_cases hfe : f = e
    · subst hfe
      refine ⟨f, hcross, RY, hRYmem, ?_⟩
      simp only [Quasigraph.addEdge_rep_self]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hYsubRY huY
      · exact hYsubRY hvY
    · exact ⟨f, hcross, A, hA, by simpa [hfe] using hrep⟩

/-- Lemma 6(i) (`l:sub-remove`): removing a hyperedge from `π` preserves anticonnectivity on `X`. -/
theorem anticonnectedOn_deleteEdge_rep [DecidableEq V] [DecidableEq E] {H : Hypergraph3 V E}
    {π : Quasigraph H} {X : Finset V} (e : E) (hπ : AnticonnectedOn H π X) :
    AnticonnectedOn H (π.deleteEdge e) X := by
  intro R hR
  obtain ⟨f, hcross, A, hA, hrep⟩ := hπ R hR
  by_cases hfe : f = e
  · subst hfe
    exact ⟨f, hcross, A, hA, by simp⟩
  · exact ⟨f, hcross, A, hA, by simpa [hfe] using hrep⟩

end AnticonnectedOn

/-! ### Solid Partitions, Bridges, Antibridges, and Redundancy -/

section Bridges

variable [Fintype V] [DecidableEq V] {H : Hypergraph3 V E}

/-- A partition `P` of `V` is **`π`-solid** if `π` is both connected and anticonnected on
every class `X ∈ P.parts`. -/
def IsSolid (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) : Prop :=
  ∀ X ∈ P.parts, ConnectedOn π X ∧ AnticonnectedOn H π X

/-- A partition `P` of `V` is **`π`-skeletal** if `P` is `π`-solid and the complement of `π / P`
in `H / P` is acyclic. -/
def IsSkeletal (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) : Prop :=
  IsSolid H π P ∧ (π.contract P).complement.IsHyperAcyclic

/-- `e` is an **`X`-bridge** with respect to `π` if `|e ∩ X| = 2`, `e` is used by `π`,
`π(e) ⊆ X`, and `π - e` is not connected on `X`. -/
def IsBridgeOn [DecidableEq E] (H : Hypergraph3 V E) (π : Quasigraph H)
    (X : Finset V) (e : E) : Prop :=
  (H.verts e ∩ X).card = 2 ∧ π.used e ∧ π.rep e ⊆ X ∧ ¬ ConnectedOn (π.deleteEdge e) X

/-- `e` is an **`X`-antibridge** with respect to `π` if `|e ∩ X| = 2`, `e` is not used by `π`,
and `π` is not anticonnected on `X` in `H - e`. -/
def IsAntibridgeOn (H : Hypergraph3 V E) (π : Quasigraph H) (X : Finset V) (e : E) : Prop :=
  (H.verts e ∩ X).card = 2 ∧ ¬ π.used e ∧
    ¬ AnticonnectedOn (H.deleteEdge e) (π.restrictDeleteEdge e) X

/-- `e` is a **`P`-bridge** if it is an `X`-bridge for some `X ∈ P.parts`. -/
def IsBridge [DecidableEq E] (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) (e : E) : Prop :=
  ∃ X ∈ P.parts, IsBridgeOn H π X e

/-- `e` is a **`P`-antibridge** if it is an `X`-antibridge for some `X ∈ P.parts`. -/
def IsAntibridge (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) (e : E) : Prop :=
  ∃ X ∈ P.parts, IsAntibridgeOn H π X e

/-- `e` is **redundant** (with respect to `π` and `P`) if `e` crosses `P`, is not used by `π`,
and is not a `P`-antibridge. -/
def IsRedundant (H : Hypergraph3 V E) (π : Quasigraph H) (P : VPart V) (e : E) : Prop :=
  Crosses P (H.verts e) ∧ ¬ π.used e ∧ ¬ IsAntibridge H π P e

/-- `e` is **weakly redundant** (with respect to `π` and `P`) if either it is redundant, or
it crosses `P`, is used by `π`, and is not a `P`-bridge. -/
def IsWeaklyRedundant [DecidableEq E] (H : Hypergraph3 V E) (π : Quasigraph H)
    (P : VPart V) (e : E) : Prop :=
  IsRedundant H π P e ∨ (Crosses P (H.verts e) ∧ π.used e ∧ ¬ IsBridge H π P e)

omit [Fintype V] in
/-- Observation 12 (`obs:anti`): if `e ∩ X = {u, v}` and `π + (uv)_e` is anticonnected on `X`,
then `e` is not an `X`-antibridge with respect to `π`. -/
theorem not_isAntibridgeOn_of_addEdge [DecidableEq E] {π : Quasigraph H} {X : Finset V}
    {e : E} {u v : V} (hu : u ∈ H.verts e) (hv : v ∈ H.verts e) (huv : u ≠ v)
    (heX : H.verts e ∩ X = {u, v})
    (hanti : AnticonnectedOn H (π.addEdge e u v hu hv huv) X) :
    ¬ IsAntibridgeOn H π X e := by
  intro ⟨_, _, hnot⟩
  apply hnot
  intro R hR
  obtain ⟨f, hcross, A, hA, hrep⟩ := hanti R hR
  have hfe : f ≠ e := by
    intro h; subst h
    simp only [Quasigraph.addEdge_rep_self] at hrep
    obtain ⟨B₁, hB₁, B₂, hB₂, hne, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hcross
    simp only [Finset.mem_inter] at hx hy
    have hx' : x ∈ ({u, v} : Finset V) := heX ▸ Finset.mem_inter.mpr ⟨hx.1, R.le hB₁ hx.2⟩
    have hy' : y ∈ ({u, v} : Finset V) := heX ▸ Finset.mem_inter.mpr ⟨hy.1, R.le hB₂ hy.2⟩
    have hB₁A : B₁ = A := R.eq_of_mem_parts hB₁ hA hx.2 (hrep hx')
    have hB₂A : B₂ = A := R.eq_of_mem_parts hB₂ hA hy.2 (hrep hy')
    exact hne (hB₁A.trans hB₂A.symm)
  exact ⟨⟨f, hfe⟩, hcross, A, hA, by simpa [Quasigraph.restrictDeleteEdge, hfe] using hrep⟩

omit [Fintype V] in
/-- If `e` is used by `π` with `π.rep e = H.verts e ∩ X` (in particular when `|H.verts e ∩ X| = 2`
and `π.rep e ⊆ X`) and `π` is anticonnected on `X` in `H`, then `π - e` is already anticonnected
on `X` in `H - e` (so `e` is NOT an `X`-antibridge for `π - e`). -/
theorem anticonnectedOn_deleteEdge_of_used_in_part [DecidableEq E] {π : Quasigraph H}
    {X : Finset V} {e : E} (hcard : (H.verts e ∩ X).card = 2)
    (hused : π.used e) (hsub : π.rep e ⊆ X) (hanti : AnticonnectedOn H π X) :
    AnticonnectedOn (H.deleteEdge e) ((π.deleteEdge e).restrictDeleteEdge e) X := by
  have heq : π.rep e = H.verts e ∩ X := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.subset_inter (π.rep_sub e) hsub
    · rw [(π.used_iff_card_eq_two e).mp hused, hcard]
  intro R hR
  obtain ⟨f, hcross, A, hA, hrep⟩ := hanti R hR
  have hfe : f ≠ e := by
    intro h; subst h
    obtain ⟨B₁, hB₁, B₂, hB₂, hne, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hcross
    simp only [Finset.mem_inter] at hx hy
    have hx' : x ∈ π.rep f := heq ▸ Finset.mem_inter.mpr ⟨hx.1, R.le hB₁ hx.2⟩
    have hy' : y ∈ π.rep f := heq ▸ Finset.mem_inter.mpr ⟨hy.1, R.le hB₂ hy.2⟩
    have hB₁A : B₁ = A := R.eq_of_mem_parts hB₁ hA hx.2 (hrep hx')
    have hB₂A : B₂ = A := R.eq_of_mem_parts hB₂ hA hy.2 (hrep hy')
    exact hne (hB₁A.trans hB₂A.symm)
  exact ⟨⟨f, hfe⟩, hcross, A, hA, by simpa [Quasigraph.restrictDeleteEdge, hfe] using hrep⟩

omit [Fintype V] in
/-- If `f` is an `S`-antibridge for `π` (with `π` anticonnected on `S` in `H`), then the two
vertices of `f ∩ S` lie in distinct anticomponents of `π` on `S` in `H - f`; hence every
anticomponent `A` of `π` on `S` in `H - f` satisfies `|f ∩ A| ≤ 1`. -/
theorem card_inter_le_one_of_mem_anticomponents_antibridge {π : Quasigraph H} {S A : Finset V}
    {f : E} (hantiS : AnticonnectedOn H π S) (hbridge : IsAntibridgeOn H π S f)
    (hA : A ∈ (anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) S).parts) :
    (H.verts f ∩ A).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have h2 : (H.verts f ∩ S).card = 2 := hbridge.1
  have hsubA : H.verts f ∩ S ⊆ A := by
    have hcard_eq : (H.verts f ∩ A).card = (H.verts f ∩ S).card := by
      have hle : (H.verts f ∩ A).card ≤ (H.verts f ∩ S).card :=
        Finset.card_le_card (Finset.inter_subset_inter_left
          ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) S).le hA))
      omega
    have heq : H.verts f ∩ A = H.verts f ∩ S :=
      Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_inter_left
          ((anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) S).le hA))
        hcard_eq.ge
    rw [← heq]
    exact Finset.inter_subset_right
  -- Then `R := anticomponentsOn (H - f) π S` is nontrivial (since `f` is an `S`-antibridge),
  -- yet `f` does not cross `R` (since `f ∩ S ⊆ A ∈ R.parts`), contradicting `hantiS`!
  set R := anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f) S
  have hSne : S.Nonempty := Finset.card_pos.mp (by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := H.verts f) (s₂ := S))
    omega)
  have hRne : R ≠ ⊤ := by
    intro htop
    exact hbridge.2.2 ((anticomponentsOn_eq_top_iff (H.deleteEdge f) (π.restrictDeleteEdge f) hSne).mp htop)
  obtain ⟨g, hcross, B, hB, hrep⟩ := hantiS R hRne
  have hgf : g ≠ f := by
    intro h; subst h
    obtain ⟨C₁, hC₁, C₂, hC₂, hne, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hcross
    simp only [Finset.mem_inter] at hu hv
    have huA : u ∈ A := hsubA (Finset.mem_inter.mpr ⟨hu.1, R.le hC₁ hu.2⟩)
    have hvA : v ∈ A := hsubA (Finset.mem_inter.mpr ⟨hv.1, R.le hC₂ hv.2⟩)
    exact hne ((R.eq_of_mem_parts hC₁ hA hu.2 huA).trans (R.eq_of_mem_parts hC₂ hA hv.2 hvA).symm)
  -- Now `g ≠ f` crosses `R` with `π.rep g ⊆ B ∈ R.parts`, linking `B` to another part `C ∈ R.parts`!
  obtain ⟨C₁, hC₁, C₂, hC₂, hne, h1, h2⟩ := hcross
  have hother : ∃ C ∈ R.parts, C ≠ B ∧ (H.verts g ∩ C).Nonempty := by
    by_cases h1B : C₁ = B
    · exact ⟨C₂, hC₂, h1B ▸ hne.symm, h2⟩
    · exact ⟨C₁, hC₁, h1B, h1⟩
  obtain ⟨C, hC, hCB, hgC⟩ := hother
  -- Either `π.rep g = ∅` (so `g` links `C₁` and `C₂`) or `π.rep g` is nonempty inside `B` (so `g` intersects `B` and `C`).
  by_cases husedg : π.used g
  · obtain ⟨w, hw⟩ := husedg
    have hgB : (H.verts g ∩ B).Nonempty := ⟨w, Finset.mem_inter.mpr ⟨π.rep_sub g hw, hrep hw⟩⟩
    exact not_link_of_ne_anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f)
      hB hC hCB.symm ⟨g, hgf⟩ hgB hgC (Or.inl hrep)
  · have hemp : π.rep g = ∅ := (π.not_used_iff_eq_empty g).mp husedg
    exact not_link_of_ne_anticomponentsOn (H.deleteEdge f) (π.restrictDeleteEdge f)
      hC₁ hC₂ hne ⟨g, hgf⟩ h1 h2 (Or.inl (by simp [Quasigraph.restrictDeleteEdge, hemp]))

omit [Fintype V] in
/-- If `f` is an `S`-bridge for `π` (with `π` connected on `S`), then `π.rep f` is NOT contained
in any single component `A` of `π - f` on `S`. -/
theorem not_rep_subset_of_mem_components_bridge [DecidableEq E] {π : Quasigraph H} {S A : Finset V}
    {f : E} (hconnS : ConnectedOn π S) (hbridge : IsBridgeOn H π S f)
    (hA : A ∈ (componentsOn (π.deleteEdge f) S).parts) :
    ¬ π.rep f ⊆ A := by
  intro hsubA
  have hconnA : ConnectedOn (π.deleteEdge f) A :=
    connectedOn_of_mem_componentsOn (π.deleteEdge f) hA
  exact hbridge.2.2.2 (connectedOn_deleteEdge_rep π f
    ((componentsOn (π.deleteEdge f) S).le hA) hsubA hconnS hconnA)

end Bridges

end KaiserVrana
