import Submission.EG.Defs

/-! # Families of expanding cores

The graph is kept fixed: `interiors E C` is the union of the **individual**
induced edge sets, not the graph induced on `support C`. In particular,
`remainder E C` retains *all* inter-core edges as well as exterior edges.
-/

namespace EG.Cores

/-- The union of the vertex sets of the cores. -/
def support (C : Finset VSet) : VSet := C.biUnion id

/-- The union of the individual interiors. -/
noncomputable def interiors (E : Edges) (C : Finset VSet) : Edges := C.biUnion (inside E)

/-- Exactly the edges of `E` not internal to a single core. -/
noncomputable def remainder (E : Edges) (C : Finset VSet) : Edges := E \ interiors E C

/-- A core family may leave vertices of `S` uncovered. -/
structure Family (S : VSet) (E : Edges) (h : ℝ) (C : Finset VSet) : Prop where
  sub : ∀ A ∈ C, A ⊆ S
  disj : (C : Set VSet).PairwiseDisjoint id
  two_le : ∀ A ∈ C, 2 ≤ A.card
  expands : ∀ A ∈ C, Expands E A h

@[simp] theorem mem_support {C : Finset VSet} {x : ℕ} : x ∈ support C ↔ ∃ A ∈ C, x ∈ A :=
  Finset.mem_biUnion

theorem subset_support {C : Finset VSet} {A : VSet} (ha : A ∈ C) : A ⊆ support C :=
  fun _ hx => mem_support.mpr ⟨_, ha, hx⟩

theorem Family.support_subset {S E h C} (hc : Family S E h C) : support C ⊆ S :=
  Finset.biUnion_subset.mpr hc.sub

theorem Family.card_support {S E h C} (hc : Family S E h C) :
    (support C).card = ∑ A ∈ C, A.card := Finset.card_biUnion hc.disj

@[simp] theorem mem_inside_mk {E : Edges} {A : VSet} {x y : ℕ} :
    s(x,y) ∈ inside E A ↔ s(x,y) ∈ E ∧ x ∈ A ∧ y ∈ A := by classical simp [inside]

@[simp] theorem mem_interiors {E : Edges} {C : Finset VSet} {a : Edge} :
    a ∈ interiors E C ↔ ∃ A ∈ C, a ∈ inside E A := Finset.mem_biUnion

theorem mem_remainder_iff {E : Edges} {C : Finset VSet} {a : Edge} :
    a ∈ remainder E C ↔ a ∈ E ∧ ∀ A ∈ C, a ∉ inside E A := by simp [remainder]

theorem inside_eq_of_on {S : VSet} {E : Edges} (hg : On S E) : inside E S = E := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => exact mem_inside_mk.trans ⟨And.left, fun he => ⟨he, (hg he).1, (hg he).2.1⟩⟩

/-- If just one endpoint is exterior to the initial union, this edge is
already in the initial sparse remainder, regardless of later promotions. -/
theorem mem_remainder_of_notMem_support {C : Finset VSet} {E : Edges} {x y : ℕ}
    (he : s(x,y) ∈ E) (hx : x ∉ support C) : s(x,y) ∈ remainder E C :=
  mem_remainder_iff.mpr ⟨he, fun _ ha hi => hx (subset_support ha (mem_inside_mk.mp hi).2.1)⟩

/-- All unordered edges with an endpoint in `X` and an endpoint in `Y`. -/
def between (E : Edges) (X Y : VSet) : Edges :=
  X.biUnion fun x => (nbr E x Y).image fun y => s(x,y)

theorem mem_between {E : Edges} {X Y : VSet} {x y : ℕ} (he : s(x,y) ∈ E)
    (hx : x ∈ X) (hy : y ∈ Y) : s(x,y) ∈ between E X Y :=
  Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy, he⟩)⟩

theorem card_between_le (E : Edges) (X Y : VSet) : (between E X Y).card ≤ cross E X Y :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)

theorem cross_comm (E : Edges) (X Y : VSet) : cross E X Y = cross E Y X := by
  have formula (U W : VSet) : cross E U W = ∑ x ∈ U, ∑ y ∈ W, if s(x,y) ∈ E then 1 else 0 := by
    simp [cross, nbr]
  rw [formula, Finset.sum_comm, formula]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [Sym2.eq_swap (a := x) (b := y)]

theorem cross_mono {E : Edges} {X Y U W : VSet} (hx : X ⊆ U) (hy : Y ⊆ W) :
    cross E X Y ≤ cross E U W := by
  unfold cross
  exact (Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset_filter _ hy)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hx fun _ _ _ => Nat.zero_le _)

theorem expands_mono {E : Edges} {A : VSet} {h g : ℝ} (he : Expands E A h) (hg : g ≤ h) :
    Expands E A g := fun X hX => (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)).trans (he X hX)

/-- The singleton cut in a nonsingleton `h`-expander gives order at least `h+1`. -/
theorem order_of_expands {E : Edges} {A : VSet} {h : ℝ} (ha : 2 ≤ A.card) (he : Expands E A h) :
    h + 1 ≤ (A.card : ℝ) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hsub : {x} ⊆ A := Finset.singleton_subset_iff.mpr hx
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  simp only [Finset.card_singleton] at hcard
  have hone : 1 ≤ (A \ {x}).card := by omega
  have hcut := he {x} hsub
  simp only [Finset.card_singleton, min_eq_left hone, Nat.cast_one, mul_one, cross,
    Finset.sum_singleton] at hcut
  have hle : (nbr E x (A \ {x})).card ≤ (A \ {x}).card := Finset.card_le_card (Finset.filter_subset ..)
  have hsum : ((A \ {x}).card : ℝ) + 1 = A.card := by exact_mod_cast hcard
  linarith [show ((nbr E x (A \ {x})).card : ℝ) ≤ (A \ {x}).card by exact_mod_cast hle]

theorem Family.part_order {S E h C} (hc : Family S E h C) {A : VSet} (ha : A ∈ C) :
    h + 1 ≤ (A.card : ℝ) := order_of_expands (hc.two_le A ha) (hc.expands A ha)

theorem Family.count_le {S E h C} (hc : Family S E h C) (hh : 0 < h) :
    (C.card : ℝ) ≤ (S.card : ℝ) / h := by
  apply (le_div_iff₀ hh).mpr
  calc
    _ = ∑ _ ∈ C, h := by simp
    _ ≤ ∑ A ∈ C, (A.card : ℝ) := Finset.sum_le_sum (fun A hA => by linarith [hc.part_order hA])
    _ = ((support C).card : ℝ) := by exact_mod_cast hc.card_support.symm
    _ ≤ S.card := by exact_mod_cast Finset.card_le_card hc.support_subset

theorem Family.weaken {S E h C} (hc : Family S E h C) {g : ℝ} (hg : g ≤ h) : Family S E g C :=
  { hc with expands := fun A hA => expands_mono (hc.expands A hA) hg }

end EG.Cores
