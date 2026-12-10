import Submission.SignedLaminar

/-!
# Averaging kernels for finite partitions

A key function describes a partition without choosing representatives. Every
vertex indexes its whole fiber; division by the fiber cardinality ensures that
the sum of the anchor weights counts each eligible mixed block exactly once.
The target types of the keys need not be finite.

Refining keys give nested or disjoint fibers. Removing the one-sided blocks
can only decrease the signed kernel and leaves the opposite-sign kernel
unchanged. These statements are independent of any arithmetic interpretation
of the keys or any choice of a finite type of layers.
-/

open scoped BigOperators NNReal

namespace PartitionLayer

noncomputable section

variable {V α β : Type*} [Fintype V]
  [DecidableEq α] [DecidableEq β]

/-- The equivalence class of an anchor under equality of keys. -/
def fiber (key : V → α) (x : V) : Finset V :=
  Finset.univ.filter (fun i => key i = key x)

@[simp] theorem mem_fiber (key : V → α) (x i : V) :
    i ∈ fiber key x ↔ key i = key x := by
  simp [fiber]

@[simp] theorem mem_fiber_self (key : V → α) (x : V) : x ∈ fiber key x := by
  simp

theorem fiber_card_pos (key : V → α) (x : V) : 0 < (fiber key x).card :=
  Finset.card_pos.mpr ⟨x, mem_fiber_self key x⟩

/-- Equal keys give equal fibers, even when the anchors are different. -/
theorem fiber_eq (key : V → α) {x y : V} (h : key x = key y) :
    fiber key x = fiber key y := by
  ext i
  simp only [mem_fiber, h]

@[simp] theorem fiber_eq_iff (key : V → α) (x y : V) :
    fiber key x = fiber key y ↔ key x = key y := by
  constructor
  · intro h
    exact (mem_fiber key y x).mp (h ▸ mem_fiber_self key x)
  · exact fiber_eq key

theorem fiber_disjoint_of_ne (key : V → α) {x y : V} (h : key x ≠ key y) :
    Disjoint (fiber key x) (fiber key y) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact h (((mem_fiber key x i).mp hi).symm.trans ((mem_fiber key y i).mp hj))

/-- Fibers of one key are equal or disjoint. -/
theorem fiber_eq_or_disjoint (key : V → α) (x y : V) :
    fiber key x = fiber key y ∨ Disjoint (fiber key x) (fiber key y) := by
  by_cases h : key x = key y
  · exact Or.inl (fiber_eq key h)
  · exact Or.inr (fiber_disjoint_of_ne key h)

/-- Laminarity in the format used by `SignedLaminar`. -/
theorem fiber_laminar (key : V → α) (x y : V) :
    fiber key x ⊆ fiber key y ∨ fiber key y ⊆ fiber key x ∨
      Disjoint (fiber key x) (fiber key y) := by
  rcases fiber_eq_or_disjoint key x y with h | h
  · exact Or.inl (Finset.subset_of_eq h)
  · exact Or.inr (Or.inr h)

/-- A fiber for a finer key lies in the coarse fiber at the same anchor. -/
theorem fiber_subset_of_refinement (key₁ : V → α) (key₂ : V → β)
    (href : ∀ i j, key₂ i = key₂ j → key₁ i = key₁ j) (x : V) :
    fiber key₂ x ⊆ fiber key₁ x := by
  intro i hi
  exact (mem_fiber key₁ x i).mpr (href i x ((mem_fiber key₂ x i).mp hi))

/-- Any fine fiber is contained in, or disjoint from, any coarse fiber. -/
theorem fiber_subset_or_disjoint_of_refinement (key₁ : V → α) (key₂ : V → β)
    (href : ∀ i j, key₂ i = key₂ j → key₁ i = key₁ j) (x y : V) :
    fiber key₂ y ⊆ fiber key₁ x ∨ Disjoint (fiber key₁ x) (fiber key₂ y) := by
  by_cases h : key₁ y = key₁ x
  · left
    rw [← fiber_eq key₁ h]
    exact fiber_subset_of_refinement key₁ key₂ href y
  · right
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hiy := href i y ((mem_fiber key₂ y i).mp hj)
    exact h (hiy.symm.trans ((mem_fiber key₁ x i).mp hi))

/-- Cross-level laminarity for two keys related by refinement. -/
theorem fiber_laminar_of_refinement (key₁ : V → α) (key₂ : V → β)
    (href : ∀ i j, key₂ i = key₂ j → key₁ i = key₁ j) (x y : V) :
    fiber key₁ x ⊆ fiber key₂ y ∨ fiber key₂ y ⊆ fiber key₁ x ∨
      Disjoint (fiber key₁ x) (fiber key₂ y) := by
  exact Or.inr (fiber_subset_or_disjoint_of_refinement key₁ key₂ href x y)

/-- A block is mixed if it contains both Boolean signs. -/
def mixed (s : V → Bool) (B : Finset V) : Prop :=
  (∃ i ∈ B, s i = true) ∧ (∃ j ∈ B, s j = false)

omit [Fintype V] in
instance decidableMixed (s : V → Bool) (B : Finset V) : Decidable (mixed s B) := by
  unfold mixed
  infer_instance

omit [Fintype V] in
/-- Two vertices with different signs witness that a block is mixed. -/
theorem mixed_of_mem_of_ne (s : V → Bool) (B : Finset V) {i j : V}
    (hi : i ∈ B) (hj : j ∈ B) (hs : s i ≠ s j) : mixed s B := by
  cases hsi : s i
  · have hsj : s j = true := by
      cases hsj : s j <;> simp_all
    exact ⟨⟨j, hj, hsj⟩, ⟨i, hi, hsi⟩⟩
  · have hsj : s j = false := by
      cases hsj : s j <;> simp_all
    exact ⟨⟨i, hi, hsi⟩, ⟨j, hj, hsj⟩⟩

theorem mixed_fiber_of_ne (key : V → α) (s : V → Bool) {i j : V}
    (hkey : key i = key j) (hs : s i ≠ s j) : mixed s (fiber key i) :=
  mixed_of_mem_of_ne s (fiber key i) (mem_fiber_self key i)
    ((mem_fiber key i j).mpr hkey.symm) hs

variable (key : V → α) (s : V → Bool) (eligible : V → Prop)
  [DecidablePred eligible] (γ : ℝ≥0)

/-- The real weight of an anchor. All anchors in a retained block together
have weight `γ`; ineligible and one-sided blocks have weight zero. -/
def weight (x : V) : ℝ :=
  if eligible x ∧ mixed s (fiber key x) then (γ : ℝ) / (fiber key x).card else 0

theorem weight_nonneg (x : V) : 0 ≤ weight key s eligible γ x := by
  unfold weight
  split_ifs <;> positivity

theorem eligible_of_weight_pos {x : V} (h : 0 < weight key s eligible γ x) :
    eligible x := by
  by_contra he
  simp [weight, he] at h

theorem mixed_of_weight_pos {x : V} (h : 0 < weight key s eligible γ x) :
    mixed s (fiber key x) := by
  by_contra hm
  simp [weight, hm] at h

/-- Constancy of eligibility on fibers makes the weights constant there too. -/
theorem weight_eq
    (heligible : ∀ i j, key i = key j → (eligible i ↔ eligible j))
    {x y : V} (hkey : key x = key y) :
    weight key s eligible γ x = weight key s eligible γ y := by
  simp only [weight, fiber_eq key hkey, heligible x y hkey]

/-- Normalization by the fiber size cancels the repeated anchors. -/
theorem sum_div_card_fiber (a : ℝ) (x : V) :
    (∑ _y ∈ fiber key x, a / (fiber key x).card) = a := by
  have hc : ((fiber key x).card : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (fiber_card_pos key x))
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- An eligible mixed block has total anchor weight `γ`, and all other
blocks have total anchor weight zero. -/
theorem sum_weight_fiber
    (heligible : ∀ i j, key i = key j → (eligible i ↔ eligible j)) (i : V) :
    (∑ x ∈ fiber key i, weight key s eligible γ x) =
      if eligible i ∧ mixed s (fiber key i) then (γ : ℝ) else 0 := by
  calc
    _ = ∑ _x ∈ fiber key i, weight key s eligible γ i := by
      apply Finset.sum_congr rfl
      intro x hx
      exact weight_eq key s eligible γ heligible ((mem_fiber key i x).mp hx)
    _ = _ := by
      by_cases h : eligible i ∧ mixed s (fiber key i)
      · simp only [weight, if_pos h]
        exact sum_div_card_fiber key (γ : ℝ) i
      · simp [weight, h]

variable [DecidableEq V]

/-- Exact unsigned kernel: each retained equivalence class contributes `γ`. -/
theorem unsigned_kernel_eq
    (heligible : ∀ i j, key i = key j → (eligible i ↔ eligible j)) (i j : V) :
    (∑ x, weight key s eligible γ x * SignedLaminar.indicator (fiber key x) i *
      SignedLaminar.indicator (fiber key x) j) =
    (γ : ℝ) * (if eligible i ∧ key i = key j ∧ mixed s (fiber key i)
      then 1 else 0) := by
  by_cases hij : key i = key j
  · have hsum :
        (∑ x, weight key s eligible γ x * SignedLaminar.indicator (fiber key x) i *
          SignedLaminar.indicator (fiber key x) j) =
        ∑ x ∈ fiber key i, weight key s eligible γ x := by
      conv_rhs => rw [fiber, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxi : key x = key i
      · simp [SignedLaminar.indicator, hxi, hij]
      · simp [SignedLaminar.indicator, hxi, Ne.symm hxi]
    rw [hsum, sum_weight_fiber key s eligible γ heligible i]
    by_cases he : eligible i <;> by_cases hm : mixed s (fiber key i) <;>
      simp [he, hm, hij]
  · have hzero : ∀ x, weight key s eligible γ x *
        SignedLaminar.indicator (fiber key x) i *
        SignedLaminar.indicator (fiber key x) j = 0 := by
      intro x
      by_cases hix : key i = key x
      · have hjx : key j ≠ key x := fun h => hij (hix.trans h.symm)
        simp [SignedLaminar.indicator, hjx]
      · simp [SignedLaminar.indicator, hix]
    simp [hzero, hij]

/-- Exact signed kernel, retaining the mixedness condition. -/
theorem signed_kernel_eq
    (heligible : ∀ i j, key i = key j → (eligible i ↔ eligible j)) (i j : V) :
    (∑ x, weight key s eligible γ x * SignedLaminar.signedIndicator s (fiber key x) i *
      SignedLaminar.signedIndicator s (fiber key x) j) =
    (γ : ℝ) * (if eligible i ∧ key i = key j ∧ mixed s (fiber key i)
      then SignedLaminar.signVal (s i) * SignedLaminar.signVal (s j) else 0) := by
  calc
    _ = (∑ x, weight key s eligible γ x * SignedLaminar.indicator (fiber key x) i *
          SignedLaminar.indicator (fiber key x) j) *
        (SignedLaminar.signVal (s i) * SignedLaminar.signVal (s j)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      unfold SignedLaminar.signedIndicator
      ring
    _ = _ := by
      rw [unsigned_kernel_eq key s eligible γ heligible i j]
      by_cases h : eligible i ∧ key i = key j ∧ mixed s (fiber key i) <;> simp [h]

/-- Discarding one-sided blocks decreases the signed kernel: only positive
same-sign entries can be removed. -/
theorem signed_kernel_le
    (heligible : ∀ i j, key i = key j → (eligible i ↔ eligible j)) (i j : V) :
    (∑ x, weight key s eligible γ x * SignedLaminar.signedIndicator s (fiber key x) i *
      SignedLaminar.signedIndicator s (fiber key x) j) ≤
    (γ : ℝ) * (if eligible i ∧ key i = key j
      then SignedLaminar.signVal (s i) * SignedLaminar.signVal (s j) else 0) := by
  rw [signed_kernel_eq key s eligible γ heligible i j]
  by_cases he : eligible i
  · by_cases hij : key i = key j
    · by_cases hm : mixed s (fiber key i)
      · simp [he, hij, hm]
      · have hs : s i = s j := by
          by_contra hs
          exact hm (mixed_fiber_of_ne key s hij hs)
        simp [he, hij, hm, hs]
    · simp [he, hij]
  · simp [he]

/-- For opposite signs no same-fiber block can have been discarded, so the
signed upper bound is an equality. -/
theorem signed_kernel_eq_of_ne
    (heligible : ∀ i j, key i = key j → (eligible i ↔ eligible j))
    (i j : V) (hs : s i ≠ s j) :
    (∑ x, weight key s eligible γ x * SignedLaminar.signedIndicator s (fiber key x) i *
      SignedLaminar.signedIndicator s (fiber key x) j) =
    (γ : ℝ) * (if eligible i ∧ key i = key j
      then SignedLaminar.signVal (s i) * SignedLaminar.signVal (s j) else 0) := by
  rw [signed_kernel_eq key s eligible γ heligible i j]
  by_cases hij : key i = key j
  · simp [hij, mixed_fiber_of_ne key s hij hs]
  · simp [hij]

/-- The exact opposite-sign kernel, expressed as the raw `(U - K) / 2`. -/
theorem half_unsigned_sub_signed_eq
    (heligible : ∀ i j, key i = key j → (eligible i ↔ eligible j)) (i j : V) :
    ((∑ x, weight key s eligible γ x * SignedLaminar.indicator (fiber key x) i *
        SignedLaminar.indicator (fiber key x) j) -
      (∑ x, weight key s eligible γ x * SignedLaminar.signedIndicator s (fiber key x) i *
        SignedLaminar.signedIndicator s (fiber key x) j)) / 2 =
    (γ : ℝ) * (if eligible i ∧ key i = key j ∧ s i ≠ s j then 1 else 0) := by
  rw [unsigned_kernel_eq key s eligible γ heligible i j,
    signed_kernel_eq key s eligible γ heligible i j]
  by_cases hs : s i = s j
  · simp [hs]
  · by_cases he : eligible i
    · by_cases hij : key i = key j
      · have hm := mixed_fiber_of_ne key s hij hs
        have hprod : SignedLaminar.signVal (s i) * SignedLaminar.signVal (s j) = -1 := by
          cases hsi : s i <;> cases hsj : s j <;>
            norm_num [SignedLaminar.signVal, hsi, hsj] at *
        simp [he, hij, hs, hm, hprod]
      · simp [he, hij]
    · simp [he]

/-- Exact cancellation with the half-difference placed inside each summand.
This is the single-layer counterpart of `SignedLaminar.C`. -/
theorem cancellation_kernel_eq
    (heligible : ∀ i j, key i = key j → (eligible i ↔ eligible j)) (i j : V) :
    (∑ x, weight key s eligible γ x *
      ((SignedLaminar.indicator (fiber key x) i * SignedLaminar.indicator (fiber key x) j -
        SignedLaminar.signedIndicator s (fiber key x) i *
          SignedLaminar.signedIndicator s (fiber key x) j) / 2)) =
    (γ : ℝ) * (if eligible i ∧ key i = key j ∧ s i ≠ s j then 1 else 0) := by
  calc
    _ = ((∑ x, weight key s eligible γ x * SignedLaminar.indicator (fiber key x) i *
          SignedLaminar.indicator (fiber key x) j) -
        (∑ x, weight key s eligible γ x * SignedLaminar.signedIndicator s (fiber key x) i *
          SignedLaminar.signedIndicator s (fiber key x) j)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := half_unsigned_sub_signed_eq key s eligible γ heligible i j

end
end PartitionLayer

#print axioms PartitionLayer.weight_nonneg
#print axioms PartitionLayer.mixed_of_weight_pos
#print axioms PartitionLayer.fiber_eq_or_disjoint
#print axioms PartitionLayer.fiber_laminar_of_refinement
#print axioms PartitionLayer.sum_weight_fiber
#print axioms PartitionLayer.signed_kernel_le
#print axioms PartitionLayer.signed_kernel_eq_of_ne
#print axioms PartitionLayer.half_unsigned_sub_signed_eq
#print axioms PartitionLayer.cancellation_kernel_eq
