import Submission.Basic

namespace Erdos126Aux

/-- Composing the two ratios through `z` bounds the height of the endpoint ratio. -/
private lemma primSum_triangle {x y z : ℕ} (hx : 0 < x) (hz : 0 < z) :
    primSum x y ≤ primSum x z * primSum y z := by
  -- The common divisor for the two factors divides both `x * z` and `y * z`.
  have hd : x.gcd z * y.gcd z ∣ x.gcd y * z := by
    rw [← Nat.gcd_mul_right x z y]
    apply Nat.dvd_gcd
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left x z) (Nat.gcd_dvd_right y z)
    · rw [mul_comm y z]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_right x z) (Nat.gcd_dvd_left y z)
  have hden := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left y hx) hz) hd
  calc
    primSum x y = ((x + y) * z) / (x.gcd y * z) := (Nat.mul_div_mul_right _ _ hz).symm
    _ ≤ ((x + y) * z) / (x.gcd z * y.gcd z) := Nat.div_le_div_left hden
      (Nat.mul_pos (Nat.gcd_pos_of_pos_right x hz) (Nat.gcd_pos_of_pos_right y hz))
    _ ≤ ((x + z) * (y + z)) / (x.gcd z * y.gcd z) := by
      apply Nat.div_le_div_right
      simp only [add_mul, mul_add, mul_comm z y]
      omega
    _ = primSum x z * primSum y z := Nat.mul_div_mul_comm
      (Nat.dvd_add (Nat.gcd_dvd_left x z) (Nat.gcd_dvd_right x z))
      (Nat.dvd_add (Nat.gcd_dvd_left y z) (Nat.gcd_dvd_right y z))

/-- A positive anchor distinguishes points by the two terms of their reduced ratios. -/
private lemma card_le_of_small_heights (A : Finset ℕ) {a : ℕ} (ha : 0 < a)
    (hsmall : ∀ z ∈ A, primSum a z < 16) : A.card ≤ 256 := by
  let f (z : ℕ) := (a / a.gcd z, z / a.gcd z)
  have hf : Function.Injective f := by
    intro x y h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hg : a.gcd x = a.gcd y := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.div_gcd_pos_of_pos_left x ha)
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a x), h₁, Nat.div_mul_cancel (Nat.gcd_dvd_left a y)]
    calc
      x = x / a.gcd x * a.gcd x := (Nat.div_mul_cancel (Nat.gcd_dvd_right a x)).symm
      _ = y := by rw [h₂, hg, Nat.div_mul_cancel (Nat.gcd_dvd_right a y)]
  calc
    A.card ≤ (Finset.range 16 ×ˢ Finset.range 16).card := by
      refine Finset.card_le_card_of_injOn f ?_ hf.injOn
      intro z hz
      have h := hsmall z hz
      rw [primSum, Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a z)] at h
      simp only [f, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      exact ⟨(Nat.le_add_right _ _).trans_lt h, (Nat.le_add_left _ _).trans_lt h⟩
    _ = 256 := by simp

/-- A diameter endpoint has at least half the set at squared height at least the diameter,
unless the set already satisfies the absolute cardinality bound. -/
theorem height_choice (A : Finset ℕ) (ha : ∀ x ∈ A, 0 < x) :
    A.card ≤ 256 ∨ ∃ (Q a : ℕ) (X : Finset ℕ), 16 ≤ Q ∧ a ∈ A ∧ X ⊆ A ∧
      A.card ≤ 2 * X.card ∧ (∀ x ∈ A, ∀ y ∈ A, primSum x y ≤ Q) ∧
      (∀ z ∈ X, z ≠ a ∧ Q ≤ (primSum a z) ^ 2) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact Or.inl (by decide)
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := (A ×ˢ A).exists_max_image
    (fun p => primSum p.1 p.2) (hA.product hA)
  obtain ⟨haA, hbA⟩ := Finset.mem_product.mp hab
  let Q := primSum a b
  have hbound (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) : primSum x y ≤ Q :=
    hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  rcases lt_or_ge Q 16 with hsmall | hlarge
  · exact Or.inl (card_le_of_small_heights A (ha a haA) fun z hz =>
      (hbound a haA z hz).trans_lt hsmall)
  right
  let far (c : ℕ) := A.filter fun z => Q ≤ (primSum c z) ^ 2
  have hcover : A ⊆ far a ∪ far b := by
    intro z hz
    have htri := primSum_triangle (y := b) (ha a haA) (ha z hz)
    simp only [far, Finset.mem_union, Finset.mem_filter, hz, true_and, pow_two]
    rcases le_total (primSum a z) (primSum b z) with h | h
    · exact Or.inr (htri.trans (Nat.mul_le_mul_right _ h))
    · exact Or.inl (htri.trans (Nat.mul_le_mul_left _ h))
  have hsum := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  obtain ⟨c, hc, hcard⟩ : ∃ c ∈ A, A.card ≤ 2 * (far c).card := by
    rcases le_total (far a).card (far b).card with h | h
    · exact ⟨b, hbA, by omega⟩
    · exact ⟨a, haA, by omega⟩
  refine ⟨Q, c, far c, hlarge, hc, Finset.filter_subset _ _, hcard, hbound, ?_⟩
  intro z hz
  have h : Q ≤ (primSum c z) ^ 2 := (Finset.mem_filter.mp hz).2
  refine ⟨?_, h⟩
  intro heq
  have hself : primSum c c = 2 := by
    rw [primSum, Nat.gcd_self, ← two_mul, Nat.mul_div_cancel _ (ha c hc)]
  rw [heq, hself] at h
  omega

end Erdos126Aux
