import Submission.Kernel

/-! # A large-height anchor in a finite set of positive integers -/

namespace Erdos126

private theorem height_comm (x y : ℕ) : height x y = height y x := by
  unfold height
  rw [Nat.gcd_comm y x, max_comm]

private theorem height_scale {k : ℕ} (hk : 0 < k) (x y : ℕ) :
    height (k * x) (k * y) = height x y := by
  simp only [height, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hk]

/-- Multiply the two reduced ratios. Reducing their product can only decrease
its numerator and denominator. -/
private theorem height_triangle (x y z : ℕ) (hy : 0 < y) :
    height x z ≤ height x y * height y z := by
  have clear {a b c d : ℕ} (ha : c ∣ a) (hb : d ∣ b) :
      (c * d) * (a / c * (b / d)) = a * b := by
    rw [mul_mul_mul_comm, Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]
  have hd : 0 < x.gcd y * y.gcd z :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_right x hy) (Nat.gcd_pos_of_pos_left z hy)
  calc
    height x z = height (x * y) (y * z) := by rw [mul_comm x y, height_scale hy]
    _ = height (x / x.gcd y * (y / y.gcd z)) (y / x.gcd y * (z / y.gcd z)) := by
      symm
      rw [← height_scale hd, clear (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_left y z),
        clear (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_right y z)]
    _ ≤ height x y * height y z :=
      max_le ((Nat.div_le_self ..).trans (Nat.mul_le_mul (le_max_left ..) (le_max_left ..)))
        ((Nat.div_le_self ..).trans (Nat.mul_le_mul (le_max_right ..) (le_max_right ..)))

/-- The two coordinates of the reduced ratio to a fixed positive `u` determine `x`. -/
private theorem card_le_of_height_lt (T : Finset ℕ) {u n : ℕ} (hu : 0 < u)
    (h : ∀ x ∈ T, height x u < n) : T.card ≤ n * n := by
  let f (x : ℕ) := (x / x.gcd u, u / x.gcd u)
  have hinv : Function.LeftInverse (fun p : ℕ × ℕ => p.1 * (u / p.2)) f := by
    intro x
    dsimp only [f]
    rw [Nat.div_div_self (Nat.gcd_dvd_right x u) hu.ne', Nat.div_mul_cancel (Nat.gcd_dvd_left x u)]
  calc
    T.card ≤ ((Finset.range n).product (Finset.range n)).card := by
      refine Finset.card_le_card_of_injOn f ?_ hinv.injective.injOn
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := max_lt_iff.mp (h x hx)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx₁, Finset.mem_range.mpr hx₂⟩
    _ = _ := by simp

theorem large_height_anchor (T : Finset ℕ) (hT : ∀ x ∈ T, 0 < x) (hc : 256 < T.card) :
    ∃ (H a : ℕ) (B : Finset ℕ), 16 ≤ H ∧ a ∈ T ∧ B ⊆ T ∧ T.card ≤ 2 * B.card ∧
      (∀ x ∈ T, ∀ y ∈ T, height x y ≤ H) ∧ (∀ b ∈ B, a ≠ b ∧ H ≤ (height a b)^2) := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := (T.product T).exists_max_image
    (fun p => height p.1 p.2) (hne.product hne)
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  let H := height u v
  have hH : ∀ x ∈ T, ∀ y ∈ T, height x y ≤ H := fun x hx y hy =>
    hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  have h16 : 16 ≤ H := by
    by_contra! hsmall
    exact hc.not_ge (card_le_of_height_lt T (hT u hu) (fun x hx => (hH x hx u hu).trans_lt hsmall))

  -- Each element is far from at least one endpoint of the maximizing pair.
  let far (a : ℕ) := T.filter (fun b => H ≤ (height a b)^2)
  have hcover : T ⊆ far u ∪ far v := by
    intro b hb
    have hprod : H ≤ height u b * height v b := by
      rw [height_comm v b]
      exact height_triangle u b v (hT b hb)
    simp only [far, Finset.mem_union, Finset.mem_filter, hb, true_and, pow_two]
    rcases le_total (height u b) (height v b) with h | h
    · exact Or.inr (hprod.trans (Nat.mul_le_mul_right _ h))
    · exact Or.inl (hprod.trans (Nat.mul_le_mul_left _ h))
  have hsum : T.card ≤ (far u).card + (far v).card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  obtain ⟨a, ha, hcard⟩ : ∃ a ∈ T, T.card ≤ 2 * (far a).card := by
    rcases le_total (far u).card (far v).card with h | h
    · exact ⟨v, hv, by omega⟩
    · exact ⟨u, hu, by omega⟩
  refine ⟨H, a, far a, h16, ha, Finset.filter_subset _ _, hcard, hH, ?_⟩
  intro b hb
  have hfar : H ≤ (height a b)^2 := (Finset.mem_filter.mp hb).2
  refine ⟨?_, hfar⟩
  intro heq
  subst b
  have hself : height a a = 1 := by simp [height, Nat.div_self (hT a ha)]
  rw [hself, one_pow] at hfar
  omega

end Erdos126
