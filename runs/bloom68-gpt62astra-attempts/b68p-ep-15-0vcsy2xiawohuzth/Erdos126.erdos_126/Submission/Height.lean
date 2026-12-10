import Submission.Common

/-! A pair of maximal height supplies two anchors for a large set of positive integers. -/

namespace Erdos126Aux

private def reducedPair (a x : ℕ) : ℕ × ℕ := (a / a.gcd x, x / a.gcd x)

private theorem reducedPair_le (a x : ℕ) :
    (reducedPair a x).1 ≤ ht a x ∧ (reducedPair a x).2 ≤ ht a x :=
  ⟨Nat.div_le_div_right (le_max_left a x), Nat.div_le_div_right (le_max_right a x)⟩

private theorem reducedPair_injective {a : ℕ} (ha : 0 < a) :
    Function.Injective (reducedPair a) := by
  -- The first coordinate recovers the gcd, hence the second recovers x.
  apply Function.LeftInverse.injective (g := fun p : ℕ × ℕ => p.2 * (a / p.1))
  intro x
  change x / a.gcd x * (a / (a / a.gcd x)) = x
  rw [Nat.div_div_self (Nat.gcd_dvd_left a x) ha.ne', Nat.div_mul_cancel (Nat.gcd_dvd_right a x)]

private theorem ht_scale (a b : ℕ) {d : ℕ} (hd : 0 < d) : ht (a * d) (b * d) = ht a b := by
  simp only [ht, Nat.mul_max_mul_right, Nat.gcd_mul_right, Nat.mul_div_mul_right _ _ hd]

private theorem ht_triangle (a b : ℕ) {x : ℕ} (hx : 0 < x) : ht a b ≤ ht a x * ht b x := by
  -- Multiplying the reduced ratios a/x and x/b gives the representative u/v for a/b.
  let u := (reducedPair a x).1 * (reducedPair b x).2
  let v := (reducedPair a x).2 * (reducedPair b x).1
  let d := a.gcd x * b.gcd x
  have hd : 0 < d := Nat.mul_pos (Nat.gcd_pos_of_pos_right a hx) (Nat.gcd_pos_of_pos_right b hx)
  have hu : u * d = a * x := by
    dsimp [u, d, reducedPair]
    rw [mul_mul_mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left a x),
      Nat.div_mul_cancel (Nat.gcd_dvd_right b x)]
  have hv : v * d = b * x := by
    dsimp [v, d, reducedPair]
    rw [mul_mul_mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right a x),
      Nat.div_mul_cancel (Nat.gcd_dvd_left b x), mul_comm]
  calc
    ht a b = ht (a * x) (b * x) := (ht_scale a b hx).symm
    _ = ht u v := by rw [← hu, ← hv, ht_scale u v hd]
    _ ≤ max u v := Nat.div_le_self _ _
    _ ≤ ht a x * ht b x := max_le
      (Nat.mul_le_mul (reducedPair_le a x).1 (reducedPair_le b x).2)
      (Nat.mul_le_mul (reducedPair_le a x).2 (reducedPair_le b x).1)

/-- A height-maximizing pair in a large set has height at least 16, and every element
is far in height from at least one of the two anchors. -/
theorem height_anchors {A : Finset ℕ} (hpos : ∀ x ∈ A, 0 < x) (hcard : 256 < A.card) :
    ∃ H : ℕ, 16 ≤ H ∧ (∀ x ∈ A, ∀ y ∈ A, ht x y ≤ H) ∧
      ∃ a ∈ A, ∃ b ∈ A, ∀ x ∈ A,
        (x ≠ a ∧ H ≤ (ht a x)^2) ∨ (x ≠ b ∧ H ≤ (ht b x)^2) := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := (A.product A).exists_max_image
    (fun p => ht p.1 p.2) (hA.product hA)
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  have hbound (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) : ht x y ≤ ht a b :=
    hmax (x, y) (Finset.mk_mem_product hx hy)
  have h16 : 16 ≤ ht a b := by
    by_contra! hs
    have hc : A.card ≤ ((Finset.range 16).product (Finset.range 16)).card := by
      apply Finset.card_le_card_of_injOn (reducedPair a) _ (reducedPair_injective (hpos a ha)).injOn
      intro x hx
      have hlt := (hbound a ha x hx).trans_lt hs
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((reducedPair_le a x).1.trans_lt hlt),
        Finset.mem_range.mpr ((reducedPair_le a x).2.trans_lt hlt)⟩
    exact hcard.not_ge (by simpa using hc)
  refine ⟨ht a b, h16, hbound, a, ha, b, hb, ?_⟩
  intro x hx
  have far {c : ℕ} (hc : c ∈ A) (hsq : ht a b ≤ (ht c x)^2) :
      x ≠ c ∧ ht a b ≤ (ht c x)^2 := by
    refine ⟨fun h => ?_, hsq⟩
    simpa [h, ht, Nat.div_self (hpos c hc)] using h16.trans hsq
  have hprod := ht_triangle a b (hpos x hx)
  rcases le_total (ht a x) (ht b x) with h | h
  · exact Or.inr (far hb (by simpa only [pow_two] using hprod.trans (Nat.mul_le_mul_right _ h)))
  · exact Or.inl (far ha (by simpa only [pow_two] using hprod.trans (Nat.mul_le_mul_left _ h)))

end Erdos126Aux
