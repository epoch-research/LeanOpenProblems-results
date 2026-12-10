import FormalConjecturesUtil

/-! # Extracting a deep prime power from a large reduced height -/

namespace Erdos126

/-- Removing the common part with `2*x` costs at most a factor of two
relative to removing the common part of `x` and `y`. -/
private theorem deep_ratio_le (x y : ℕ) (hx : 0 < x) :
    (x+y) / x.gcd y ≤ 2 * ((x+y) / (x+y).gcd (2*x)) := by
  let d := (x+y).gcd (2*x)
  let U := (x+y) / d
  have hdvd : d ∣ 2 * x.gcd y := calc
    d ∣ (2 * (x+y)).gcd (2*x) := Nat.gcd_dvd_gcd_mul_left_left (x+y) (2*x) 2
    _ = 2 * x.gcd y := by rw [Nat.gcd_mul_left, Nat.gcd_self_add_left, Nat.gcd_comm y x]
  have hd : d ≤ 2 * x.gcd y :=
    Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left y hx)) hdvd
  apply Nat.div_le_of_le_mul
  calc
    x+y = d * U := (Nat.mul_div_cancel' (Nat.gcd_dvd_left (x+y) (2*x))).symm
    _ ≤ (2 * x.gcd y) * U := Nat.mul_le_mul_right U hd
    _ = x.gcd y * (2 * U) := by ac_rfl

/-- The largest prime-power component controls the product of all components. -/
private theorem deep_large_component (U : ℕ) (hU : 1 < U) :
    ∃ p ∈ U.primeFactors, U ≤ (p ^ U.factorization p) ^ U.primeFactors.card := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image U.primeFactors
    (fun q => q ^ U.factorization q) (Nat.nonempty_primeFactors.mpr hU)
  refine ⟨p, hp, ?_⟩
  calc
    U = ∏ q ∈ U.primeFactors, q ^ U.factorization q :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ ≤ ∏ _q ∈ U.primeFactors, p ^ U.factorization p := Finset.prod_le_prod' hmax
    _ = _ := by simp

/-- A large reduced height forces a prime power dividing `x+y` whose
exponent exceeds that of the same prime in `2*x`. -/
theorem exists_deep (S : Finset ℕ) (x y H : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hH : 16 ≤ H) (hfar : H ≤ ((x+y) / Nat.gcd x y)^2)
    (hsupp : (x+y).primeFactors ⊆ S) :
    ∃ p ∈ S, ∃ h : ℕ, 0 < h ∧ H ≤ p ^ (4*S.card*h) ∧
      p^((2*x).factorization p + h) ∣ x+y := by
  let R := (x+y) / x.gcd y
  let U := (x+y) / (x+y).gcd (2*x)
  have hRU : R ≤ 2 * U := deep_ratio_le x y hx
  have hR : 4 ≤ R := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hH.trans hfar)
  have hU : 1 < U := by omega
  have hRU₂ : R ≤ U ^ 2 := by
    rw [pow_two]
    exact hRU.trans (Nat.mul_le_mul_right U hU)
  have hHU : H ≤ U ^ 4 := calc
    H ≤ R ^ 2 := hfar
    _ ≤ (U ^ 2) ^ 2 := Nat.pow_le_pow_left hRU₂ 2
    _ = U ^ 4 := by rw [← pow_mul]

  have hxy : x+y ≠ 0 := (Nat.add_pos_right x hy).ne'
  have hUS : U.primeFactors ⊆ S :=
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (x+y) (2*x))) hxy).trans hsupp
  obtain ⟨p, hp, hbound⟩ := deep_large_component U hU
  have hprime := Nat.prime_of_mem_primeFactors hp
  let h := U.factorization p
  have hh : 0 < h := hprime.factorization_pos_of_dvd (by omega : U ≠ 0)
    (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨p, hUS hp, h, hh, ?_, ?_⟩
  · have hboundS : U ≤ (p ^ h) ^ S.card := hbound.trans
      (Nat.pow_le_pow_right (pow_pos hprime.pos h) (Finset.card_le_card hUS))
    calc
      H ≤ U ^ 4 := hHU
      _ ≤ ((p ^ h) ^ S.card) ^ 4 := Nat.pow_le_pow_left hboundS 4
      _ = p ^ (4*S.card*h) := by rw [← pow_mul, ← pow_mul]; ac_rfl
  · apply (hprime.pow_dvd_iff_le_factorization hxy).2
    have hval : h = (x+y).factorization p -
        min ((x+y).factorization p) ((2*x).factorization p) := by
      dsimp only [h, U]
      rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
        Nat.factorization_gcd hxy (by omega : 2*x ≠ 0), Finsupp.tsub_apply,
        Finsupp.inf_apply]
    omega

end Erdos126
