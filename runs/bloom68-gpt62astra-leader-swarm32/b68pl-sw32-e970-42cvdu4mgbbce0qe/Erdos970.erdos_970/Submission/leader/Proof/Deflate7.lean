import Submission.Proof.Deep18
import Submission.Proof.LocalKernel22

/-!
# Deflating multiples in a signed sifted interval

Multiplication by `m > 0` maps the integer interval with endpoints
`⌈a / m⌉` and `⌈(a + Y) / m⌉` bijectively onto the multiples of `m` in
`[a, a + Y)`. When `m` is coprime to each sieve modulus, this map preserves
and reflects the forbidden zero classes.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Deep7

open Finset Brun18.Deep

/-- Exact deflation for any finite set of moduli coprime to `m`. -/
theorem deflate_finset (a : ℤ) (Y m : ℕ) (P : Finset ℕ) (hm : 0 < m)
    (hcop : ∀ p ∈ P, m.Coprime p) :
    ∃ (k : ℤ) (H : ℕ),
      ((avoid a Y P (fun _ ↦ 0)).filter (fun x : ℤ ↦ (m : ℤ) ∣ x)).card =
        (avoid k H P (fun _ ↦ 0)).card ∧ |(H : ℝ) - (Y : ℝ) / m| ≤ 1 := by
  let u : ℚ := (a : ℚ) / m
  let v : ℚ := ((a : ℚ) + Y) / m
  have huv : u ≤ v := div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (Nat.cast_nonneg Y)) (Nat.cast_nonneg m)
  let H := (⌈v⌉ - ⌈u⌉).toNat
  have hHz : (H : ℤ) = ⌈v⌉ - ⌈u⌉ := Int.toNat_of_nonneg (sub_nonneg.mpr (Int.ceil_mono huv))
  have hend : ⌈u⌉ + (H : ℤ) = ⌈v⌉ := by rw [hHz]; abel
  refine ⟨⌈u⌉, H, ?_, ?_⟩
  · unfold avoid
    rw [filter_comm, Int.Ico_filter_dvd_eq _ _ (r := (m : ℤ)) (by exact_mod_cast hm),
      filter_map, card_map, hend]
    simp only [Int.cast_add, Int.cast_natCast]
    apply congrArg Finset.card
    apply filter_congr
    intro y _
    change (∀ p ∈ P, ¬ y * (m : ℤ) ≡ 0 [ZMOD p]) ↔ (∀ p ∈ P, ¬ y ≡ 0 [ZMOD p])
    apply forall₂_congr
    intro p hp
    simp only [Int.modEq_zero_iff_dvd]
    exact not_congr ⟨(hcop p hp).symm.isCoprime.dvd_of_dvd_mul_right, fun h ↦ dvd_mul_of_dvd_left h _⟩
  · have hHQ : (H : ℚ) = (⌈v⌉ : ℚ) - (⌈u⌉ : ℚ) := by exact_mod_cast hHz
    have hlen : (Y : ℚ) / m = v - u := by simp [v, u, add_div]
    have hQ : |(H : ℚ) - (Y : ℚ) / m| ≤ 1 := by
      rw [hHQ, hlen, abs_le]
      constructor <;> linarith only [Int.le_ceil u, Int.ceil_lt_add_one u,
        Int.le_ceil v, Int.ceil_lt_add_one v]
    simpa using (Rat.cast_le (K := ℝ)).mpr hQ

/-- Deflate the genuine zero-phase sieve for all primes up to `b`. -/
theorem deflate (a : ℤ) (Y m b : ℕ) (hm : 0 < m)
    (hcop : ∀ p ∈ b.primesLE, m.Coprime p) :
    ∃ (k : ℤ) (H : ℕ),
      ((avoid a Y b.primesLE (fun _ ↦ 0)).filter (fun x : ℤ ↦ (m : ℤ) ∣ x)).card =
        (avoid k H b.primesLE (fun _ ↦ 0)).card ∧ |(H : ℝ) - (Y : ℝ) / m| ≤ 1 :=
  deflate_finset a Y m b.primesLE hm hcop

end Erdos970.Deep7
