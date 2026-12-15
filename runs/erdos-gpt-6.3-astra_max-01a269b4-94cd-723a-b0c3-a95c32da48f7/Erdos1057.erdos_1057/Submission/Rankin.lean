import Mathlib

namespace Erdos1057

open Finset

/-- A Rankin bound for integers with a large squarefree divisor supported on `P`. -/
theorem rankin_count {Y X K : ℕ} (hY : 1 ≤ Y) (hK : 1 ≤ K) (P S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hW : (∑ p ∈ P, (p : ℝ) ^ (1 / (K : ℝ) - 1)) ≤ Real.log Y)
    (hS : ∀ z ∈ S, 0 < z ∧ z ≤ X ∧ ∃ d : ℕ, d ∣ z ∧ Y^(8*K) ≤ d ∧ Squarefree d ∧
      d.primeFactors ⊆ P) : S.card * Y^7 ≤ X := by
  let D (A : Finset ℕ) := ∏ p ∈ A, p
  let T := P.powerset.filter (fun A => Y ^ (8 * K) ≤ D A)
  let M (A : Finset ℕ) := (Ioc 0 X).filter (fun z => D A ∣ z)
  -- Each witness contributes to the set of multiples indexed by its prime factors.
  have hcover : S ⊆ T.biUnion M := by
    intro z hz
    obtain ⟨hz0, hzX, d, hd, hdY, hsq, hsub⟩ := hS z hz
    have heq : D d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hsq
    refine mem_biUnion.mpr ⟨d.primeFactors, ?_, ?_⟩
    · simp only [T, mem_filter, mem_powerset, heq]
      exact ⟨hsub, hdY⟩
    · simp only [M, mem_filter, mem_Ioc, heq]
      exact ⟨⟨hz0, hzX⟩, hd⟩
  have hcount : S.card ≤ ∑ A ∈ T, X / D A := by
    calc
      _ ≤ ∑ A ∈ T, (M A).card := (card_le_card hcover).trans card_biUnion_le
      _ = _ := sum_congr rfl fun A _ => Nat.Ioc_filter_dvd_card_eq_div X (D A)
  let w (p : ℕ) := (p : ℝ) ^ (1 / (K : ℝ) - 1)
  have hw (p : ℕ) : 0 ≤ w p := Real.rpow_nonneg (Nat.cast_nonneg p) _
  -- The unrestricted sum of subset weights factors into an Euler product.
  have hsum : (∑ A ∈ T, ∏ p ∈ A, w p) ≤ (Y : ℝ) := by
    calc
      _ ≤ ∑ A ∈ P.powerset, ∏ p ∈ A, w p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ =>
          prod_nonneg fun p _ => hw p
      _ = ∏ p ∈ P, (1 + w p) := (prod_one_add P).symm
      _ ≤ Real.exp (∑ p ∈ P, w p) := Real.prod_one_add_le_exp_sum P hw
      _ ≤ Real.exp (Real.log Y) := Real.exp_le_exp.mpr hW
      _ = Y := Real.exp_log (Nat.cast_pos.mpr hY)
  -- For an eligible product d, the weight d^(1/K - 1) absorbs Y^8 / d.
  have hterm (A : Finset ℕ) (hA : A ∈ T) :
      ((X / D A : ℕ) : ℝ) * (Y : ℝ)^8 ≤ (X : ℝ) * ∏ p ∈ A, w p := by
    obtain ⟨hsub, hlarge⟩ := mem_filter.mp hA
    have hd : 0 < (D A : ℝ) := Nat.cast_pos.mpr (show 0 < ∏ p ∈ A, p from
      prod_pos fun p hp => (hP p (mem_powerset.mp hsub hp)).pos)
    have hroot : (Y : ℝ)^8 ≤ (D A : ℝ) ^ (1 / (K : ℝ)) := by
      rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) hd.le (Nat.cast_pos.mpr hK),
        Real.rpow_natCast, ← pow_mul]
      exact_mod_cast hlarge
    have hprod : (∏ p ∈ A, w p) = (D A : ℝ) ^ (1 / (K : ℝ) - 1) := by
      dsimp only [w, D]
      rw [Nat.cast_prod]
      exact Real.finsetProd_rpow A (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p) _
    have hdiv : ((X / D A : ℕ) : ℝ) * (D A : ℝ) ≤ X := by
      exact_mod_cast Nat.div_mul_le_self X (D A)
    rw [hprod, Real.rpow_sub_one hd.ne', ← mul_div_assoc, le_div_iff₀ hd, mul_right_comm]
    exact mul_le_mul hdiv hroot (by positivity) (by positivity)
  have htotal : (S.card : ℝ) * (Y : ℝ)^8 ≤ (X : ℝ) * Y := by
    calc
      _ ≤ (↑(∑ A ∈ T, X / D A) : ℝ) * (Y : ℝ)^8 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) (by positivity)
      _ ≤ (X : ℝ) * (∑ A ∈ T, ∏ p ∈ A, w p) := by
        rw [Nat.cast_sum, sum_mul, mul_sum]
        exact sum_le_sum hterm
      _ ≤ (X : ℝ) * Y := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg X)
  apply Nat.le_of_mul_le_mul_right _ hY
  rw [mul_assoc, ← pow_succ]
  exact_mod_cast htotal

end Erdos1057
