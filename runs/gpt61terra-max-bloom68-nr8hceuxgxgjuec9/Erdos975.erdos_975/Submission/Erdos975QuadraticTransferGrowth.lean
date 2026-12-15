import Submission.Erdos975Diagnostic
import Mathlib

/-!
# Quadratic growth for the conditional hyperbola argument

An eventually positive integral quadratic is comparable to the square of its
argument.  The estimates below are formulated using natural square roots and
include a uniform upper bound valid on the finite initial segment as well.
-/

open Polynomial Filter Finset Topology

namespace Erdos975QuadraticTransferGrowth

/-- The natural value actually occurring in the specification. -/
def value (f : ℤ[X]) (n : ℕ) : ℕ := (f.eval (n : ℤ)).toNat

/-- The normalized values of an integral quadratic tend to its leading
coefficient, and eventual positivity forces that coefficient to be positive. -/
theorem quadratic_value_ratio (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    0 < f.leadingCoeff ∧
      Tendsto (fun n : ℕ ↦ ((f.eval (n : ℤ) : ℤ) : ℝ) / (n : ℝ)^2)
        atTop (𝓝 (f.leadingCoeff : ℝ)) := by
  let P : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hPdeg : P.natDegree = 2 := by
    dsimp [P]
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hPne : P ≠ 0 := by
    intro h
    simp [h] at hPdeg
  have hdeq : P.degree = (X^2 : ℝ[X]).degree := by
    rw [Polynomial.degree_eq_natDegree hPne, hPdeg]
    simp
  have hlead : P.leadingCoeff = (f.leadingCoeff : ℝ) := by
    dsimp [P]
    exact Polynomial.leadingCoeff_map_of_injective Int.cast_injective f
  have heval (n : ℕ) : P.eval (n : ℝ) = ((f.eval (n : ℤ) : ℤ) : ℝ) := by
    dsimp [P]
    have h := Polynomial.eval_map_apply (p := f) (Int.castRingHom ℝ) (n : ℤ)
    change (f.map (Int.castRingHom ℝ)).eval (((n : ℤ) : ℝ)) =
      ((f.eval (n : ℤ) : ℤ) : ℝ) at h
    simpa only [Int.cast_natCast] using h
  have hreal := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq
    P (X^2 : ℝ[X]) hdeq
  have hratio : Tendsto (fun n : ℕ ↦ ((f.eval (n : ℤ) : ℤ) : ℝ) / (n : ℝ)^2)
      atTop (𝓝 (f.leadingCoeff : ℝ)) := by
    have hnat := hreal.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, eval_pow, eval_X, leadingCoeff_X_pow, div_one,
      hlead, heval] using hnat
  have hnonneg : 0 ≤ (f.leadingCoeff : ℝ) := by
    apply ge_of_tendsto hratio
    filter_upwards [hpos.natCast_atTop] with n hn
    have hnR : 0 ≤ ((f.eval (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ f.eval (n : ℤ) by omega)
    exact div_nonneg hnR (sq_nonneg (n : ℝ))
  have hfne : f ≠ 0 := by
    intro hf
    simp [hf] at hdeg
  have hleadne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfne
  have hleadRne : (f.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast hleadne
  have hleadRpos : 0 < (f.leadingCoeff : ℝ) := lt_of_le_of_ne hnonneg (Ne.symm hleadRne)
  exact ⟨by exact_mod_cast hleadRpos, hratio⟩

/-- The value is bounded between two constant multiples of `n²`, eventually. -/
theorem quadratic_value_bounds (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      0 < value f n ∧ n * n ≤ 2 * value f n ∧ value f n ≤ B * (n * n) := by
  obtain ⟨hlead, hratio⟩ := quadratic_value_ratio f hdeg hpos
  have hlead1 : (1 : ℝ) ≤ (f.leadingCoeff : ℝ) := by
    have hi : (1 : ℤ) ≤ f.leadingCoeff := by omega
    exact_mod_cast hi
  obtain ⟨B, hB⟩ := exists_nat_gt ((f.leadingCoeff : ℝ) + 1)
  have hBpos : 0 < B := by
    have : (0 : ℝ) < B := by linarith
    exact_mod_cast this
  refine ⟨B, hBpos, ?_⟩
  have hlo := hratio.eventually_const_le (show (1 / 2 : ℝ) < (f.leadingCoeff : ℝ) by linarith)
  have hhi := hratio.eventually_le_const (show (f.leadingCoeff : ℝ) < (B : ℝ) by linarith)
  filter_upwards [hlo, hhi, hpos.natCast_atTop, eventually_ge_atTop (1 : ℕ)] with n hnlo hnhi hnpos hn1
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hsqp : 0 < (n : ℝ)^2 := sq_pos_of_pos hnR
  have hVcast : (value f n : ℝ) = ((f.eval (n : ℤ) : ℤ) : ℝ) := by
    have hi : ((value f n : ℕ) : ℤ) = f.eval (n : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    exact_mod_cast hi
  have hVpos : 0 < value f n := by
    have hi : (0 : ℤ) < (value f n : ℤ) := by
      dsimp [value]
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ f.eval (n : ℤ))]
      omega
    exact_mod_cast hi
  refine ⟨hVpos, ?_, ?_⟩
  · have hr : (n : ℝ) * n ≤ 2 * (value f n : ℝ) := by
      have hh := (le_div_iff₀ hsqp).mp hnlo
      rw [← hVcast] at hh
      nlinarith
    exact_mod_cast hr
  · have hr : (value f n : ℝ) ≤ (B : ℝ) * ((n : ℝ) * n) := by
      have hh := (div_le_iff₀ hsqp).mp hnhi
      rw [← hVcast] at hh
      nlinarith
    exact_mod_cast hr

/-- Square-root comparison, with an unrestricted finite prefix in the upper
bound and a tail threshold in the lower bound. -/
theorem quadratic_sqrt_bounds (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∃ K T : ℕ, 0 < K ∧
      (∀ n : ℕ, 0 < n → Nat.sqrt (value f n) ≤ K * n) ∧
      (∀ n : ℕ, T ≤ n → 0 < value f n ∧
        n ≤ 2 * (Nat.sqrt (value f n) + 1)) := by
  obtain ⟨B, hB, htail⟩ := quadratic_value_bounds f hdeg hpos
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp htail
  let K := B + (∑ i ∈ range T, Nat.sqrt (value f i)) + 1
  have hBK : B ≤ K := by dsimp [K]; omega
  have hK : 0 < K := by omega
  refine ⟨K, T, hK, ?_, ?_⟩
  · intro n hn
    by_cases ht : T ≤ n
    · obtain ⟨_, _, hupper⟩ := hT n ht
      have hBB : B ≤ B * B := by nlinarith
      have hb : B * (n * n) ≤ (B * n) * (B * n) := by
        calc
          _ ≤ (B * B) * (n * n) := Nat.mul_le_mul_right _ hBB
          _ = _ := by ring
      have hs : Nat.sqrt (value f n) * Nat.sqrt (value f n) ≤ (B * n) * (B * n) :=
        (Nat.sqrt_le _).trans (hupper.trans hb)
      calc
        Nat.sqrt (value f n) ≤ B * n := Nat.mul_self_le_mul_self_iff.mp hs
        _ ≤ K * n := Nat.mul_le_mul_right n hBK
    · have hnt : n ∈ range T := mem_range.mpr (by omega)
      have hs : Nat.sqrt (value f n) ≤ ∑ i ∈ range T, Nat.sqrt (value f i) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ Nat.sqrt (value f i)) (fun _ _ ↦ Nat.zero_le _) hnt
      have hsK : Nat.sqrt (value f n) ≤ K := by dsimp [K]; omega
      calc
        Nat.sqrt (value f n) ≤ K := hsK
        _ = K * 1 := by simp
        _ ≤ K * n := Nat.mul_le_mul_left K hn
  · intro n hn
    obtain ⟨hp, hlo, _⟩ := hT n hn
    refine ⟨hp, ?_⟩
    have hs := Nat.lt_succ_sqrt (value f n)
    have hh : n * n < (2 * (Nat.sqrt (value f n) + 1)) *
        (2 * (Nat.sqrt (value f n) + 1)) := by
      simp only [Nat.succ_eq_add_one] at hs
      nlinarith
    exact (Nat.mul_self_lt_mul_self_iff.mp hh).le

#print axioms quadratic_value_ratio
#print axioms quadratic_value_bounds
#print axioms quadratic_sqrt_bounds

end Erdos975QuadraticTransferGrowth
