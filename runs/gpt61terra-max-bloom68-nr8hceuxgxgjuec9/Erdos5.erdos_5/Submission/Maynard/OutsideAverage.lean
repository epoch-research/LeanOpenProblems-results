import Submission.Maynard.OutsiderDivisors
import Submission.Maynard.ReducedCounting

/-!
# Averaging outside-shift distance factors on a reduced wheel

This is a finite, uniform estimate.  The large-prime divisor expansion is
averaged over reduced wheel classes using CRT, retaining the factor
`φ(W)/W` in the main term.  The only boundary contribution is a finite
harmonic divisor sum multiplied by `φ(W)`.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega

namespace Maynard.OutsideAverage

open GPY.SingularCollision GPY.CollisionPowers GPY.CollisionDivisors
open GPY.DivisorHarmonic GPY.DivisorSquareTail
open Maynard.OutsiderDivisors Maynard.ReducedCounting GPY.ScaleBounds

/-- Reduced shifts in a finite initial interval. -/
noncomputable def reducedShifts (H W v : ℕ) : Finset ℕ :=
  (Finset.range H).filter (fun s => Nat.Coprime (v + s) W)

/-- All possible large squarefree divisor moduli in the finite window,
restricted to moduli coprime to the primorial. -/
noncomputable def coprimeModuli (D H : ℕ) : Finset ℕ :=
  (Finset.Icc (D + 1) H).filter (fun m => Squarefree m ∧ Nat.Coprime (primorial D) m)

/-- Two elements of the same initial segment have distance at most its
length. -/
theorem dist_le_window {H a s : ℕ} (ha : a < H) (hs : s < H) :
    Nat.dist s a ≤ H := by
  by_cases h : s ≤ a
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega : a ≤ s)]
    omega

/-- One distance-factor excess is bounded by divisibility indicators for
squarefree moduli coprime to the primorial. -/
theorem gap_excess_le_indicators (D H k n a s : ℕ) (hD : 1 ≤ D)
    (ha : a < H) (hs : s < H) :
    gapWeight k (D + 1) (Nat.dist s a) ^ n - 1 ≤
      ∑ m ∈ coprimeModuli D H,
        if m ∣ Nat.dist s a then divisorWeight (powerConstant k n) m else 0 := by
  classical
  let d := Nat.dist s a
  let A := powerConstant k n
  let T := coprimeModuli D H
  let U := coprimeLargeDivisors D d
  have hbase : gapWeight k (D + 1) d ^ n - 1 ≤ ∑ m ∈ U, divisorWeight A m :=
    gapWeight_pow_sub_one_le_coprime_divisors k n D d hD
  have hsub : U ⊆ T := by
    intro m hm
    have hm' : m ∈ largeSquarefreeDivisors (D + 1) d ∧
        Nat.Coprime (primorial D) m := by
      simpa only [U, coprimeLargeDivisors, Finset.mem_filter] using hm
    have hml : m ∈ Finset.Icc (D + 1) d ∧ Squarefree m ∧ m ∣ d := by
      simpa only [largeSquarefreeDivisors, Finset.mem_filter] using hm'.1
    have hmi := Finset.mem_Icc.mp hml.1
    have hdH : d ≤ H := dist_le_window ha hs
    have hnew : m ∈ Finset.Icc (D + 1) H ∧ Squarefree m ∧
        Nat.Coprime (primorial D) m :=
      ⟨Finset.mem_Icc.mpr ⟨hmi.1, hmi.2.trans hdH⟩, hml.2.1, hm'.2⟩
    simpa only [T, coprimeModuli, Finset.mem_filter] using hnew
  let f : ℕ → ℝ := fun m => if m ∣ d then divisorWeight A m else 0
  have heq : (∑ m ∈ U, divisorWeight A m) = ∑ m ∈ U, f m := by
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : m ∈ largeSquarefreeDivisors (D + 1) d :=
      (Finset.mem_filter.mp hm).1
    have hdvd : m ∣ d := (Finset.mem_filter.mp hm').2.2
    simp [f, hdvd]
  have hmaj : (∑ m ∈ U, f m) ≤ ∑ m ∈ T, f m := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro m hm hnot
    dsimp [f]
    split_ifs <;> simp [divisorWeight_nonneg]
  exact hbase.trans (heq.le.trans hmaj)

/-- Averaging one distance-factor excess over reduced classes, with the
correct wheel-density main term and an explicit harmonic boundary term. -/
theorem sum_gap_excess_le (D H k n v a : ℕ) (hD : 1 ≤ D) (ha : a < H) :
    (∑ s ∈ reducedShifts H (primorial D) v,
      (gapWeight k (D + 1) (Nat.dist s a) ^ n - 1)) ≤
      (((primorial D).totient : ℝ) / (primorial D : ℝ)) * (H : ℝ) *
        squareTail (powerConstant k n) D +
      ((primorial D).totient : ℝ) * logScale H ^ (powerConstant k n) := by
  classical
  let W := primorial D
  let A := powerConstant k n
  let T := coprimeModuli D H
  let S := reducedShifts H W v
  let ρ : ℝ := (W.totient : ℝ) / (W : ℝ)
  let φ : ℝ := W.totient
  have hW : 0 < W := primorial_pos D
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hφ : 0 ≤ φ := Nat.cast_nonneg _
  have hpoint (s : ℕ) (hs : s ∈ S) :
      gapWeight k (D + 1) (Nat.dist s a) ^ n - 1 ≤
        ∑ m ∈ T, if m ∣ Nat.dist s a then divisorWeight A m else 0 := by
    have hslt : s < H := by
      have hs' : s < H ∧ Nat.Coprime (v + s) W := by
        simpa only [S, reducedShifts, Finset.mem_filter, Finset.mem_range] using hs
      exact hs'.1
    exact gap_excess_le_indicators D H k n a s hD ha hslt
  have hcount (m : ℕ) :
      (∑ s ∈ S, if m ∣ Nat.dist s a then divisorWeight A m else 0) =
        divisorWeight A m *
          (((Finset.range H).filter (fun s => Nat.Coprime (v + s) W ∧
            m ∣ Nat.dist s a)).card : ℝ) := by
    have hfilter : S.filter (fun s => m ∣ Nat.dist s a) =
        (Finset.range H).filter (fun s => Nat.Coprime (v + s) W ∧
          m ∣ Nat.dist s a) := by
      ext s
      simp [S, reducedShifts, and_assoc]
    calc
      _ = ∑ _s ∈ S.filter (fun s => m ∣ Nat.dist s a), divisorWeight A m := by
        rw [Finset.sum_filter]
      _ = _ := by rw [hfilter]; simp; ring
  have hterm (m : ℕ) (hm : m ∈ T) :
      divisorWeight A m *
          (((Finset.range H).filter (fun s => Nat.Coprime (v + s) W ∧
            m ∣ Nat.dist s a)).card : ℝ) ≤
        divisorWeight A m * (ρ * (H : ℝ) / (m : ℝ) + φ) := by
    have hm' : m ∈ Finset.Icc (D + 1) H ∧ Squarefree m ∧ Nat.Coprime W m := by
      simpa only [T, coprimeModuli, Finset.mem_filter, W] using hm
    have hmpos : 0 < m := by have := (Finset.mem_Icc.mp hm'.1).1; omega
    have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hc := reduced_distance_count_le H W v m a hW hmpos hm'.2.2
    have heq : (W.totient : ℝ) * ((H : ℝ) / ((W : ℝ) * (m : ℝ)) + 1) =
        ρ * (H : ℝ) / (m : ℝ) + φ := by
      dsimp [ρ, φ]
      field_simp
      <;> ring
    rw [heq] at hc
    exact mul_le_mul_of_nonneg_left hc (divisorWeight_nonneg A m)
  have hTtail : T ⊆ (Finset.Ioc D H).filter Squarefree := by
    intro m hm
    have hm' : m ∈ Finset.Icc (D + 1) H ∧ Squarefree m ∧ Nat.Coprime W m := by
      simpa only [T, coprimeModuli, Finset.mem_filter, W] using hm
    have hmi := Finset.mem_Icc.mp hm'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hmi.2⟩, hm'.2.1⟩
  have hTharm : T ⊆ (Finset.Icc 1 H).filter Squarefree := by
    intro m hm
    have hm' : m ∈ Finset.Icc (D + 1) H ∧ Squarefree m ∧ Nat.Coprime W m := by
      simpa only [T, coprimeModuli, Finset.mem_filter, W] using hm
    have hmi := Finset.mem_Icc.mp hm'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmi.2⟩, hm'.2.1⟩
  have hsquare : (∑ m ∈ T, (((A ^ ω m : ℕ) : ℝ) / (m : ℝ) ^ 2)) ≤
      squareTail A D := by
    calc
      _ ≤ ∑ m ∈ (Finset.Ioc D H).filter Squarefree,
          (((A ^ ω m : ℕ) : ℝ) / (m : ℝ) ^ 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hTtail
        intro m hm hn
        positivity
      _ ≤ _ := finite_square_tail_le A D H
  have hharm : (∑ m ∈ T, divisorWeight A m) ≤ logScale H ^ A := by
    calc
      _ ≤ ∑ m ∈ (Finset.Icc 1 H).filter Squarefree, divisorWeight A m :=
        Finset.sum_le_sum_of_subset_of_nonneg hTharm (fun m hm hn => divisorWeight_nonneg A m)
      _ ≤ _ := by simpa only [divisorWeight, logScale] using sum_squarefree_factorWeight_le_log A H
  calc
    _ ≤ ∑ s ∈ S, ∑ m ∈ T,
        if m ∣ Nat.dist s a then divisorWeight A m else 0 := Finset.sum_le_sum hpoint
    _ = ∑ m ∈ T, ∑ s ∈ S,
        if m ∣ Nat.dist s a then divisorWeight A m else 0 := by rw [Finset.sum_comm]
    _ = ∑ m ∈ T, divisorWeight A m *
        (((Finset.range H).filter (fun s => Nat.Coprime (v + s) W ∧
          m ∣ Nat.dist s a)).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro m hm
      exact hcount m
    _ ≤ ∑ m ∈ T, divisorWeight A m * (ρ * (H : ℝ) / (m : ℝ) + φ) :=
      Finset.sum_le_sum hterm
    _ = (ρ * (H : ℝ)) * ∑ m ∈ T, (((A ^ ω m : ℕ) : ℝ) / (m : ℝ) ^ 2) +
        φ * ∑ m ∈ T, divisorWeight A m := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      dsimp [divisorWeight]
      simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left hsquare (mul_nonneg hρ (Nat.cast_nonneg H)))
      (mul_le_mul_of_nonneg_left hharm hφ)

/-- The complete square of the product of outside distance factors has a
uniform finite reduced-wheel average. -/
theorem sum_gapProduct_sq_le {k : ℕ} (D H v : ℕ) (hD : 1 ≤ D)
    (h : Fin k → ℕ) (hh : ∀ i, h i < H) :
    (∑ s ∈ reducedShifts H (primorial D) v,
      (∏ i, gapWeight 2 (D + 1) (Nat.dist s (h i))) ^ 2) ≤
      (((primorial D).totient : ℝ) / (primorial D : ℝ)) * (H : ℝ) *
        (1 + (k : ℝ) * squareTail (powerConstant 2 (2 * k)) D) +
      ((primorial D).totient : ℝ) *
        (1 + (k : ℝ) * logScale H ^ (powerConstant 2 (2 * k))) := by
  classical
  let W := primorial D
  let S := reducedShifts H W v
  let A := powerConstant 2 (2 * k)
  let ρ : ℝ := (W.totient : ℝ) / (W : ℝ)
  let φ : ℝ := W.totient
  have hpoint (s : ℕ) :
      (∏ i : Fin k, gapWeight 2 (D + 1) (Nat.dist s (h i))) ^ 2 ≤
        1 + ∑ i : Fin k, (gapWeight 2 (D + 1) (Nat.dist s (h i)) ^ (2 * k) - 1) := by
    simpa using prod_sq_le_one_add_sum_pow_sub_one (Finset.univ : Finset (Fin k))
      (fun i => gapWeight 2 (D + 1) (Nat.dist s (h i)))
      (fun i hi => gapWeight_ge_one _ _ _)
  have hred : (S.card : ℝ) ≤ ρ * (H : ℝ) + φ := by
    have hc := reduced_count_le H W v (primorial_pos D)
    change (S.card : ℝ) ≤ (W.totient : ℝ) * ((H : ℝ) / (W : ℝ) + 1) at hc
    have heq : (W.totient : ℝ) * ((H : ℝ) / (W : ℝ) + 1) = ρ * (H : ℝ) + φ := by
      dsimp [ρ, φ]
      ring
    simpa only [heq] using hc
  have hexcess (i : Fin k) :
      (∑ s ∈ S, (gapWeight 2 (D + 1) (Nat.dist s (h i)) ^ (2 * k) - 1)) ≤
        ρ * (H : ℝ) * squareTail A D + φ * logScale H ^ A :=
    sum_gap_excess_le D H 2 (2 * k) v (h i) hD (hh i)
  calc
    _ ≤ ∑ s ∈ S, (1 + ∑ i : Fin k,
        (gapWeight 2 (D + 1) (Nat.dist s (h i)) ^ (2 * k) - 1)) :=
      Finset.sum_le_sum (fun s hs => hpoint s)
    _ = (S.card : ℝ) + ∑ i : Fin k, ∑ s ∈ S,
        (gapWeight 2 (D + 1) (Nat.dist s (h i)) ^ (2 * k) - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp
    _ ≤ (ρ * (H : ℝ) + φ) + ∑ _i : Fin k,
        (ρ * (H : ℝ) * squareTail A D + φ * logScale H ^ A) :=
      add_le_add hred (Finset.sum_le_sum (fun i hi => hexcess i))
    _ = _ := by simp [A, ρ, φ, W]; ring

#print axioms dist_le_window
#print axioms gap_excess_le_indicators
#print axioms sum_gap_excess_le
#print axioms sum_gapProduct_sq_le

end Maynard.OutsideAverage
