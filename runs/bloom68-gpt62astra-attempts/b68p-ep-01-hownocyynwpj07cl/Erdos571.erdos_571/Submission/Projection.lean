import Submission.Interfaces
import Submission.ProjectionGraph

/-! Transfer an extremal upper bound through the two-apex augmentation. -/

open SimpleGraph Finset
namespace Erdos571.Work
open ProjectionAux

/-- Fixing the outer ends and projecting separated representatives gives an
ordinary `J`-free graph on at most twice the maximum degree many vertices. -/
theorem projection (hl : LightLaw) : ProjectionLaw := by
  classical
  intro J m x hx hx₁ rigid hu K hK
  obtain ⟨C, hC, upper⟩ := hu
  obtain ⟨L, d₀, hL, light⟩ := hl J m K hK
  let P := L * selectCost m L
  let R := (P : ℝ) * C * (2*(K : ℝ))^(1+x)
  let t := (m : ℝ) + 2 - x
  let y := 1/t
  have ht : 0 < t := by
    dsimp only [t]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hy : 0 < y := by dsimp only [y]; positivity
  have hR : 0 < R := by dsimp only [R, P, selectCost]; positivity
  refine ⟨(d₀ : ℝ) + R^y, by positivity, ?_⟩
  intro W _ G _ d hn hfree hmin hmax
  change (d : ℝ) ≤ ((d₀ : ℝ) + R^y) * (Fintype.card W : ℝ)^y
  by_cases hd : d₀ ≤ d ∧ 0 < d
  · obtain ⟨z,z',S,hz,hS,hmany,pairs,hits⟩ := light W G d hn hd.1 hfree hmin hmax
    obtain ⟨c,T,hTS,fits,pack,hsel⟩ := select_paths S (fun p hp => (hS p hp).1) pairs hits
    obtain ⟨N,hN,hbound⟩ := projected_bound rigid G hmax hfree z z' hz T pack c fits
      (fun p hp => hS p (hTS hp))
    have hcount : d^(m+3) ≤ P * Fintype.card W * T.card := calc
      _ ≤ L * Fintype.card W * S.card := hmany
      _ ≤ L * Fintype.card W * (selectCost m L * T.card) := Nat.mul_le_mul_left _ hsel
      _ = _ := by dsimp only [P]; ac_rfl
    have hN' : (N : ℝ) ≤ 2*(K : ℝ)*(d : ℝ) := by exact_mod_cast (hN.trans_eq (Nat.mul_assoc ..).symm)
    have hT : (T.card : ℝ) ≤ C * (2*(K : ℝ)*(d : ℝ))^(1+x) := calc
      _ ≤ (extremalNumber N J.graph : ℝ) := by exact_mod_cast hbound
      _ ≤ C * (N : ℝ)^(1+x) := upper N
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hN' (by linarith)) hC.le
    have hp : (d : ℝ)^(m+3) ≤ R * (Fintype.card W : ℝ) * (d : ℝ)^(1+x) := calc
      _ ≤ (P : ℝ) * (Fintype.card W : ℝ) * (T.card : ℝ) := by exact_mod_cast hcount
      _ ≤ (P : ℝ) * (Fintype.card W : ℝ) * (C * (2*(K : ℝ)*(d : ℝ))^(1+x)) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity : 0 ≤ 2*(K : ℝ)) (by positivity : 0 ≤ (d : ℝ))]
        dsimp only [R]; ring
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd.2
    have ht' : t = ((m+3 : ℕ) : ℝ) - (1+x) := by dsimp only [t]; push_cast; ring
    have hpow : (d : ℝ)^t ≤ R * (Fintype.card W : ℝ) := by
      rw [ht', Real.rpow_sub hdpos, Real.rpow_natCast, div_le_iff₀ (Real.rpow_pos_of_pos hdpos _)]
      exact hp
    calc
      (d : ℝ) ≤ (R * (Fintype.card W : ℝ))^y := by
        rw [show y = t⁻¹ from one_div t]
        exact (Real.le_rpow_inv_iff_of_pos hdpos.le (by positivity) ht).mpr hpow
      _ = R^y * (Fintype.card W : ℝ)^y := Real.mul_rpow hR.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  · have hsmall : d ≤ d₀ := by omega
    have hunit : 1 ≤ (Fintype.card W : ℝ)^y :=
      Real.one_le_rpow (by exact_mod_cast hn) hy.le
    calc
      (d : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hsmall
      _ ≤ (d₀ : ℝ) * (Fintype.card W : ℝ)^y := le_mul_of_one_le_right (by positivity) hunit
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.rpow_nonneg hR.le _)) (by positivity)

end Erdos571.Work
