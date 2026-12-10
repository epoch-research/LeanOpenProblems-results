import Submission.Statements
import Submission.ReserveCounting
import Submission.ReserveTails

/-! A single independent edge sample is sparse on every vertex subset and
retains the required density across every cut of every specified cluster. -/

namespace EG
open Finset Filter ReserveSampling EdgeReserve

/-- Select the thin edge reserve, simultaneously for all the parts of the partition. -/
theorem reserve_proved : ReserveClaim := by
  classical
  filter_upwards [eventually_parameters] with n ⟨hn, hden, hlog⟩
  intro S E P hS _hOn hpair hcover hparts
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn0
  obtain ⟨hp, h1⟩ := rate_bounds hn1
  have partSub (A : Vert) (hA : A ∈ P) : A ⊆ S := by
    rw [← hcover]; exact subset_biUnion_of_mem id hA
  have count : P.card ≤ n := calc
    _ = ∑ _A ∈ P, 1 := card_eq_sum_ones P
    _ ≤ ∑ A ∈ P, A.card := by
      refine sum_le_sum fun A hA => ?_
      have h : (0:ℝ) < A.card := (div_pos (Real.rpow_pos_of_pos hnR _) zero_lt_two).trans_le (hparts A hA).1
      exact Nat.cast_pos.mp h
    _ = (P.biUnion id).card := (card_biUnion hpair).symm
    _ = n := by rw [hcover, hS]
  let sparseFail (J : Edges) := ∃ X ∈ S.powerset, heavy X J
  let cutFail (A : Vert) (J : Edges) := ∃ X ∈ A.powerset, lightCut n A X J
  have sparseBound : mass E (rate n) sparseFail ≤ n * ((n:ℝ)^2)⁻¹ := by
    apply graded_union hp.le h1 S hS.le hn0 (one_le_pow₀ hn1) heavy
      (mass_impossible fun J _ => not_heavy_empty J)
    intro X hX hx
    rw [← pow_succ' (n:ℝ)]
    exact heavy_prob E hx ((card_le_card hX).trans hS.le)
  have cutBound (A : Vert) (hA : A ∈ P) : mass E (rate n) (cutFail A) ≤ n * ((n:ℝ)^3)⁻¹ := by
    apply graded_union hp.le h1 A ((card_le_card (partSub A hA)).trans hS.le) hn0 (one_le_pow₀ hn1)
      (lightCut n A) (mass_impossible fun J _ => not_light_empty n A J)
    intro X hX _
    rw [← pow_succ' (n:ℝ)]
    exact light_prob E hn1 hden hlog hX (hparts A hA).1 (hparts A hA).2
  have cutsBound : mass E (rate n) (fun J => ∃ A ∈ P, cutFail A J) ≤ n * (n * ((n:ℝ)^3)⁻¹) := calc
    _ ≤ ∑ A ∈ P, mass E (rate n) (cutFail A) := mass_exists_le hp.le h1 ..
    _ ≤ ∑ _A ∈ P, n * ((n:ℝ)^3)⁻¹ := sum_le_sum cutBound
    _ = (P.card:ℝ) * (n * ((n:ℝ)^3)⁻¹) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
  have total := (mass_or_le hp.le h1 sparseFail (fun J => ∃ A ∈ P, cutFail A J)).trans
    (add_le_add sparseBound cutsBound)
  have slack : (n:ℝ) * ((n:ℝ)^2)⁻¹ + n * (n * ((n:ℝ)^3)⁻¹) < 1 := calc
    _ = 2 / (n:ℝ) := by field_simp; ring
    _ < 1 := (div_lt_one hnR).mpr (by exact_mod_cast hn)
  obtain ⟨J, hJ, good⟩ := exists_not_of_mass_lt_one (total.trans_lt slack)
  refine ⟨J, hJ, ?_, ?_⟩
  · intro X hX
    exact le_of_not_gt fun h => good (Or.inl ⟨X, mem_powerset.mpr hX, h⟩)
  · intro A hA
    exact dense_of_no_light fun X hX h => good (Or.inr ⟨A, hA, X, mem_powerset.mpr hX, h⟩)

end EG
