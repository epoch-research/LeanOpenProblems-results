import Submission.R970.PhysicalRosserParityBridge
import Submission.R970.ParityToy12

/-! Consumer and boundary checks. This module is not needed by the core API. -/
open Erdos970.Rosser Finset ArithmeticFunction Real

-- The cutoff is inclusive. Just before/equal to the threshold 3·2³, the
-- same even point (n=6) changes from a negative unit to ordinary survival.
example : cubeCut 23 3 2 = false ∧ cubeCut 24 3 2 = true := by decide
example : stoppedModuli (cubeCut 23) [3,2] 1 false = [6] := by decide
example : siftFormula (cubeCut 23) (dvdIndicator 6) [3,2] 1 false = -1 := by
  norm_num [siftFormula, cubeCut, dvdIndicator]
example : stoppedModuli (cubeCut 24) [3,2] 1 false = [] := by decide
example : siftFormula (cubeCut 24) (dvdIndicator 6) [3,2] 1 false = 0 := by
  norm_num [siftFormula, cubeCut, dvdIndicator]
example : stopsAtLevel 5 [3,2] = [] := by decide
example : siftFormula (cubeCut 1) (dvdIndicator 1) [] 1 false = survives 1 [] := by
  simp [siftFormula, dvdIndicator, survives]

-- A missing smaller prime really can break the statement. With Ω(60)=4,
-- e=15 stops and n/e=4 survives the empty list below 3.
example : Even (cardFactors 60) := by
  rw [show (60:ℕ) = 2^2*3*5 by norm_num, cardFactors_mul (by decide) (by decide),
    cardFactors_mul (by decide) (by decide), cardFactors_apply_prime_pow Nat.prime_two,
    cardFactors_apply_prime Nat.prime_three, cardFactors_apply_prime (by decide : Nat.Prime 5)]
  decide
example : siftFormula (cubeCut 60) (dvdIndicator 60) [5,3] 1 false = -1 ∧
    survives 60 [5,3] = 0 ∧ (stoppedModuli (cubeCut 60) [5,3] 1 false).count 60 = 0 := by
  norm_num [siftFormula, cubeCut, dvdIndicator, survives, stoppedModuli]

-- Literal application to the physical parity-toy divisor estimate. Shows how
-- the *same* compact count pays for stop slack and variable model errors.
namespace Erdos970.Rosser
open ParityToy12

theorem parityToy_cubeCut_comparison : ∃ M : ℝ, 0 < M ∧ ∀ {D K : ℕ}, 1 < D → 2 ≤ K →
    ∀ (ps : List ℕ), PrimeSegment ps → (∀ p ∈ ps, p^2 ≤ D) →
    |(∑ n ∈ Ioc 0 D, w K D n * survives n ps) -
      (density K * (D:ℝ)) * main (cubeCut D) (fun p => 1/(p:ℝ)) ps 1 false| ≤
      (4*(K:ℝ)+1) * (M*D/(Real.log D)^2) := by
  obtain ⟨M,hM,hm⟩ := cubeCut_recursive_compact
  refine ⟨M,hM,?_⟩
  intro D K hD hK ps hps htop
  have hp : ∀ p ∈ ps, p.Prime ∧ p^2 ≤ D := fun p h => ⟨hps.prime p h, htop p h⟩
  let N (d : ℕ) := ∑ n ∈ Ioc 0 D with d ∣ n, w K D n
  let F := siftFormula (cubeCut D) N ps 1 false
  let X := density K * (D:ℝ)
  let A := 4*(K:ℝ)+1
  let L := ((moduli (cubeCut D) ps 1 false).map fun d : ℕ => √((D:ℝ)/d)).sum
  let E : ℝ := (stopsAtLevel D ps).length
  have hr : |F - X*main (cubeCut D) (fun p => 1/(p:ℝ)) ps 1 false| ≤ A*L := by
    simpa only [F, L, Nat.cast_one, div_one, List.sum_map_mul_left] using
      siftFormula_error_weighted_leaves (cubeCut D) N X (fun d => A*√((D:ℝ)/d)) ps 1 false
        (fun d hd => let h := mem_cubeCut_moduli_size hD.le hps.descending hp hd
                     divisor_estimate hK h.1 h.2)
  have hs : ∀ n ∈ Ioc 0 D, w K D n ≠ 0 → 0 < n ∧ n ≤ D ∧ liouville n = 1 := by
    intro n hn hnw
    obtain ⟨hn0,hnD⟩ := mem_Ioc.mp hn
    refine ⟨hn0, hnD, ?_⟩
    rcases neg_one_pow_eq_or ℤ (cardFactors n) with he | ho
    · exact (liouville_apply hn0.ne').trans he
    · exact (hnw (by simp [w, liouville_apply hn0.ne', ho])).elim
  have hslack := siftFormula_cubeCut_weighted (Nat.cast_nonneg K) ps hps (Ioc 0 D) (w K D)
    (fun n _ => ⟨w_nonneg .., w_le (by omega) D n⟩) hs
  change 0 ≤ (∑ n ∈ Ioc 0 D, w K D n * survives n ps) - F ∧ _ ≤ 2*K*E at hslack
  have hpack : L + E ≤ M*D/(Real.log D)^2 := hm D hD ps hps.descending hp
  have hE : 0 ≤ E := Nat.cast_nonneg _
  have hcoef : 2*(K:ℝ) ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ |(∑ n ∈ Ioc 0 D, w K D n * survives n ps) - F| +
        |F-X*main (cubeCut D) (fun p => 1/(p:ℝ)) ps 1 false| := abs_sub_le _ _ _
    _ ≤ 2*K*E + A*L := add_le_add (by rw [abs_of_nonneg hslack.1]; exact hslack.2) hr
    _ ≤ A*(L+E) := by
      rw [mul_add, add_comm (A*L)]
      exact add_le_add (mul_le_mul_of_nonneg_right hcoef hE) le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hpack hA

end Erdos970.Rosser

#print axioms Erdos970.Rosser.siftFormula_firstStops
#print axioms Erdos970.Rosser.siftFormula_cubeCut_liouville
#print axioms Erdos970.Rosser.siftFormula_cubeCut_even
#print axioms Erdos970.Rosser.siftFormula_cubeCut_weighted_exact
#print axioms Erdos970.Rosser.siftFormula_cubeCut_weighted
#print axioms Erdos970.Rosser.siftFormula_cubeCut_weighted_l1
#print axioms Erdos970.Rosser.siftFormula_error_weighted_leaves_between
#print axioms Erdos970.Rosser.siftFormula_error_weighted_leaves
#print axioms Erdos970.Rosser.stoppedModuli_trace
#print axioms Erdos970.Rosser.stoppedModuli_cubeCut_nodup
#print axioms Erdos970.Rosser.siftFormula_cubeCut_even_unit
#print axioms Erdos970.Rosser.stoppedModuli_firstStop
#print axioms Erdos970.Rosser.mem_cubeCut_moduli_size
#print axioms Erdos970.Rosser.cubeCut_recursive_compact
#print axioms Erdos970.Rosser.parityToy_cubeCut_comparison
