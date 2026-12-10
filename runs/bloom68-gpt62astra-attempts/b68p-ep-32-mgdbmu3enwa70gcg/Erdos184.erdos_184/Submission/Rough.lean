import Submission.RoughPath
import Submission.RoughCount
import Submission.RoughScale

/-!
# Near-quadratic stripping

Only the linear path/cycle decomposition is an input. The cut partition,
the sampled vertex reserve, all the disjoint closures, and the asymptotic
estimates are constructed here or in the imported modules. In particular
no endpoint-multiplicity estimate is required from the decomposition.
-/

open SimpleGraph
universe u
namespace Weighted184

/-- From a linear path-and-cycle decomposition, strip down to exponent
`2 − 1/60` with a linear number of ordinary blocks. -/
theorem roughStrip_of_pathPartition (paths : Rough.PathPartition.{u}) : RoughStrip.{u} := by
  classical
  obtain ⟨A,hA⟩ := paths
  let N := (max A (2^30))^30
  let K := max N (121+3*A)
  refine ⟨60,K,by decide,?_⟩
  intro V _ G
  let n := Fintype.card V
  by_cases hn : N ≤ n
  · obtain ⟨k,hk,ha,hlo,hhi⟩ := Rough.choose_scale A n hn
    obtain ⟨P,hP,hcost,hedges⟩ := Rough.strip_scaled G hk ha hhi (fun H => hA H)
    have hk0 : 0 < k := by omega
    have hn0 := (pow_pos hk0 30).trans_le hlo
    have hK : 121+3*A ≤ K := le_max_right ..
    refine ⟨P,hP,hcost.trans (Nat.mul_le_mul_right _ (show A ≤ K by omega)),?_⟩
    exact ((Nat.cast_le.mpr hedges).trans (Rough.scale_bound hn0 hlo)).trans <|
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · obtain ⟨P,hP,hcost,hbot⟩ := singles G
    have hN : N ≤ K := le_max_left ..
    have hnK : n ≤ K := by omega
    refine ⟨P,hP,hcost.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ hnK),?_⟩
    have hzero : (rest G P).edgeFinset.card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext e; simp only [mem_edgeFinset, hbot, edgeSet_bot, Set.mem_empty_iff_false, Finset.notMem_empty]
    rw [hzero,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Weighted184
