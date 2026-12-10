import Submission.Core
import Submission.Realization.Limits
import Submission.Binary

/-!
Generic integer realization from a positive determinant, cyclicity of `2 ones`,
and `GapTwo`. The construction uses the doubled last column `-2tB1`.
All eventual estimates come from continuity of the determinant and adjugate.
-/

open Matrix Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false

namespace Erdos1Counterexample

/-- A cyclic integer matrix with the doubled leading gap produces a positive
integer sum-distinct set with the required normalized size bound. -/
theorem realization {m : ℕ} (hm : 0 < m)
    (B : Matrix (Fin m) (Fin m) ℤ) (hdet : 0 < B.det)
    (hcyc : (krylov B (fun _ => 2)).det ≠ 0) (hgap : GapTwo B) :
    ∃ (N : ℕ) (A : Finset ℕ), N ≠ 0 ∧ GoodSet A N ∧
      (N : ℝ) < (2 * (B.det : ℝ) / (2 : ℝ) ^ m) * (2 : ℝ) ^ A.card := by
  classical
  let D := (krylov B (fun _ => 2)).det.natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr hcyc
  let d := B.det.natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr (ne_of_gt hdet)
  have hdZ : (d : ℤ) = B.det := Int.natAbs_of_nonneg (le_of_lt hdet)
  have hdR : (d : ℝ) = (B.det : ℝ) := by exact_mod_cast hdZ
  obtain ⟨H, hH⟩ := exists_doubled_gap_constant B hdet hgap
  let t := realizationParameter D H
  have ht (k : ℕ) : 0 < t k := realizationParameter_pos hD H k
  have hinf : Tendsto t atTop atTop := realizationParameter_tendsto hD H
  have hnormal := eventually_doubledNormal_bounds hm B hdet t ht hinf
  have hstrict : 3 * (d : ℝ) / (2 : ℝ) ^ (m + 1) <
      2 * (B.det : ℝ) / (2 : ℝ) ^ m := by
    rw [hdR, pow_succ, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdpos : (0 : ℝ) < B.det := by exact_mod_cast hdet
    nlinarith [mul_pos hdpos (pow_pos (by norm_num : (0 : ℝ) < 2) m)]
  have hsize := (realizationBound_limit d m hD H).eventually_lt_const hstrict
  obtain ⟨k, hnormal, hsize⟩ := (hnormal.and hsize).exists
  let N := realizationBound d m D H k
  have hN : (N : ℤ) = 3 * B.det * (t k : ℤ) ^ m * (2 : ℤ) ^ k := by
    simp only [N, realizationBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hdZ]
    rfl
  have hNpos : 0 < N := by
    dsimp [N, realizationBound]
    have htpos := ht k
    change 0 < 3 * d * (t k) ^ m * 2 ^ k
    positivity
  have hdiv : (krylov B (fun _ => 2)).det ∣ (t k : ℤ) := by
    apply Int.natAbs_dvd.mp
    exact Int.natCast_dvd_natCast.mpr (realizationParameter_dvd D H k)
  have hdetC : (1 + (t k : ℤ) • B).det ≠ 0 := by
    exact ne_of_gt (hnormal (Sum.inr ())).1
  have hlower : (2 : ℤ) ^ k + H < (t k : ℤ) := by
    exact_mod_cast realizationParameter_lower hD H k
  have hHle : (H : ℤ) ≤ (t k : ℤ) := by
    have hpow : (0 : ℤ) ≤ 2 ^ k := by positivity
    omega
  have hq : (2 : ℤ) ^ (k + 1) ≤ 2 * ((t k : ℤ) - H) := by
    rw [pow_succ]
    omega
  have hbasegap (u : Fin m ⊕ Unit → ℤ)
      (hu : ∀ j, |u j| < (2 : ℤ) ^ (k + 1))
      (hrel : (∑ j, doubledNormal B (t k) j * u j) = 0) : u = 0 :=
    doubledNormal_gap B (t k) _ hdiv hdetC
      (hH _ _ hHle hq) u hu hrel
  let e : (Fin m ⊕ Unit) ≃ Fin (m + 1) :=
    Fintype.equivFinOfCardEq (by simp)
  let b : Fin (m + 1) → ℤ := fun i => doubledNormal B (t k) (e.symm i)
  have hbpos (i) : 0 < b i := (hnormal _).1
  have hbgap (z : Fin (m + 1) → ℤ)
      (hz : ∀ i, |z i| < (2 : ℤ) ^ (k + 1))
      (hrel : (∑ i, b i * z i) = 0) : z = 0 := by
    have hrel' : (∑ j, doubledNormal B (t k) j * z (e j)) = 0 := by
      calc
        _ = ∑ i, b i * z i := Fintype.sum_equiv e _ _ (by intro j; simp [b])
        _ = 0 := hrel
    have hz0 := hbasegap (fun j => z (e j)) (fun j => hz (e j)) hrel'
    funext i
    simpa using congrFun hz0 (e.symm i)
  have hbbound (i) : b i * (2 : ℤ) ^ (k + 1 - 1) ≤ (N : ℤ) := by
    rw [Nat.add_sub_cancel, hN]
    exact mul_le_mul_of_nonneg_right (hnormal (e.symm i)).2 (by positivity)
  obtain ⟨A, hgood, hcard⟩ := binaryLift_exists (Nat.succ_pos k) b hbpos hbgap hbbound
  refine ⟨N, A, Nat.ne_of_gt hNpos, hgood, ?_⟩
  rw [hcard]
  exact (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mp hsize

end Erdos1Counterexample
