import Submission.DiffBounds
import Submission.PrimitivePair
import Submission.Residues
/-! If two points have opposite deep residue to the same anchor, they agree deeply. -/
namespace Erdos126
theorem cluster_pair {p x u v : ℕ} (hp : p.Prime) (hx : 0 < x) (hu : 0 < u) (hv : 0 < v)
    (huv : u ≠ v) (hxu : 0 < depth p x u) (hxv : 0 < depth p x v) :
    min (score p x u) (score p x v) ≤ kern p u v := by
  let t := min (depth p x u) (depth p x v)
  let c : ℕ := if p = 2 then 1 else 0
  let j := t + c
  have ht : 0 < t := lt_min hxu hxv
  have hj : 0 < j := by dsimp only [j]; omega
  have hju : j ≤ (nsum x u).factorization p := by
    have h : t ≤ depth p x u := min_le_left _ _
    change 0 < (nsum x u).factorization p - c at hxu
    change t ≤ (nsum x u).factorization p - c at h
    dsimp only [j]; omega
  have hjv : j ≤ (nsum x v).factorization p := by
    have h : t ≤ depth p x v := min_le_right _ _
    change 0 < (nsum x v).factorization p - c at hxv
    change t ≤ (nsum x v).factorization p - c at h
    dsimp only [j]; omega
  have hu' := (dvd_nsum_iff_residue hp hx hu hj).mp <|
    (hp.pow_dvd_iff_le_factorization (nsum_pos_of_pos_left hx).ne').mpr hju
  have hv' := (dvd_nsum_iff_residue hp hx hv hj).mp <|
    (hp.pow_dvd_iff_le_factorization (nsum_pos_of_pos_left hx).ne').mpr hjv
  have hd : p ^ j ∣ ndiff u v := (dvd_ndiff_iff_residue hp hu hv hj).mpr
    ⟨hu'.1.symm.trans hv'.1, neg_injective (hu'.2.symm.trans hv'.2)⟩
  have hdiff := (hp.pow_dvd_iff_le_factorization (ndiff_pos_of_ne hu huv).ne').mp hd
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  simpa only [t, Nat.cast_min, min_mul_of_nonneg _ _ hlog, score] using (kern_ge_of_diff_depth hp hu ht hdiff)
end Erdos126
