import Submission.DiffBounds
import Submission.Residues
import Submission.LogCutoff
/-! Exact decomposition of the prime kernel. -/
noncomputable section
namespace Erdos126
def levelKey (p k a : ℕ) : ℕ × ZMod (p ^ k) := (a.factorization p, (punit p a : ZMod (p ^ k)))
def levelFlip (p k : ℕ) (w : ℕ × ZMod (p ^ k)) : ℕ × ZMod (p ^ k) := (w.1, -w.2)
theorem levelFlip_involutive (p k : ℕ) : Function.Involutive (levelFlip p k) := by
  rintro ⟨v,u⟩; simp [levelFlip]
theorem kern_eq_levels {p a b M : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hM : nsum a b ≤ M) :
    kern p a b = (∑ j ∈ Finset.range (Nat.log p M),
      ((if levelKey p (j+1) a = levelKey p (j+1) b then 1 else 0 : ℝ) -
       (if levelKey p (j+1) a = levelFlip p (j+1) (levelKey p (j+1) b) then 1 else 0))) * Real.log p := by
  have hd_pos : 0 < ndiff a b := ndiff_pos_of_ne ha hab
  have hcmp := ndiff_le_nsum a b
  have hs_pos := hd_pos.trans_le hcmp
  have hdiff j := dvd_ndiff_iff_residue hp ha hb (Nat.succ_pos j)
  have hsum j := dvd_nsum_iff_residue hp ha hb (Nat.succ_pos j)
  simp_rw [levelKey, levelFlip, Prod.mk.injEq, ← hdiff, ← hsum]
  rw [kern, Finset.sum_sub_distrib, cutoff_level_sum hp hd_pos (hcmp.trans hM), cutoff_level_sum hp hs_pos hM]
end Erdos126
