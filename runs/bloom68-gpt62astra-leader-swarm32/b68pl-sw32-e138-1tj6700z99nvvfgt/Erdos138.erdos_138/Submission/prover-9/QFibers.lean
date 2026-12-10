import Submission.FiberShape
import Submission.QDefs
import Submission.DigitCollinearity24

/-! # Wrapping the one-digit progression lemma for the quantized-cell construction -/
namespace Erdos138.Q

/-- Simultaneous quantized row times always run along a single arithmetic progression. -/
theorem lab_shape
    {k S B : ℕ} (m a d : ℕ) (hS : 0 < S) (hB : 0 < B) (hkS : k ≤ S) (w : Row m S) :
    let T := Finset.univ.filter (fun t : Fin k ↦ wfun k (lab B m S · hS) a d t = w)
    ∃ x h : ℕ, 0 < h ∧
      (∀ t : Fin k, t ∈ T ↔ ∃ j < T.card, t.val = x+j*h) ∧
      ∀ j < T.card, x+j*h < k := by
  classical
  let den (i : Fin m) := B ^ (i.val+1)
  let targ (i : Fin m) := (w i).val
  have hg := FiberShape.digits hkS (S*a) (S*d) den targ
    (fun i ↦ by
      obtain ⟨x,s,l,q,e,hs,ht,_⟩ := DigitGeometry.digit_hit_shape S (den i) (targ i) (S*a) (S*d) hS (pow_pos hB _)
      exact ⟨x,s,l,hs,ht⟩)
  change ∃ x h : ℕ, 0 < h ∧ _ ∧ _ at hg ⊢
  convert hg using 1
  congr! 4
  all_goals simp only [funext_iff, wfun, lab, Fin.ext_iff, den, targ, Nat.mul_add, Nat.mul_left_comm]

#print axioms lab_shape

end Erdos138.Q
