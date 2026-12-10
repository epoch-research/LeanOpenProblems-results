import Submission.Erdos713.BoolVariance
import Submission.Erdos713.BoolSeeds
import Submission.Erdos713.BoolIncCount
import Submission.Erdos713.BoolPencilLatin
import Submission.Erdos713.BoolLatin
import Submission.Erdos713.BoolTranslations
import Submission.Erdos713.BoolCorrection

/-! Stability of almost complete Boolean 3-nets obtained from a symmetric incidence graph. -/
namespace Erdos713.BoolNet
open scoped Classical

/-- For large near-linear incidence structures with enough incidences, absence of the
failed intercalate constrains the pencil order to be close to a power of two. -/
theorem near2_of_no_failure {X : Type*} [Fintype X] (Q : SimpleGraph X) (q : ℝ)
    (hq : 10^85 ≤ q) (hn : (Fintype.card X : ℝ) = q^2)
    (hdg : ∀ x, (Dg Q x : ℝ) ≤ 2*q)
    (havg : (1-1/10^80) * Fintype.card X * q ≤ ∑ x : X, (Dg Q x : ℝ))
    (hdef : defect Q ≤ q^4/10^80) (hF : ¬HasStrongFailure Q) : Near2 q (1/10) := by
  classical
  have hq' : 10^35 ≤ q := by linarith
  obtain ⟨S, hmany, hreg⟩ := regularSeeds Q q hq' hn.symm (by
    refine le_trans ?_ (few_irregular_of_defect Q q hq hn havg hdef)
    exact_mod_cast Finset.card_le_card (by
      intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (by norm_num [RegVert] at hx ⊢; exact hx)⟩))
  obtain ⟨s, hs, hg⟩ := IncCount.good_seed Q S q (by linarith) (by nlinarith [sq_nonneg q])
    hdg (hdef.trans (by nlinarith [sq_nonneg (q^2)])) hmany
  obtain ⟨m, hm, low, high, L, holes⟩ := s.square q hq' hF (hreg s hs) hg
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨R⟩ := L.toNormRows holes
  obtain ⟨G⟩ := R.toGoodRows
  obtain ⟨d,lo,hi⟩ := near2_of_goodRows G
  simp only [Fintype.card_fin] at lo hi
  exact ⟨d,by linarith [pow_pos (show (0 : ℝ)<2 by norm_num) d],
    by linarith [pow_pos (show (0 : ℝ)<2 by norm_num) d]⟩

end Erdos713.BoolNet
