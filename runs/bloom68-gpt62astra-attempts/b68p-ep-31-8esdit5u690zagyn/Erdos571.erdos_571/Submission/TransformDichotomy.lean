import Submission.Transform
import Submission.WebDichotomy

/-! # The two-hub estimate ready for almost regularization

This optional module composes the graph-theoretic transfer in `Transform`
with the existing web dichotomy. It has no analytic or regularization inputs. -/
namespace Erdos571.Work.Pattern
open SimpleGraph

/-- For large minimum degree, a free almost-regular host yields an ordinary
extremal bound at some order `m ≤ 2Kd`. Constants may depend on the pattern,
power, subdivision length and almost-regularity ratio, not on the host. -/
theorem web_upper_reduction {P : Pattern} {t : ℕ} (hc : P.HasCore t) (k K : ℕ) (hK : 1 ≤ K) :
    ∃ D C : ℕ, 0 < C ∧ ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj] (d : ℕ),
      ((P.transform k).graph t).Free G → D ≤ d → 0 < Fintype.card U →
      (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
      ∃ m ≤ 2*(K*d), d^(k+3) ≤ C * Fintype.card U * extremalNumber m (P.graph t) := by
  obtain ⟨D,C,hC,hweb⟩ := web_dichotomy k (P.fullSize t) K hK (P.fullSize_pos t)
  refine ⟨D,C,hC,?_⟩
  intro U _ G _ d hf hd hn hdeg
  obtain ⟨w,hw | hw⟩ := hweb U G d hd hn hdeg
  · exact (hf (P.transform_isContained_of_full t w hw)).elim
  · refine ⟨w.terminals.card,?_,hw.trans (Nat.mul_le_mul_left _ (pairs_card_le_extremalNumber hc w hf))⟩
    calc w.terminals.card ≤ G.degree w.u + G.degree w.v := w.card_aux_le_degree_add
      _ ≤ K*d + K*d := Nat.add_le_add (hdeg _).2 (hdeg _).2
      _ = _ := (two_mul _).symm

end Erdos571.Work.Pattern
