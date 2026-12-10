import Submission.TokenLogFinish
import Submission.TokenMoments
import Submission.TokenMacroBridge
import Submission.TokenLogStages

/-! # Four-equidistant-vertices counterexample via exact circle perturbations -/

namespace TokenLogFull
open Complex TokenMacro

theorem witness : TokenFinish.HasWitness := by
  obtain ⟨p⟩ := TokenMoments.exists_data
  have hm (k : ℝ) (l : Fin 6) : TokenMacro.curv k l = TokenMoments.curv k l := by
    fin_cases l <;> rfl
  refine TokenLogFinish.finish (ratio p.k) (slope p.k) p.d (TokenMoments.height p.k p.D p.d)
    (TokenLogStages.radius p.k p.D) (ratio_ne p.k) (TokenMacroBridge.cross_log p.k_pos p.k_lt)
    p.sep ?_
  intro j
  simpa only [TokenMoments.height,hm,TokenLogStages.corr,TokenMoments.corr,TokenMoments.low,
    TokenPhysical.expo,TokenCircle.expo] using TokenLogStages.stages p.k p.D (p.d j) p.k_pos p.k_lt
      (p.sum_d j) (by simpa only [hm] using p.sum_energy j) (p.simple j)

end TokenLogFull
