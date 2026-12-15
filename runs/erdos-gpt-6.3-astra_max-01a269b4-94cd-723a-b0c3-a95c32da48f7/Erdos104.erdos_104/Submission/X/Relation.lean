import Submission.X.Jet
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical

lemma implicit_jet {a b t : ℝ} (ha : |a| < 1) (he : arcEq a b t) :
    jets (b - (1-wall a)) (-a * t / wall a) (coeffA (wall a) (cosh t)) (coeffB (wall a) (cosh t)) := by
  let c := wall a
  let r := cosh t
  let G := b - (1-c)
  have h : 0 < 1 - a^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one a).mpr ha)
  have hc : 0 < c := Real.sqrt_pos.mpr h
  have hr : 0 < r := coshPos t
  have hc2 : c^2 = 1 - a^2 := Real.sq_sqrt h.le
  have hG : c*G = -a*t + (r-1)*(1-c)*(1+G) + r*G^2/2 := by
    change a*t + b = r * (a^2 + b^2) / 2 at he
    dsimp only [G]
    linear_combination he + r/2 * hc2
  have hZ : (-a*t/c)^2 * coeffA c r = (r-1)*(1-c)/c := by
    have ha2 : (1-c)*(1+c) = a^2 := by linear_combination -hc2
    have ht2 : (r-1)*(r+1) = t^2 := by linear_combination coshSq t
    rw [div_pow, mul_pow, neg_sq, ← ha2, ← ht2]
    unfold coeffA
    field_simp
  change G = -a*t/c + (-a*t/c)^2 * coeffA c r * (1+G) + coeffB c r * G^2
  rw [hZ]
  unfold coeffB
  apply mul_left_cancel₀ hc.ne'
  rw [hG]
  field_simp

end Erdos104.Flex
