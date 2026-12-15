import Submission.X.Hyperbola
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}
namespace Pole

private lemma cosh_diff (t T : ℝ) : cosh T - cosh t = (T-t) * secant t T := by
  rw [secant, ← mul_div_assoc, eq_div_iff (add_pos (coshPos T) (coshPos t)).ne']
  linear_combination coshSq T - coshSq t

private lemma tCos_mul (t : ℝ) : tCos t * cosh t = t :=
  div_mul_cancel₀ _ (coshPos t).ne'

lemma arc_slope {t T : ℝ} :
    tCos T - tCos t = (T-t) * ((1 - tCos t * secant t T)/cosh T) := by
  rw [← mul_div_assoc, eq_div_iff (coshPos T).ne']
  linear_combination tCos_mul T - tCos_mul t - tCos t * cosh_diff t T

lemma sec_diff {t T : ℝ} :
    secant t T - tCos t = (T-t) * ((1 - tCos t * secant t T)/(cosh T+cosh t)) := by
  have hn := (add_pos (coshPos T) (coshPos t)).ne'
  have hs : secant t T * (cosh T + cosh t) = T + t := div_mul_cancel₀ _ hn
  rw [← mul_div_assoc, eq_div_iff hn]
  linear_combination hs - 2 * tCos_mul t - tCos t * cosh_diff t T

lemma proj_diff {u v : Touch l} (hp : Correct z p) (d : Row l p) (huv : V₀ u ≠ V₀ v)
    (hx : ∀ f : Touch l, Tendsto (fun i => (t₀ p f i - t₀ p u i) / h₀ d u i) z.U (𝓝 0)) (f : Touch l) :
    Tendsto (fun i => (projected p u v f i - t₀ p f i) / h₀ d u i) z.U (𝓝 0) := by
  have hr := ((vel hp f).sub (vel hp u)).div ((vel hp v).sub (vel hp u))
    (sub_ne_zero.mpr huv.symm)
  have h := (hx f).neg.add ((hx v).mul hr)
  rw [neg_zero, zero_mul, add_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  have he (x y w X Y W r : ℝ) :
      -((w-x)/r) + (y-x)/r * ((W-X)/(Y-X)) =
        (x - (y-x)/(Y-X)*X + (y-x)/(Y-X)*W - w)/r := by ring
  exact he (t₀ p u i) (t₀ p v i) (t₀ p f i) (v₀ p u i) (v₀ p v i) (v₀ p f i) (h₀ d u i)

end Pole
end Erdos104.Flex
