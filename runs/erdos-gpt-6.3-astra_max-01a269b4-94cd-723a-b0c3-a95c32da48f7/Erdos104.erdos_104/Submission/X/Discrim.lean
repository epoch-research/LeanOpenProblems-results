import Submission.X.Hyperbola
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}
namespace Pole

lemma discrim {a b t : ℝ} (h : arcEq a b t) :
    sine a b t ^ 2 = rad2 a b * (1 - rad2 a b/4) := by
  rw [sine, div_pow, div_eq_iff (pow_ne_zero _ (coshPos t).ne')]
  unfold arcEq rad2 at h
  unfold rad2
  have h₂ := congrArg (fun x : ℝ => x^2) h
  linear_combination -h₂ - (a^2 + b^2) * coshSq t

lemma absc {a b t : ℝ} (h : arcEq a b t) :
    tCos t * rad2 a b = a * rad2 a b / 2 - b * sine a b t := by
  rw [tCos, sine, eq_sub_iff_add_eq, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div,
    div_eq_iff (coshPos t).ne']
  unfold arcEq rad2 at h
  unfold rad2
  linear_combination a * h

lemma base_d {a b t : ℝ} (h : arcEq a b t) :
    a - tCos t * rad2 a b / 2 = sine a b t / cosh t := by
  unfold tCos sine
  unfold arcEq at h
  have hc := (coshPos t).ne'
  field_simp
  linear_combination 2*a * coshSq t + 2*t * h

lemma drift (d : Row l p) (hp : Correct z p) (u f : Touch l) :
    Tendsto (fun i => (S d f i - S d u i)/gapScale z i) z.U (𝓝 ((-d.v₀ + -d.v₀) * (V₀ f - V₀ u))) := by
  have hv : Tendsto (fun i => (offset p f i - offset p u i) / gapScale z i) z.U
      (𝓝 (V₀ f - V₀ u)) := by
    refine ((vel hp f).sub (vel hp u)).congr' (Eventually.of_forall fun i => ?_)
    change yAt p f i - yAt p u i = (offset p f i - offset p u i) / gapScale z i
    rw [offset, offset, ← mul_sub, mul_div_cancel_left₀ _ (gapPos z i).ne']
  have he := warp_sub (offset_zero hp f) (offset_zero hp u) hv
  refine (((off_lim hp d f).add (off_lim hp d u)).mul he).congr' (Eventually.of_forall fun i => ?_)
  change (b₀ d f i + b₀ d u i) * ((elev p f i - elev p u i) / gapScale z i) =
    (S d f i - S d u i) / gapScale z i
  rw [S, S, rad2, rad2, add_sub_add_left_eq_sub, sq_sub_sq, mul_div_assoc, b₀, b₀,
    sub_sub_sub_cancel_right]

end Pole
end Erdos104.Flex
