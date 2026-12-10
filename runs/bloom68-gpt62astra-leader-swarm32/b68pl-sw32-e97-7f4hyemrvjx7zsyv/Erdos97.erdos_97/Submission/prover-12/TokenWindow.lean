import Submission.TokenProduct
import Submission.TokenLabels
import Submission.TokenFinish

/-! # Extracting a common small parameter and the resulting token-site witness -/

open Filter TokenLabels
open scoped ComplexConjugate Topology

namespace TokenWindow

/-- Product sites for one family of stage factors. -/
noncomputable abbrev sites (g : Token → Color → ℂ) (x : Label) : ℂ :=
  TokenProduct.eval (assign x) g

/-- The form supplied by both the exponential and rational physical charts. -/
def Axes (p : Label → ℂ) : Prop := ∃ u v : Label → ℝ, ∀ i j, i ≠ j →
  u i * (p j).re + v i * (p j).im < u i * (p i).re + v i * (p i).im

/-- Once the stages close for each token, a move multiplies the whole site by the
moved token's factor at the active color. -/
theorem advance (g : Token → Color → ℂ) (hcl : ∀ j, ∏ c, g j c = 1)
    (x : Label) (k : Fin 4) :
    sites g (move x k) = sites g x * g (moveToken x k) (act x) := by
  apply TokenLabels.prod_move (fun j c ↦ ∏ l ∈ Finset.Iio c, g j l)
  exact TokenProduct.prefix_next (m := 5) _ (hcl _) _

/-- Extract a plane witness at one parameter value. No separate hypotheses of nonzero
sites or positive radius are needed: exposure and the change of active color imply
strictly positive displacement. -/
theorem certificate (g : Token → Color → ℂ) (r : Color → ℝ)
    (hcl : ∀ j, ∏ c, g j c = 1) (hn : ∀ j c, ‖g j c - 1‖ = r c)
    (ha : Axes (sites g)) : TokenFinish.HasWitness := by
  classical
  rcases ha with ⟨u,v,hs⟩
  let p := sites g
  have hsep (i : Label) : ∃ n : ℂ, ∀ j, i ≠ j → (conj n * p j).re < (conj n * p i).re := by
    refine ⟨⟨u i, v i⟩, ?_⟩
    intro j hj
    simpa [Complex.mul_re,p] using hs i j hj
  have hp : Function.Injective p := by
    intro i j h
    by_contra hij
    obtain ⟨w,hw⟩ := hsep i
    simpa only [h, lt_self_iff_false] using hw j hij
  have heq (i : Label) (k : Fin 4) : ‖p (move i k) - p i‖ = ‖p i‖ * r (act i) := by
    have h : p (move i k) - p i = p i * (g (moveToken i k) (act i) - 1) := by
      rw [show p (move i k) = _ from advance g hcl i k]; ring
    rw [h, norm_mul, hn]
  apply TokenFinish.counterexample p hsep move move_injective (fun i ↦ ‖p i‖ * r (act i)) _ heq
  intro i
  rw [← heq i 0]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne (fun eq ↦ next_ne _ (congrArg act eq))))

/-- The common small parameter for every factor equality and all exposure inequalities
exists on any nontrivial filter. Use `F := 𝓝[>] 0` for the construction. -/
theorem eventually_certificate {E : Type*} (F : Filter E) [F.NeBot]
    (g : E → Token → Color → ℂ) (r : E → Color → ℝ)
    (hcl : ∀ j, ∀ᶠ e in F, ∏ c, g e j c = 1)
    (hn : ∀ j c, ∀ᶠ e in F, ‖g e j c - 1‖ = r e c)
    (ha : ∀ᶠ e in F, Axes (sites (g e))) : TokenFinish.HasWitness := by
  have allCl := eventually_all.mpr hcl
  have allNorm := eventually_all.mpr fun j ↦ eventually_all.mpr (hn j)
  obtain ⟨e, he, hc, heq⟩ := (ha.and (allCl.and allNorm)).exists
  exact certificate (g e) (r e) hc heq he

end TokenWindow
