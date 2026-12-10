import Submission.Physical7
import Submission.TokenMove
import Submission.TokenFinishFlow

/-! # Concluding the six-stage construction from the per-token logarithmic realizations -/

namespace TokenLogFinish

open TokenLabels TokenProduct TokenPhysical Complex Filter Topology

noncomputable abbrev base (b : Color → ℂ) (i : Label) : ℂ :=
  eval (assign i) (fun _ => b)

/-- Per-token circle realizations and separation of the limiting jets suffice for an
actual finite family in strictly convex position with four equal distances per site. -/
theorem finish (b : Color → ℂ) (s : ℝ) (d h : Token → Color → ℝ) (r : ℝ → Color → ℝ)
    (hb : ∀ l, b l ≠ 0) (hcross : ∀ i j, base b j ≠ base b i →
      ((1+(s:ℂ)*I)*(base b j/base b i)).re < 1)
    (hsep : ∀ i j : Label, i ≠ j →
      jet (assign j) h - jet (assign i) h < (jet (assign j) d - jet (assign i) d)^2)
    (hreal : ∀ j : Token, ∃ u v : ℝ → Color → ℝ,
      (∀ l, Tendsto (fun e => u e l) (𝓝[>] 0) (𝓝 (d j l))) ∧
      (∀ l, Tendsto (fun e => v e l) (𝓝[>] 0) (𝓝 (h j l))) ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ), (∏ l, b l * exp (expo s e (u e l) (v e l))) = 1 ∧
        ∀ l, ‖b l * exp (expo s e (u e l) (v e l)) - 1‖ = r e l) :
    TokenFinish.HasWitness := by
  classical
  choose u v hu hv he using hreal
  let du := fun e j l => u j e l
  let dv := fun e j l => v j e l
  let g := fun e j l => b l * exp (expo s e (du e j l) (dv e j l))
  let P := fun e (i : Label) => eval (assign i) (g e)
  have hU (i : Label) := tendsto_jet (𝓝[>] (0 : ℝ)) (assign i) du d hu
  have hV (i : Label) := tendsto_jet (𝓝[>] (0 : ℝ)) (assign i) dv h hv
  have hchart (e : ℝ) (i : Label) : P e i = base b i * exp (expo s e
      (jet (assign i) (du e)) (jet (assign i) (dv e))) := by
    have eform (t z : ℝ) : expo s e t z = (e:ℂ)*((s:ℂ)+I)*(t:ℂ) +
        (((1+s^2)*e^2/2 : ℝ):ℂ)*(z:ℂ) := by unfold expo; push_cast; ring
    rw [eform]
    apply eval_fac
    intro j l
    dsimp only [g]
    rw [eform]
  have haxes := eventually_axes s (base b) P (fun i => jet (assign i) d)
    (fun i => jet (assign i) h) (fun e i => jet (assign i) (du e))
    (fun e i => jet (assign i) (dv e)) (fun i => eval_ne_zero _ _ (fun _ l => hb l))
    hU hV hcross (fun i j hne _ => hsep i j hne) (Eventually.of_forall hchart)
  refine TokenFinish.eventually_uv P move move_injective (fun e i k => g e (moveToken i k) (act i))
      (fun e i => r e (act i)) haxes ?_ ?_
  · intro i k
    filter_upwards [eventually_all.mpr he] with e h
    exact eval_move _ (fun j => (h j).1) i k
  · intro i k
    exact (he (moveToken i k)).mono (fun _ h => h.2 (act i))

end TokenLogFinish
