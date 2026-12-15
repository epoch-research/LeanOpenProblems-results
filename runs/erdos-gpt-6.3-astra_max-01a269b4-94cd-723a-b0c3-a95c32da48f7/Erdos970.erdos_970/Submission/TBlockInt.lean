import Submission.TDef

/-!
# Integration on a logarithmic block

With parent length `t` and child cutoff `v` the argument of the child
weight is `(t-v)/v`. The integral equations for `f` and `g` use this
argument as their variable. We switch to `v` on the block `[u/2,u]`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Set

namespace BlockAux
variable {b : Bool} {t u : ℝ}

/-- Left endpoint of the domain of the *child's* harmonic function. -/
def low (b : Bool) : ℝ := if b then 1 else 2

lemma double_le (hu : 0 < u) (hc : u ≤ cap b t) : 2 * u ≤ t := by
  cases b <;> simp [cap] at hc <;> linarith

lemma child_lower (hu : 0 < u) (hc : u ≤ cap b t) : low b ≤ t/u - 1 := by
  rw [le_sub_iff_add_le, le_div_iff₀ hu]
  cases b <;> simp [low, cap] at * <;> linarith

/-- Both integral equations, with the domain restriction expressed in terms
of the child. In the odd-parent case the starting point must be at least 3. -/
lemma law_diff {f g : ℝ → ℝ} (hl : Harm.Law f g) {a d : ℝ}
    (ha : low b ≤ a - 1) (had : a ≤ d) :
    hg f g b a - hg f g b d =
      ∫ s in (a-1)..(d-1), ((s+1)/s^2) * hg f g (!b) s := by
  cases b
  · change 2 ≤ a - 1 at ha
    exact hl.gint a d (by linarith) had
  · change 1 ≤ a - 1 at ha
    exact hl.fint a d (by linarith) had

/-- The Jacobian and the rational factor in the integral equation together
produce the weight `1 / ((t-v)^2 * v)` after division by `t^2`. The reversal
of the endpoints accounts for the negative sign of the derivative. -/
lemma change_vars (H : ℝ → ℝ) (hu : 0 < u) (h2 : 2*u ≤ t) :
    (∫ v in (u/2)..u, H (t/v-1) / (t-v)^2 / v) =
      (∫ s in (t/u-1)..(t/(u/2)-1), ((s+1)/s^2) * H s) / t^2 := by
  let σ := fun v : ℝ ↦ t/v - 1
  let σ' := fun v : ℝ ↦ -t/v^2
  let G := fun s : ℝ ↦ ((s+1)/s^2) * H s
  have ht : 0 < t := by linarith
  have hu2 : u/2 ≤ u := by linarith
  have hcont : ContinuousOn σ (uIcc (u/2) u) := by
    rw [uIcc_of_le hu2]
    exact (continuousOn_const.div (continuousOn_id' _)
      (fun v hv ↦ by linarith [hv.1])).sub continuousOn_const
  have hd : ∀ v ∈ Ioo (min (u/2) u) (max (u/2) u), HasDerivAt σ (σ' v) v := by
    rw [min_eq_left hu2, max_eq_right hu2]
    intro v hv
    have hv0 : v ≠ 0 := by linarith [hv.1]
    simpa only [σ, σ', zero_mul, mul_one, zero_sub] using
      (((hasDerivAt_const v t).fun_div (hasDerivAt_id' v) hv0).sub_const 1)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := G)
    hcont hd (fun v _ ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg v))
  calc
    _ = ∫ v in (u/2)..u, -((G ∘ σ) v * σ' v) / t^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hu2]
      intro v hv
      have hv0 : 0 < v := by linarith [hv.1]
      have htv : 0 < t - v := by linarith [hv.2]
      simp only [Function.comp_apply, G, σ, σ']
      rw [sub_add_cancel, div_sub_one hv0.ne']
      field_simp
    _ = (∫ s in σ u..σ (u/2), G s) / t^2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, hsub,
        intervalIntegral.integral_symm (σ u), neg_neg]

end BlockAux

/-- Integrating the kernel over one dyadic block gives exactly the change
in the parent weight. -/
theorem block_int {f g : ℝ → ℝ} (hl : Harm.Law f g) : BlockInt f g := by
  intro b t u hu hc
  have h2 := BlockAux.double_le hu hc
  have hd : t/u ≤ t/(u/2) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  rw [← sub_div, BlockAux.law_diff hl (BlockAux.child_lower hu hc) hd]
  exact BlockAux.change_vars (hg f g (!b)) hu h2

end E970.Tree
