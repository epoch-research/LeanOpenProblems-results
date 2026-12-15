import Submission.H.Axis

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

namespace FormAux

lemma tent_local (x y r u : ℝ) (hy : |y-x| ≤ 1) :
    |tent y r u - tent x r u| ≤ |y-x| * tent x (r+2) u := by
  by_cases hu : |u-x| ≤ r+1
  · have hm : 1 ≤ tent x (r+2) u := le_max_of_le_right (by linarith)
    refine le_trans ?_ (le_mul_of_one_le_right (abs_nonneg _) hm)
    simpa only [tent, abs_sub_comm y u, abs_sub_comm x u] using tent_dist u r y x
  · have h₁ : tent y r u = 0 := max_eq_left (sub_nonpos.mpr (by linarith [abs_sub_le u y x]))
    have h₂ : tent x r u = 0 := max_eq_left (sub_nonpos.mpr (by linarith))
    rw [h₁, h₂, sub_self, abs_zero]
    exact mul_nonneg (abs_nonneg _) (le_max_left _ _)

lemma abs_mono {f g k : Line z → ℝ} {u v w : ℝ} (hf : Z.Sum f u) (hg : Z.Sum g v)
    (hk : Z.Sum k w) (h : ∀ t, |f t - g t| ≤ k t) : |u - v| ≤ w := by
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  exact ⟨hf.mono (hk.add hg) fun t => sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h t)).1,
    hg.mono (hk.add hf) fun t => sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h t)).2⟩

lemma fund (l : Line z) (x r : ℝ) (hr : 0 < r) :
    Z.Sum (Z.cone l x r (fun _ => 1)) (l.θ x r) := by
  simpa only [mul_one] using l.fund x r hr

lemma cont (l : Line z) (r : ℝ) (hr : 0 < r) : Continuous fun x => l.θ x r := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  change Tendsto (fun y => l.θ y r) (𝓝 x) (𝓝 (l.θ x r))
  apply tendsto_iff_dist_tendsto_zero.2
  have ht : Tendsto (fun y => |y-x| * l.θ x (r+2)) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y => |y-x| * l.θ x (r+2)) := by fun_prop
    simpa using hc.tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  rw [Real.dist_eq]
  refine abs_mono (fund l y r hr) (fund l x r hr)
    ((fund l x (r+2) (by linarith)).mul |y-x|) fun t => ?_
  by_cases h : l.role = t.role
  · simp [Z.cone, h]
  · simpa [Z.cone, h] using tent_local x y r (l.inter t) hy.le

lemma quadratic (l : Line z) (he : ∀ x r : ℝ, 0 < r → l.θ x r = l.θ 0 r)
    (r : ℝ) (hr : 0 < r) : l.θ 0 r = l.θ 0 1 * r^2 := by
  -- Extend by zero so the refinement also applies when the step equals the radius.
  let f (s : ℝ) := if 0 < s then l.θ 0 s else 0
  have hf (x s : ℝ) : Z.Sum (Z.cone l x s (fun _ => 1)) (f s) := by
    dsimp only [f]
    split
    · rename_i hs
      rw [← he x s hs]
      exact fund l x s hs
    · rename_i hs
      refine Z.Sum.zero.cong fun t => ?_
      have ht : tent x s (l.inter t) = 0 :=
        max_eq_left (sub_nonpos.mpr ((le_of_not_gt hs).trans (abs_nonneg _)))
      simp [Z.cone, ht]
  have hm : MonotoneOn f (Set.Ici 0) := by
    intro s _ u _ hsu
    refine (hf 0 s).mono (hf 0 u) fun t => ?_
    by_cases ht : l.role = t.role
    · simp [Z.cone, ht]
    · simp only [Z.cone, if_neg ht, mul_one, tent]
      exact max_le_max le_rfl (sub_le_sub_right hsu _)
  have hq (s h : ℝ) (hh : 0 < h) (hs : h ≤ s) :
      f (s+h) + f (s-h) = 2*f s + 2*f h := by
    rw [two_mul (f h), ← add_assoc]
    refine ((hf 0 (s+h)).add (hf 0 (s-h))).eq
      ((((hf 0 s).mul 2).add (hf (0+s) h)).add (hf (0-s) h)) fun t => ?_
    by_cases ht : l.role = t.role
    · simp [Z.cone, ht]
    · simpa [Z.cone, ht] using tent_refine (x := 0) (y := l.inter t) hh hs
  simpa [f, hr] using tent_sq f hm (by simp [f]) hq hr

end FormAux

theorem smooth {l : Line z} (hn : ∃ x r : ℝ, 0 < r ∧ 0 < l.θ x r) : Smooth l.θ := by
  refine ⟨fun x _ hr => l.nonneg x hr, hn, FormAux.cont l, ?_⟩
  intro he
  have hq (x r : ℝ) (hr : 0 < r) : l.θ x r = l.θ 0 1 * r^2 :=
    (he x r hr).trans (FormAux.quadratic l he r hr)
  refine ⟨?_, hq⟩
  obtain ⟨x, r, hr, hp⟩ := hn
  rw [hq x r hr] at hp
  exact pos_of_mul_pos_left hp (sq_nonneg _)

end Erdos104.H
