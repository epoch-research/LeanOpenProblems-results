import Submission.Frame
import Submission.Phase

/-! # Realization of a balanced frame in two facing arcs -/

open scoped RealInnerProductSpace Topology EuclideanGeometry
open Filter EuclideanGeometry

namespace E97

noncomputable section

/-- Polar coordinates, allowing a negative signed radius for the opposite cap. -/
def polar (r a : ℝ) : ℝ² := !₂[r * Real.cos a, r * Real.sin a]

theorem polar_inner (r a s b : ℝ) : ⟪polar r a, polar s b⟫ =
    r * (s * Real.cos (b - a)) := by
  simp [polar, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  ring

theorem polar_self (r a : ℝ) : ⟪polar r a, polar r a⟫ = r^2 := by
  rw [polar_inner]; simp [sq]

theorem polar_norm_sq (r a : ℝ) : ‖polar r a‖^2 = r^2 := by
  rw [← real_inner_self_eq_norm_sq, polar_self]

theorem polar_neg (r a : ℝ) : polar (-r) a = -polar r a := by
  ext i
  fin_cases i <;> simp [polar]

theorem exposed_of_equal_norm {v w : ℝ²} (h : ‖v‖^2 = ‖w‖^2) (hne : v ≠ w) :
    ⟪v,w⟫ < ⟪v,v⟫ := by
  have hp : 0 < ‖v-w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, ← h] at hp
  rw [real_inner_self_eq_norm_sq]
  linarith

theorem radius_pos_near (h : ℝ) : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < radius h e := by
  have hc : ContinuousAt (radius h) 0 := by unfold radius; fun_prop
  exact hc.tendsto.eventually_const_lt (by norm_num [radius])

theorem same_radius_of_polar_eq {h k e a b : ℝ} (he : e ≠ 0)
    (hh : 0 < radius h e) (hk : 0 < radius k e)
    (hp : polar (radius h e) a = polar (radius k e) b) : h = k := by
  have h1 : (radius h e)^2 = (radius k e)^2 := by
    rw [← polar_norm_sq _ a, hp, polar_norm_sq]
  have h2 : radius h e = radius k e := by nlinarith
  unfold radius at h2
  apply mul_left_cancel₀ (pow_ne_zero 2 he) (b := h) (c := k)
  linarith

section Angles
variable (A : Palette)

def angle (w : Multiset (A.T × A.C)) (e : ℝ) : ℝ :=
  (w.map (fun u => phase (A.ht u.1) (A.hc u.2) (A.xt u.1 - A.xc u.2) e)).sum

@[simp] theorem angle_zero (w) : angle A w 0 = 0 := by
  induction w using Multiset.induction_on with
  | empty => simp [angle]
  | cons v s ih => simp [angle, phase_zero]

theorem angle_deriv (w) : HasDerivAt (angle A w)
    ((w.map (fun u => A.xt u.1 - A.xc u.2)).sum) 0 := by
  induction w using Multiset.induction_on with
  | empty =>
    exact hasDerivAt_const (x := (0:ℝ)) (0:ℝ)
  | cons u s ih =>
    convert! (phase_deriv (A.ht u.1) (A.hc u.2) (A.xt u.1 - A.xc u.2)).add ih using 1 <;> simp [funext_iff, angle]

end Angles

variable {A : Palette} (F : Frame A)

def posPoint (p : F.P) (e : ℝ) : ℝ² :=
  polar (radius (-A.hc (F.c p)) e) (angle A (F.wp p) e)

def negPoint (q : F.Q) (e : ℝ) : ℝ² :=
  -polar (radius (A.ht (F.t q)) e) (angle A (F.wq q) e)

def loc : F.P ⊕ F.Q → ℝ → ℝ² := Sum.elim (posPoint F) (negPoint F)

theorem bar_at (p : F.P) (q : F.Q) (hinc : ∃ j, A.fac (F.t q) j = F.c p)
    (hword : F.wp p = (F.t q, F.c p) ::ₘ F.wq q) :
    ∀ᶠ e in 𝓝 (0 : ℝ), dist (posPoint F p e) (negPoint F q e) = 1 := by
  obtain ⟨j, hj⟩ := hinc
  have hh := A.step (F.t q) j
  rw [hj] at hh
  filter_upwards [phase_bar _ _ _ hh] with e he
  have hang : angle A (F.wp p) e =
      phase (A.ht (F.t q)) (A.hc (F.c p)) (A.xt (F.t q)-A.xc (F.c p)) e +
        angle A (F.wq q) e := by rw [hword]; simp [angle]
  have hd : (dist (posPoint F p e) (negPoint F q e))^2 = 1 := by
    rw [dist_eq_norm, posPoint, negPoint, ← polar_neg, norm_sub_sq_real,
      polar_norm_sq, polar_norm_sq, polar_inner, hang, sub_add_eq_sub_sub_swap, sub_self,
      zero_sub, Real.cos_neg]
    linarith only [he] -- multiplication order is immaterial
  nlinarith [dist_nonneg (x := posPoint F p e) (y := negPoint F q e)]

end
end E97
