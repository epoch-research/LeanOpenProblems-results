import Submission.Paint

/-! A color along a circular arc is excluded at every transverse unit neighbor. -/

open Set Filter Topology Metric
open scoped Real ComplexConjugate
noncomputable section
namespace HN

lemma dist_turn_sq (z : ℂ) (s : ℝ) :
    ‖z - turn s‖ ^ 2 = ‖z‖^2 + 1 - 2 * (z * conj (turn s)).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, turn_norm, one_pow]

lemma rim_deriv (x y : ℂ) (t : ℝ) :
    HasDerivAt (fun s => dist y (rim x s) ^ 2)
      (-2 * ((y - x) * conj (turn t)).im * (π/3)) t := by
  have hd := (hasDerivAt_id' t).mul_const (π/3)
  convert! (((hd.cos.const_mul (y-x).re).add (hd.sin.const_mul (y-x).im)).const_mul
    (2:ℝ)).const_sub (‖y-x‖^2 + 1) using 1
  · funext s
    rw [dist_eq_norm, rim, ← sub_sub, dist_turn_sq]
    simp only [Pi.add_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, turn_re, turn_im]
    ring
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, turn_re, turn_im]
    ring

lemma rim_deriv_ne {x y : ℂ} {t : ℝ} (h : dist y (rim x t) = 1)
    (hp : 0 < dist y x) (hl : dist y x < 2) :
    -2 * ((y - x) * conj (turn t)).im * (π/3) ≠ 0 := by
  let z := (y - x) * conj (turn t)
  have hn : z.re ^ 2 + z.im ^ 2 = dist y x ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, dist_eq_norm]
    simp [z]
  have hr : dist y x ^ 2 = 2 * z.re := by
    rw [rim, dist_eq_norm, ← sub_sub] at h
    rw [dist_eq_norm]
    have he := dist_turn_sq (y - x) t
    rw [h] at he
    dsimp [z]
    linarith
  have hi : z.im ≠ 0 := by
    intro hzi
    rw [hzi] at hn
    have h₁ : z.re < 2 := by nlinarith
    have h₂ : 0 < z.re := by nlinarith
    nlinarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) hi) (by positivity)

lemma rim_dist_pos {x : ℂ} {s t : ℝ} (h : t < s) (h' : s < t + 3) :
    0 < dist (rim x s) (rim x t) := by
  have hlt : Real.cos ((s-t)*(π/3)) < Real.cos 0 := by
    apply Real.strictAntiOn_cos <;> (try constructor) <;> nlinarith [Real.pi_pos]
  rw [Real.cos_zero] at hlt
  exact lt_of_le_of_ne dist_nonneg fun e => by
    have hh := dist_rim_sq x s t
    rw [← e] at hh
    linarith

namespace Paint
variable {S : Cover} {i j : C} {x y : ℂ} {s t : ℝ} (P : Paint S)
include P

lemma arc_excl (a : ∀ᶠ u in 𝓝 t, i ∈ pal S (rim x u))
    (h : dist y (rim x t) = 1) (hp : 0 < dist y x) (hl : dist y x < 2) : i ∉ pal S y := by
  intro hy
  obtain ⟨l,r,ht,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp a
  let U := Ioo l r
  have Hk := isPreconnected_Ioo.image (rim x) (s:=U) (continuous_rim x).continuousOn
  have hs : rim x '' U ⊆ S i := by rintro _ ⟨u,hu,rfl⟩; exact hsub hu
  have hf : U ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  apply rim_deriv_ne h hp hl
  by_cases H : ∃ u ∈ U, dist y (rim x u) < 1
  · obtain ⟨u,hu,hu'⟩ := H
    have he : IsLocalMax (fun s => dist y (rim x s)^2) t := by
      filter_upwards [hf] with v hv
      have hh : dist y (rim x v) ≤ 1 := le_of_not_gt fun gt =>
        P.crosses Hk hs (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) hu' gt hy
      rw [h]
      exact pow_le_pow_left₀ dist_nonneg hh _
    exact he.hasDerivAt_eq_zero (rim_deriv x y t)
  · push Not at H
    have he : IsLocalMin (fun s => dist y (rim x s)^2) t := by
      filter_upwards [hf] with v hv
      rw [h]
      exact pow_le_pow_left₀ zero_le_one (H v hv) _
    exact he.hasDerivAt_eq_zero (rim_deriv x y t)

lemma patch_disjoint (a : Patch S x t) (h : dist y (rim x t) = 1)
    (hp : 0 < dist y x) (hl : dist y x < 2) : Disjoint (pal S (rim x t)) (pal S y) :=
  Set.disjoint_left.mpr fun _ hi => P.arc_excl (a.mono fun _ he => he.symm ▸ hi) h hp hl

lemma patch_next (a : Patch S x t) :
    Disjoint (pal S (rim x t)) (pal S (rim x (t+1))) :=
  P.patch_disjoint a (dist_rim_next _ _) (by simp) (by simp)

lemma germ_mem_left (h : germ S x i j) : i ∈ pal S x :=
  (closure_minimal (fun _ hz => hz.1.1) (P.closed i)) h

lemma germ_mem_right (h : germ S x i j) : j ∈ pal S x :=
  (closure_minimal (fun _ hz => hz.1.2) (P.closed j)) h

lemma pure_excl (hi : i ∈ pal S x) (hj : j ∈ pal S x)
    (hx : pal S x ⊆ {i,j}) (h : dist y x = 1) : ¬pal S y ⊆ {i,j} := by
  intro hy
  obtain ⟨t, rfl⟩ := exists_rim h
  have a : ∀ᶠ u in 𝓝 t, pal S (rim x u) = {i,j} := by
    filter_upwards [(continuous_rim x).continuousAt.eventually (P.shrink (rim x t))] with u hu
    have sub := hu.trans hy
    have hi' := P.adj hi (dist_rim' x u)
    have hj' := P.adj hj (dist_rim' x u)
    grind
  have near : ∀ᶠ v in 𝓝 (t+3),
      pal S (rim (rim x t) v) ⊆ pal S x ∧ dist (rim (rim x t) v) x < 2 := by
    have hc := (continuous_rim (rim x t)).continuousAt (x := t+3)
    rw [ContinuousAt, show rim (rim x t) (t+3) = x by simp [rim]] at hc
    exact hc.eventually ((P.shrink x).and (ball_mem_nhds x (by norm_num : (0:ℝ) < 2)))
  have hq : ∀ᶠ v in 𝓝[>] (t+3), v ∈ Ioo (t+3) (t+3+1) := Ioo_mem_nhdsGT (by linarith)
  obtain ⟨v,⟨hv,hv'⟩,hs,hp⟩ := (hq.and (near.filter_mono nhdsWithin_le_nhds)).exists
  have hz := rim_dist_pos (x:=rim x t) (t:=t+3) hv (by linarith)
  rw [show rim (rim x t) (t+3) = x by simp [rim]] at hz
  obtain ⟨k,hk⟩ := P.covers (rim (rim x t) v)
  exact P.arc_excl (i:=k) (a.mono (fun _ eq => eq.symm ▸ hx (hs hk))) (dist_rim _ _) hz hp hk

lemma germ_excl (h : germ S x i j) (hne : i ≠ j) (hd : dist y x = 1) :
    ¬ pal S y ⊆ {i,j} := by
  intro hy
  have closer : ∀ᶠ z in 𝓝 x, pal S (y + (z-x)) ⊆ pal S y := by
    have hc : ContinuousAt (fun z => y + (z-x)) x := by fun_prop
    rw [ContinuousAt, show y + (x-x) = y by simp] at hc
    exact hc.eventually (P.shrink y)
  obtain ⟨z,⟨⟨hi,hj⟩,hn⟩,hs⟩ := ((mem_closure_iff_frequently.mp h).and_eventually closer).exists
  have hz : pal S z ⊆ {i,j} := by
    intro k hk
    by_contra hne'
    have hki : i ≠ k := fun e => hne' (by simp [e])
    have hkj : j ≠ k := fun e => hne' (by simp [e])
    exact hn ⟨i,j,k,hne,hkj,hki,hi,hj,hk⟩
  have he : dist (y + (z-x)) z = 1 := by
    simpa only [dist_eq_norm, show y + (z-x) - z = y-x by abel] using hd
  exact P.pure_excl hi hj hz he (hs.trans hy)

end Paint
end HN
