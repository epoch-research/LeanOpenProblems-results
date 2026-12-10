import Mathlib

/-! Two-step angular return map on displaced unit circles. -/

namespace HN.CirclePair
open Complex Real Set Filter Topology
open scoped ComplexConjugate

noncomputable section

/-- Angular parametrization of the unit circle. -/
def pt (θ : ℝ) : ℂ := Circle.exp θ
@[simp] theorem norm_pt (θ : ℝ) : ‖pt θ‖ = 1 := Circle.norm_coe _
theorem pt_ne (θ : ℝ) : pt θ ≠ 0 := fun h ↦ by simpa [h] using norm_pt θ
@[simp] theorem pt_add (x y : ℝ) : pt (x+y) = pt x * pt y := by simp [pt]
@[simp] theorem pt_zero : pt 0 = 1 := by simp [pt]
@[simp] theorem pt_re (θ : ℝ) : (pt θ).re = Real.cos θ := by simp [pt, Circle.coe_exp]
@[simp] theorem pt_im (θ : ℝ) : (pt θ).im = Real.sin θ := by simp [pt, Circle.coe_exp]
@[fun_prop] theorem pt_cont : Continuous pt := by unfold pt; fun_prop

/-- Unit intersections of circles of distinct centers come in opposite pairs about their midpoint. -/
theorem unitPair_sum {z a b : ℂ} (hz : z ≠ 0) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hza : ‖a-z‖ = 1) (hzb : ‖b-z‖ = 1) (hne : a ≠ b) : a+b=z := by
  have poly (w : ℂ) (hw : ‖w‖ = 1) (hwz : ‖w-z‖ = 1) :
      conj z * w^2 - (conj z*z)*w + z = 0 := by
    have hw' : w * conj w = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq,hw]
    have hz' : (w-z) * (conj w - conj z) = 1 := by
      rw [← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hwz]; norm_num
    linear_combination (-w)*hz' + (w-z)*hw'
  have hf : conj z * (a-b) * (a+b-z) = 0 := by
    linear_combination (poly a ha hza) - (poly b hb hzb)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (mul_ne_zero (by simpa using hz) (sub_ne_zero.mpr hne)))

theorem unitPair_three {z a b c : ℂ} (hz : z ≠ 0) (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hza : ‖a-z‖=1) (hzb : ‖b-z‖=1) (hzc : ‖c-z‖=1) : a=b ∨ a=c ∨ b=c := by
  by_cases h : a=b; exact Or.inl h
  by_cases k : a=c; exact Or.inr (Or.inl k)
  exact Or.inr (Or.inr (add_left_cancel ((unitPair_sum hz ha hb hza hzb h).trans
    (unitPair_sum hz ha hc hza hzc k).symm)))

/-- The first vertex on the second shell in the positive (equilateral-limit) direction. -/
def b (d : ℂ) (θ : ℝ) : ℝ := θ + (1-d/pt θ).arg + Real.arccos (‖1-d/pt θ‖/2)

theorem b_edge {d : ℂ} (hd : ‖d‖ < 1) (θ : ℝ) : ‖pt (b d θ) - (pt θ-d)‖ = 1 := by
  let a := 1-d/pt θ
  let φ := Real.arccos (‖a‖/2)
  have ha : pt θ-d = pt θ*a := by dsimp [a]; field_simp [pt_ne]
  have hr : ‖a‖ ≤ 2 := calc
    ‖a‖ ≤ ‖(1:ℂ)‖ + ‖d/pt θ‖ := norm_sub_le ..
    _ ≤ 2 := by simp; linarith
  have hp : (‖a‖ : ℂ) * pt a.arg = a := Complex.norm_mul_exp_arg_mul_I a
  have hc : Real.cos φ = ‖a‖/2 := Real.cos_arccos (by linarith [norm_nonneg a]) (by linarith)
  have he : pt (b d θ) - (pt θ-d) = pt θ*pt a.arg*(pt φ - (‖a‖ : ℂ)) := by
    simp only [b, pt_add, ha]; change pt θ*pt a.arg*pt φ - pt θ*a = _
    linear_combination -pt θ * hp.symm
  rw [he, norm_mul, norm_mul, norm_pt, norm_pt, one_mul, one_mul]
  have hs := Complex.normSq_sub (pt φ) (‖a‖ : ℂ)
  simp [Complex.normSq_eq_norm_sq, hc] at hs
  nlinarith [norm_nonneg (pt φ - (‖a‖ : ℂ))]

@[simp] theorem b_zero (θ : ℝ) : b 0 θ = θ + π/3 := by
  simp only [b,zero_div,sub_zero,Complex.arg_one,add_zero,norm_one]
  rw [Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) Real.cos_pi_div_three.symm]

theorem b_contAt {d : ℂ} (hd : ‖d‖ < 1) (θ : ℝ) :
    ContinuousAt (fun q : ℂ × ℝ => b q.1 q.2) (d,θ) := by
  have h : ContinuousAt (fun q : ℂ × ℝ => 1-q.1/pt q.2) (d,θ) := by fun_prop (disch := simp [pt_ne])
  have ha : 1-d/pt θ ∈ Complex.slitPlane := by
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one
      (z := -(d/pt θ)) (by simpa using hd)
  have hh : ContinuousAt Complex.arg ((fun q : ℂ × ℝ => 1-q.1/pt q.2) (d,θ)) := Complex.continuousAt_arg ha
  exact (continuousAt_snd.add (hh.comp_of_eq h rfl)).add (Real.continuous_arccos.continuousAt.comp (h.norm.div_const 2))

/-- Return to the original shell in two unit steps, removing the limiting turn. -/
def g (d : ℂ) (θ : ℝ) : ℝ := b (-d) (b d θ) - 2*(π/3)

@[simp] theorem g_zero (θ : ℝ) : g 0 θ = θ := by simp [g]; ring

theorem g_contAt {d : ℂ} (hd : ‖d‖ < 1) (θ : ℝ) :
    ContinuousAt (fun q : ℂ × ℝ => g q.1 q.2) (d,θ) := by
  have h : ContinuousAt (fun q : ℂ × ℝ => (-q.1,b q.1 q.2)) (d,θ) :=
    continuousAt_fst.neg.prodMk (b_contAt hd θ)
  have hb : ContinuousAt (fun q : ℂ × ℝ => b q.1 q.2) ((fun q : ℂ × ℝ => (-q.1,b q.1 q.2)) (d,θ)) := b_contAt (by simpa using hd) _
  exact (hb.comp_of_eq h rfl).sub continuousAt_const

theorem b_continuous {d : ℂ} (hd : ‖d‖ < 1) : Continuous (b d) := by
  rw [continuous_iff_continuousAt]; intro θ
  exact (b_contAt hd θ).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl

theorem g_continuous {d : ℂ} (hd : ‖d‖ < 1) : Continuous (g d) := by
  rw [continuous_iff_continuousAt]; intro θ
  exact (g_contAt hd θ).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl

theorem pt_injOn {a b : ℝ} (h : b-a < 2*π) : InjOn pt (Icc a b) := by
  intro r hr s hs he
  exact Circle.exp_injOn_Icc h hr hs (Subtype.ext he)

theorem add_rot120 (θ : ℝ) : pt θ + pt (θ+2*(π/3)) = pt (θ+π/3) := by
  have h : 1 + pt (2*(π/3)) = pt (π/3) := by
    apply Complex.ext <;> simp [two_mul, Real.cos_pi_div_three,
      Real.sin_pi_div_three] <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  simp only [pt_add]; linear_combination pt θ * h

theorem pt_rot120_ne (θ : ℝ) : pt θ ≠ pt (θ+2*(π/3)) := by
  have h := pt_injOn (a := θ) (b := θ+2*(π/3)) (by linarith [Real.pi_pos])
  exact fun e ↦ (by linarith [Real.pi_pos] : θ ≠ θ+2*(π/3))
    (h ⟨le_rfl,by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos],le_rfl⟩ e)

theorem fixed_intersection {d : ℂ} (hd : ‖d‖ < 1) {θ : ℝ} (hf : g d θ = θ) :
    ‖pt (θ+π/3) - d‖ = 1 := by
  let x := pt θ
  let w := pt (θ + 2*(π/3))
  let y := d+pt (b d θ)
  have hw : b (-d) (b d θ) = θ + 2*(π/3) := by unfold g at hf; linarith
  have hxw : w-x≠0 := sub_ne_zero.mpr (pt_rot120_ne θ).symm
  have hy : y ≠ 0 := by
    intro he
    have he' : d = -pt (b d θ) := eq_neg_of_add_eq_zero_left he
    have hnorm := congrArg norm he'; simp only [norm_neg,norm_pt] at hnorm; linarith
  have hyx : ‖y-x‖ = 1 := by
    convert b_edge hd θ using 2; dsimp [x,y]; abel
  have hyw : ‖y-w‖ = 1 := by
    have h := b_edge (d := -d) (by simpa using hd) (b d θ)
    rw [hw, show pt (b d θ) - -d = y by dsimp [y]; abel] at h
    rwa [norm_sub_rev] at h
  have hs := unitPair_sum (z := w-x) (a := y-x) (b := -x) hxw hyx
      (by simp [x]) (by convert hyw using 2; abel) (by rw [show -x-(w-x)=-w by abel,norm_neg]; exact norm_pt _)
      (by intro h; apply hy; rw [sub_eq_iff_eq_add.mp h]; simp)
  have hyt : y = pt (θ + π/3) := by rw [← add_rot120]; change y=x+w; linear_combination hs
  rw [← hyt]; simp [y]

theorem three_fixed_exp {d : ℂ} (hd : ‖d‖ < 1) (hd0 : d ≠ 0) {x y z : ℝ}
    (h1 : g d x=x) (h2 : g d y=y) (h3 : g d z=z) :
    Circle.exp x=Circle.exp y ∨ Circle.exp x=Circle.exp z ∨ Circle.exp y=Circle.exp z := by
  have he {s t : ℝ} (h : pt (s+π/3)=pt (t+π/3)) : Circle.exp s=Circle.exp t := by
    simp only [pt_add] at h
    exact Subtype.ext (mul_right_cancel₀ (pt_ne _) h)
  exact (unitPair_three hd0 (norm_pt _) (norm_pt _) (norm_pt _)
    (fixed_intersection hd h1) (fixed_intersection hd h2) (fixed_intersection hd h3)).imp he (Or.imp he he)

theorem g_close {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ d : ℂ in 𝓝 0, ∀ x∈K, |g d x-x| ≤ ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro x _
  have h : ContinuousAt (fun z : ℂ×ℝ => |g z.1 z.2-z.2|) (0,x) :=
    ((g_contAt (d := 0) (by simp) x).sub continuousAt_snd).abs
  exact (h.eventually_lt (g := fun _ => ε) continuousAt_const (by simpa using he)).mono (fun _ hh => hh.le)

end
end HN.CirclePair
