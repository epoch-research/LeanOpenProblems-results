import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

/-!
# An exact lens expansion on two unit circumferences with close centers

In reindexed coordinates `L u = u`, `R v = d-v` a mixed unit edge means
`‖d-u-v‖ = 1`. A branch `v = exp(i*(t+gap d t))` is defined using a quadratic
in `tan(gap/2)`. `expands_interval` proves that for `-y ≤ x < y ≤ π/2`
it transfers the occupied arc `(x,y)` to a strictly longer arc. Rotating any
component of length ≤ π/3 by a multiple of 120° and, if necessary, reflecting,
always puts it in this position. The reflected branch is given as well.
-/

set_option autoImplicit false

noncomputable section
open Set Real
namespace ShellLens10

private def a (d : ℝ) : ℝ := 1 - d^2
private def b (d t : ℝ) : ℝ := 2 * d * sin t
private def c (d t : ℝ) : ℝ := d^2 + 3 - 4 * d * cos t
private def z (d t : ℝ) : ℝ := (b d t + √((b d t)^2 + a d * c d t)) / a d
/-- Forward angular gap of a mixed unit edge. Always strictly between zero and π here. -/
def gap (d t : ℝ) : ℝ := 2 * arctan (z d t)

private theorem a_pos {d : ℝ} (hd : 0 < d) (h'd : d < 1) : 0 < a d := by
  dsimp [a]; nlinarith [mul_pos (sub_pos.mpr h'd) (by linarith : 0 < 1+d)]
private theorem c_pos {d : ℝ} (hd : 0 < d) (h'd : d < 1) (t : ℝ) : 0 < c d t := by
  dsimp [c]; nlinarith [mul_nonneg hd.le (sub_nonneg.mpr (cos_le_one t)),
    mul_pos (sub_pos.mpr h'd) (by linarith : 0 < 3-d)]
private theorem z_pos {d : ℝ} (hd : 0 < d) (h'd : d < 1) (t : ℝ) : 0 < z d t := by
  have hp := mul_pos (a_pos hd h'd) (c_pos hd h'd t)
  have hs : |b d t| < √((b d t)^2 + a d * c d t) := by
    apply (sq_lt_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    rw [sq_abs, sq_sqrt (by positivity)]; linarith
  apply div_pos _ (a_pos hd h'd); linarith [neg_abs_le (b d t)]
private theorem z_equation {d : ℝ} (hd : 0 < d) (h'd : d < 1) (t : ℝ) :
    a d * (z d t)^2 - 2 * b d t * z d t = c d t := by
  have ha := a_pos hd h'd
  have hp := mul_pos ha (c_pos hd h'd t)
  have hz : a d * z d t - b d t = √((b d t)^2 + a d * c d t) := by
    unfold z; field_simp [ha.ne']; ring
  apply mul_left_cancel₀ ha.ne' (b := a d * (z d t)^2 - 2 * b d t * z d t) (c := c d t)
  have hr := sq_sqrt (show 0 ≤ (b d t)^2 + a d * c d t by positivity)
  rw [← hz] at hr; linear_combination hr

theorem gap_mem {d : ℝ} (hd : 0 < d) (h'd : d < 1) (t : ℝ) : gap d t ∈ Ioo 0 π := by
  have := arctan_pos.mpr (z_pos hd h'd t)
  have := arctan_lt_pi_div_two (z d t)
  dsimp [gap]; constructor <;> linarith

theorem continuous_gap (d : ℝ) : Continuous (gap d) := by
  unfold gap z a b c; fun_prop

private theorem norm_sq_formula (d t s : ℝ) :
    ‖(d : ℂ) - Circle.exp t - Circle.exp (t+s)‖ ^ 2 =
      d^2+2+2*cos s-2*d*(cos t+cos (t+s)) := by
  have hdot : cos t * cos (t+s) + sin t * sin (t+s) = cos s := by
    rw [← cos_sub, show t-(t+s) = -s by ring, cos_neg]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination sin_sq_add_cos_sq t + sin_sq_add_cos_sq (t+s) + 2 * hdot

private theorem sin_two_atan (r : ℝ) : sin (2 * arctan r) = 2*r/(1+r^2) := by
  have hr : 0 < 1+r^2 := by positivity
  have hs := sq_sqrt hr.le
  rw [sin_two_mul, cos_arctan, sin_arctan]
  field_simp [hr.ne', (sqrt_pos.mpr hr).ne']; nlinarith [congrArg (fun x : ℝ => 2*r*x) hs]
private theorem cos_two_atan (r : ℝ) : cos (2 * arctan r) = (1-r^2)/(1+r^2) := by
  rw [cos_two_mul, cos_sq_arctan]; field_simp; ring

/-- The branch gives actual unit edges, not just inequalities in an angular surrogate. -/
theorem cross {d : ℝ} (hd : 0 < d) (h'd : d < 1) (t : ℝ) :
    ‖(d : ℂ) - Circle.exp t - Circle.exp (t+gap d t)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_formula, cos_add, gap, sin_two_atan, cos_two_atan]
  have he := z_equation hd h'd t
  dsimp [a,b,c] at he
  have hpos : 0 < 1+(z d t)^2 := by positivity
  field_simp [hpos.ne']; linear_combination -he

/-- The gap strictly increases across any interval swung to `-y ≤ x < y ≤ π/2`.
In half-angle coordinates the normalized quadratic has a larger linear term
and a no smaller constant term at the right endpoint. -/
theorem gap_grows {d x y : ℝ} (hd : 0 < d) (h'd : d < 1) (hleft : -y ≤ x)
    (hxy : x < y) (hy : y ≤ π/2) : gap d x < gap d y := by
  have hcx : cos y ≤ cos x := by
    rw [← cos_abs x]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
      (abs_le.mpr ⟨hleft,hxy.le⟩)
  have hsy : sin x < sin y := strictMonoOn_sin (show x ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith, by linarith⟩) (show y ∈ Icc (-(π/2)) (π/2) from ⟨by linarith,hy⟩) hxy
  have hc : c d x ≤ c d y := by dsimp [c]; nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hcx)]
  have hb : b d x < b d y := by dsimp [b]; nlinarith [mul_pos hd (sub_pos.mpr hsy)]
  have hx := z_pos hd h'd x; have hy' := z_pos hd h'd y
  have he := z_equation hd h'd x
  have he' := z_equation hd h'd y
  have hh : 0 < c d y + 2*b d y*z d x - a d*(z d x)^2 := by
    nlinarith only [he, hc, mul_pos (sub_pos.mpr hb) hx]
  have hz : z d x < z d y := by
    by_contra! hn
    have heq : z d y * (c d y+2*b d y*z d x - a d*(z d x)^2) =
        (z d y-z d x)*(c d y+a d*z d x*z d y) := by linear_combination -z d x * he'
    have hlt := mul_pos hy' hh
    rw [heq] at hlt
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn)
      (add_nonneg (c_pos hd h'd y).le (mul_nonneg (mul_nonneg (a_pos hd h'd).le hx.le) hy'.le)))) hlt
  dsimp [gap]; linarith [arctan_strictMono hz]

/-- Standalone one-step expansion in the normalized frame. An arc in `A`
transfers to an arc of `B` of strictly greater length along actual unit edges. -/
theorem expands_interval {d x y : ℝ} (hd : 0 < d) (h'd : d < 1) (hleft : -y ≤ x)
    (hxy : x < y) (hy : y ≤ π/2) (A B : Set ℝ) (hI : Ioo x y ⊆ A)
    (hAB : ∀ t ∈ A, ∀ s : ℝ, ‖(d : ℂ) - Circle.exp t - Circle.exp s‖ = 1 → s ∈ B) :
    ∃ x' y' : ℝ, y-x < y'-x' ∧ Ioo x' y' ⊆ B := by
  refine ⟨x+gap d x,y+gap d y,by linarith [gap_grows hd h'd hleft hxy hy],?_⟩
  rintro t ht
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo (f := fun r => r+gap d r) hxy.le
    (continuous_id.add (continuous_gap d)).continuousOn ht
  exact hAB u (hI hu) _ (cross hd h'd u)

#print axioms cross
#print axioms gap_grows
#print axioms expands_interval

abbrev τ : ℝ := π/3

/-- The sole geometrical assumption needed on the two bits: each unit mixed
edge from an occupied source transfers its target to the odd-rotate of occupied.
For arcs in regular-closed plane supports this follows by the transverse sweep. -/
structure TwoSelectors (d : ℝ) where
  occupied : Bool → Set ℝ
  period : ∀ i, Function.Periodic (fun t => t ∈ occupied i) (2*τ)
  hex : ∀ i t, t ∈ occupied i → t+τ ∉ occupied i
  mixed : ∀ i t, t ∈ occupied i → ∀ s : ℝ,
    ‖(d : ℂ) - Circle.exp t - Circle.exp s‖ = 1 → s+τ ∈ occupied (!i)

private def fits (A : Set ℝ) (m l : ℝ) := Ioo (m-l/2) (m+l/2) ⊆ A

private theorem isClosed_fits (A : Set ℝ) : IsClosed {q : ℝ × ℝ | fits A q.1 q.2} := by
  have h : {q : ℝ × ℝ | fits A q.1 q.2} = ⋂ u : {v : ℝ // v ∉ A},
      ({q : ℝ × ℝ | (u:ℝ) ≤ q.1-q.2/2} ∪ {q : ℝ × ℝ | q.1+q.2/2 ≤ (u:ℝ)}) := by
    ext q; simp only [mem_ofPred_eq, mem_iInter, mem_union]
    constructor
    · intro hq u
      by_contra! hu
      exact u.property (hq ⟨hu.1,hu.2⟩)
    · intro hq u hu
      by_contra hn
      rcases hq ⟨u,hn⟩ with h | h
      · exact (not_le_of_gt hu.1) h
      · exact (not_le_of_gt hu.2) h
  rw [h]
  exact isClosed_iInter (fun u => (isClosed_le continuous_const (by fun_prop)).union
    (isClosed_le (by fun_prop) continuous_const))

private theorem length_bound {d m l : ℝ} (S : TwoSelectors d) {i : Bool}
    (hf : fits (S.occupied i) m l) : l ≤ τ := by
  by_contra! ht
  have hp : 0 < τ := by unfold τ; positivity
  have h₁ : m-τ/2 ∈ Ioo (m-l/2) (m+l/2) := ⟨by linarith, by linarith⟩
  have h₂ : m-τ/2+τ ∈ Ioo (m-l/2) (m+l/2) := ⟨by linarith, by linarith⟩
  exact S.hex i _ (hf h₁) (hf h₂)

private theorem normalize_fit {d m l : ℝ} (S : TwoSelectors d) {i : Bool}
    (hf : fits (S.occupied i) m l) : ∃ k ∈ Icc (-τ) τ, fits (S.occupied i) k l := by
  have hp : 0 < 2*τ := by unfold τ; positivity
  let n := toIcoDiv hp (-τ) m
  have hn := sub_toIcoDiv_zsmul_mem_Ico hp (-τ) m
  change m - n • (2*τ) ∈ Ico (-τ) (-τ+2*τ) at hn
  refine ⟨m-n • (2*τ),⟨hn.1,by linarith [hn.2]⟩,?_⟩
  intro t ht
  exact Eq.mp ((S.period i).zsmul n t) (hf (a := t+n • (2*τ))
    ⟨by linarith [ht.1],by linarith [ht.2]⟩)

private theorem reflect_norm (d t s : ℝ) :
    ‖(d : ℂ) - Circle.exp (-t) - Circle.exp (-s)‖ = ‖(d : ℂ) - Circle.exp t - Circle.exp s‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg]; ring

private theorem expand_fit {d m l : ℝ} (hd : 0 < d) (h'd : d < 1) (S : TwoSelectors d)
    {i : Bool} (hm : m ∈ Icc (-τ) τ) (hl : 0 < l) (hf : fits (S.occupied i) m l) :
    ∃ m' l' : ℝ, l < l' ∧ fits (S.occupied (!i)) m' l' := by
  have hl' := length_bound S hf
  by_cases hm' : 0 ≤ m
  · obtain ⟨x,y,hh,hxy⟩ := expands_interval (x := m-l/2) (y := m+l/2) hd h'd
      (by linarith) (by linarith) (by dsimp [τ] at hl' hm ⊢; linarith [hm.2])
      (S.occupied i) {u | u+τ ∈ S.occupied (!i)} hf (S.mixed i)
    refine ⟨(x+y)/2+τ,y-x,by linarith,?_⟩
    intro t ht
    have h := hxy (a:=t-τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa using h
  · let A := {t : ℝ | -t ∈ S.occupied i}
    let B := {s : ℝ | -s+τ ∈ S.occupied (!i)}
    have hI : Ioo (-m-l/2) (-m+l/2) ⊆ A := by
      intro t ht; exact hf (a := -t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hAB : ∀ t ∈ A, ∀ s : ℝ, ‖(d:ℂ) - Circle.exp t - Circle.exp s‖ = 1 → s ∈ B := by
      intro t ht s hs
      exact S.mixed i (-t) ht (-s) ((reflect_norm _ _ _).trans hs)
    obtain ⟨x,y,hh,hxy⟩ := expands_interval (x := -m-l/2) (y := -m+l/2) hd h'd
      (by linarith) (by linarith) (by dsimp [τ] at hl' hm ⊢; linarith [hm.1]) A B hI hAB
    refine ⟨τ-(x+y)/2,y-x,by linarith,?_⟩
    intro t ht
    have h := hxy (a := τ-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    change -(τ-t)+τ ∈ S.occupied (!i) at h
    rwa [show -(τ-t)+τ=t by ring] at h

/-- No open subarc can be occupied in either of two selectors with a common hue
and centers apart by `0<d<1`. No measurability or full second hue is needed. -/
theorem no_interval {d : ℝ} (hd : 0 < d) (h'd : d < 1) (S : TwoSelectors d) :
    ¬ ∃ (i : Bool) (x y : ℝ), x < y ∧ Ioo x y ⊆ S.occupied i := by
  let D : Set (ℝ × ℝ) := (Icc (-τ) τ ×ˢ Icc 0 τ) ∩ ⋃ i : Bool, {s | fits (S.occupied i) s.1 s.2}
  have hc : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_iUnion_of_finite (fun i => isClosed_fits (S.occupied i)))
  have put (m l : ℝ) (i : Bool) (hl : 0 < l) (hf : fits (S.occupied i) m l) :
      ∃ q ∈ D, q.2=l := by
    obtain ⟨k,hk,hf'⟩ := normalize_fit S hf
    exact ⟨(k,l),⟨⟨hk,hl.le,length_bound S hf⟩,mem_iUnion.mpr ⟨i,hf'⟩⟩,rfl⟩
  rintro ⟨i,x,y,hxy,hI⟩
  have hf : fits (S.occupied i) ((x+y)/2) (y-x) := by
    intro t ht; exact hI ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨q,hq,hq'⟩ := put _ _ _ (sub_pos.mpr hxy) hf
  obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn ⟨q,hq⟩ (f := Prod.snd) continuous_snd.continuousOn
  have hl : 0 < p.2 := by linarith [isMaxOn_iff.mp hmax q hq]
  rcases mem_iUnion.mp hp.2 with ⟨j,hj⟩
  obtain ⟨m',l',hl',hf'⟩ := expand_fit hd h'd S hp.1.1 hl hj
  obtain ⟨w,hw,hw'⟩ := put _ _ _ (hl.trans hl') hf'
  linarith [isMaxOn_iff.mp hmax w hw]

theorem interior_empty {d : ℝ} (hd : 0 < d) (h'd : d < 1) (S : TwoSelectors d) (i : Bool) :
    interior (S.occupied i) = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  intro h
  obtain ⟨x,y,hxy,hI⟩ := isOpen_interior.exists_Ioo_subset h
  exact no_interval hd h'd S ⟨i,x,y,hxy,hI.trans interior_subset⟩

#print axioms no_interval
#print axioms interior_empty

end ShellLens10
