import Mathlib
/-! # Smooth angular branches for three nearly equilateral unit directions -/
namespace HN.AngleShell1
open Set Filter Complex Real Metric
open scoped Topology NNReal

noncomputable def e (s : ℝ) : ℂ := Complex.exp ((s:ℂ)*I)
@[simp] lemma e_norm (s : ℝ) : ‖e s‖=1 := norm_exp_ofReal_mul_I _
@[simp] lemma e_ne_zero (s : ℝ) : e s ≠ 0 := exp_ne_zero _
@[simp] lemma e_zero : e 0=1 := by simp [e]
lemma e_add (s t : ℝ) : e (s+t)=e s*e t := by simp [e,add_mul,Complex.exp_add]
lemma e_neg (s : ℝ) : e (-s)=(e s)⁻¹ := by simp [e,Complex.exp_neg]
lemma e_sub (s t : ℝ) : e (s-t)=e s/e t := by rw [sub_eq_add_neg,e_add,e_neg,div_eq_mul_inv]
lemma e_pi : e π = -1 := exp_pi_mul_I
lemma e_sum_cos (r : ℝ) : e r + e (-r) = 2*(Real.cos r:ℝ) := by rw [ofReal_cos, Complex.two_cos]; simp [e]

noncomputable def rel (t : ℂ) (s : ℝ) : ℂ := 1-t*e (-s)
noncomputable def rot (t : ℂ) (s : ℝ) : ℝ := s+(rel t s).arg+π
noncomputable def sep (t : ℂ) (s : ℝ) : ℝ := Real.arccos (‖rel t s‖/2)
noncomputable def V (t : ℂ) (s : ℝ) : ℝ := rot t s-sep t s
noncomputable def W (t : ℂ) (s : ℝ) : ℝ := rot t s+sep t s

lemma rel_norm_le {t : ℂ} (s : ℝ) : ‖rel t s‖ ≤ 1+‖t‖ := by
  simpa [rel,norm_mul] using norm_sub_le (1:ℂ) (t*e (-s))

lemma dir_sum {t : ℂ} (ht : ‖t‖<1) (s : ℝ) : e s + e (V t s) + e (W t s)=t := by
  set A:=rel t s
  have hc : Real.cos (sep t s) = ‖A‖/2 := Real.cos_arccos (by linarith [norm_nonneg A]) (by linarith [rel_norm_le (t:=t) s])
  have hA := Complex.norm_mul_exp_arg_mul_I A
  calc
    _ = e s + e (rot t s) * (e (sep t s) + e (-(sep t s))) := by
      rw [V,W,sub_eq_add_neg,e_add,e_add]; ring
    _ = e s - e s * ((‖A‖:ℂ) * e (A.arg)) := by
      rw [e_sum_cos,hc,rot,e_add,e_add,e_pi]; push_cast; dsimp [A]; ring
    _ = t := by change e s-e s*((‖A‖:ℂ)* Complex.exp (↑(A.arg)*I))=t; rw [hA]; dsimp [A,rel]; rw [e_neg]; field_simp; ring

lemma sep_base (s : ℝ) : sep 0 s = π/3 := by
  simp only [sep,rel,zero_mul,sub_zero,norm_one]; rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [pi_pos])]
@[simp] lemma V_zero (s : ℝ) : V 0 s = s+2*π/3 := by simp [V,rot,rel,sep_base]; ring
@[simp] lemma W_zero (s : ℝ) : W 0 s = s+4*π/3 := by simp [W,rot,rel,sep_base]; ring

lemma V_hit {s t : ℝ} (h : |t-s|<π) : V (e s-e t) s = t+2*π/3 := by
  have hA : rel (e s-e t) s = e (t-s) := by rw [rel,e_neg,e_sub]; field_simp; ring
  have hw : sep (e s-e t) s = π/3 := by
    rw [sep,hA,e_norm,← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [pi_pos])]
  have hlt : t-s ∈ Set.Ioc (-π) (-π + 2*π) := ⟨(abs_lt.mp h).1, by linarith [(abs_lt.mp h).2]⟩
  rw [V, hw, rot, hA, e, arg_exp_mul_I, (toIocMod_eq_self _).2 hlt]; ring

lemma e_smooth : ContDiff ℝ 1 e := by exact (Complex.contDiff_exp (𝕜:=ℝ)).comp (Complex.ofRealCLM.contDiff.mul (contDiff_const (c:=I)))
lemma rel_smooth : ContDiff ℝ 1 (fun z : ℂ × ℝ => rel z.1 z.2) := by exact contDiff_const.sub (contDiff_fst.mul (e_smooth.comp contDiff_snd.neg))

private lemma rot_smooth {t : ℂ} (ht : ‖t‖<1) (s : ℝ) : ContDiffAt ℝ 1 (fun z : ℂ × ℝ => rot z.1 z.2) (t,s) := by
  have hr : rel t s ∈ slitPlane := by
    unfold rel; rw [sub_eq_add_neg]; apply mem_slitPlane_of_norm_lt_one
    simpa [norm_mul] using ht
  have hh : ContDiffAt ℝ 1 Complex.log (rel t s) := (Complex.contDiffAt_log hr).restrict_scalars ℝ
  have hlog := hh.comp (t,s) rel_smooth.contDiffAt
  have hlog' : ContDiffAt ℝ 1 (fun z : ℂ × ℝ => (Complex.log (rel z.1 z.2)).im) (t,s) := by
    exact Complex.imCLM.contDiff.contDiffAt.comp (t,s) hlog
  unfold rot; simpa [Complex.log_im] using (contDiffAt_snd.add hlog').add (contDiffAt_const (c:=π))

private lemma sep_smooth {t : ℂ} (ht : ‖t‖<1) (s : ℝ) : ContDiffAt ℝ 1 (fun z : ℂ × ℝ => sep z.1 z.2) (t,s) := by
  have hA : rel t s ≠ 0 := by
    intro hn
    have H : t * e (-s) = 1 := by rw [rel, sub_eq_zero] at hn; exact hn.symm
    have := congrArg norm H; simp at this; linarith
  apply (Real.contDiffAt_arccos (by linarith [norm_nonneg (rel t s)] : ‖rel t s‖/2 ≠ -1) (by linarith [rel_norm_le (t:=t) s] : ‖rel t s‖/2 ≠ 1)).comp (t,s)
  exact (rel_smooth.contDiffAt.norm ℝ hA).div_const 2

theorem V_continuousAt {t : ℂ} (ht : ‖t‖<1) (s : ℝ) : ContinuousAt (fun z : ℂ × ℝ => V z.1 z.2) (t,s) :=
  ((rot_smooth ht s).sub (sep_smooth ht s)).continuousAt

/-- Uniform distortions of a family of almost-translates in its one-dimensional variable. -/
lemma local_doubleLip (f : ℂ → ℝ → ℝ) (s₀ : ℝ) {b : ℝ} (hbase : ∀ s, f 0 s = s+b)
    (hs : ContDiffAt ℝ 1 (fun z : ℂ × ℝ => f z.1 z.2) (0,s₀)) :
    ∃ ε > 0, ∃ δ > 0, ∀ t : ℂ, ‖t‖ < δ → ∀ s ∈ ball s₀ ε, ∀ r ∈ ball s₀ ε,
      |s-r| ≤ 2*|f t s - f t r| ∧ |f t s-f t r| ≤ 2*|s-r| := by
  let L := fderiv ℝ (fun z : ℂ × ℝ => f z.1 z.2) (0,s₀)
  have hL : HasStrictFDerivAt (fun z : ℂ × ℝ => f z.1 z.2) L (0,s₀) := hs.hasStrictFDerivAt one_ne_zero
  have hsub : HasDerivAt (fun s : ℝ => ((0 : ℂ),s)) (0,1) s₀ :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hlin : L ((0:ℂ), (1:ℝ)) = 1 := by
    apply (hL.hasFDerivAt.comp_hasDerivAt s₀ hsub).unique
    simpa only [Function.comp_def,hbase,id_eq] using (hasDerivAt_id s₀).add_const b
  have hval (a : ℝ) : L ((0:ℂ),a)=a := by
    rw [show ((0:ℂ),a) = a • ((0:ℂ),(1:ℝ)) by ext <;> simp, map_smul, hlin, smul_eq_mul, mul_one]
  obtain ⟨S,hS,hB⟩ := hL.approximates_deriv_on_nhds (c:= (1/2 : ℝ≥0)) (Or.inr (by norm_num))
  obtain ⟨A,hA,B,hB',hAB⟩ := mem_nhds_prod_iff.mp hS
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hB'
  refine ⟨ε,he,δ,hd,?_⟩
  intro t ht s hs r hr
  have h1 := hB (t,s) (hAB ⟨hδ (by simpa using ht),hε hs⟩) (t,r) (hAB ⟨hδ (by simpa using ht),hε hr⟩)
  have h2 : |(f t s - f t r) - (s-r)| ≤ 1/2 * |s-r| := by
    simpa [Prod.sub_def, Prod.norm_def, hval] using h1
  have h3 := abs_sub_le (s-r) (f t s-f t r) 0
  have h4 := abs_sub_le (f t s-f t r) (s-r) 0
  simp only [sub_zero] at h3 h4
  rw [abs_sub_comm (s-r)] at h3
  constructor <;> linarith [abs_nonneg (s-r)]

/-- Both angle branches are uniformly bi-Lipschitz on a common box around `(0,s₀)`. -/
theorem local_branch_box (s₀ : ℝ) : ∃ ε>0, ∃ δ>0, δ≤1 ∧ ∀ t : ℂ, ‖t‖<δ →
    (∀ s ∈ ball s₀ ε, e s+e (V t s)+e (W t s)=t) ∧
    (∀ s ∈ ball s₀ ε, ∀ r ∈ ball s₀ ε, |s-r|≤2*|V t s - V t r| ∧ |V t s-V t r|≤2*|s-r|) ∧
    (∀ s ∈ ball s₀ ε, ∀ r ∈ ball s₀ ε, |s-r|≤2*|W t s - W t r| ∧ |W t s-W t r|≤2*|s-r|) := by
  have ht : ‖(0:ℂ)‖<1 := by simp
  obtain ⟨e₁,he₁,d₁,hd₁,hv⟩ := local_doubleLip V s₀ V_zero ((rot_smooth ht s₀).sub (sep_smooth ht s₀))
  obtain ⟨e₂,he₂,d₂,hd₂,hw⟩ := local_doubleLip W s₀ W_zero ((rot_smooth ht s₀).add (sep_smooth ht s₀))
  refine ⟨min e₁ e₂,lt_min he₁ he₂,min 1 (min d₁ d₂),lt_min zero_lt_one (lt_min hd₁ hd₂),min_le_left _ _,?_⟩
  intro t ht'
  have hd := lt_min_iff.mp ht'
  have hd' := lt_min_iff.mp hd.2
  exact ⟨fun s _ => dir_sum hd.1 s,
    fun s hs r hr => hv t hd'.1 s (ball_subset_ball (min_le_left _ _) hs) r (ball_subset_ball (min_le_left _ _) hr),
    fun s hs r hr => hw t hd'.2 s (ball_subset_ball (min_le_right _ _) hs) r (ball_subset_ball (min_le_right _ _) hr)⟩

end HN.AngleShell1
