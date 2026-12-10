import Submission.Proof.AbelResidue19
import Submission.Proof.CharFour14

/-! # Identifying the residue and reality from the summatory input itself

No separate coincidence theorem for the real hyperbola value of a character
and the analytic value of its `LFunction` is required for these adapters. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Complex Set Filter MeasureTheory
open scoped Topology
namespace Erdos970.AbelResidue19
noncomputable section

/-- The finite, analytic, and asymptotic data supplied respectively by a
positive arithmetic convolution, an entire pole-free factor, and hyperbola
summation. In the growing conductor the error `K` must remain explicit. -/
structure Datum (f : ℕ → ℝ) (A K θ : ℝ) (g : ℂ → ℂ) : Prop where
  bound : ErrorBound f A K θ
  error_nonneg : 0 ≤ K
  theta_nonneg : 0 ≤ θ
  theta_lt : θ < 1
  entire : Differentiable ℂ g
  summable : ∀ z : ℂ, 1 < z.re → LSeriesSummable (fun n ↦ (f n:ℂ)) z
  euler : ∀ z : ℂ, 1 < z.re → riemannZeta z * g z = LSeries (fun n ↦ (f n:ℂ)) z

variable {f : ℕ → ℝ} {A K θ : ℝ} {g : ℂ → ℂ}

lemma Datum.residue_eq (d : Datum f A K θ g) : g 1 = (A:ℂ) := by
  let F : ℂ → ℂ := fun z ↦ z*((z-1)*mellin (R f A) (-z)+A)
  have hF : ContinuousAt F 1 := by
    exact continuousAt_id.mul (((continuousAt_id.sub_const 1).mul
      (mellin_regular d.bound d.error_nonneg d.theta_nonneg (show θ<(1:ℂ).re from d.theta_lt)).continuousAt).add_const _)
  have hG : ContinuousAt (fun z ↦ Z z * g z) 1 :=
    Z_differentiable.continuous.continuousAt.mul d.entire.continuous.continuousAt
  have hu : ∀ᶠ z in 𝓝[≠] (1:ℂ), (fun z ↦ Z z * g z) z = F z := by
    have hn : {z : ℂ | θ < z.re} ∈ 𝓝 (1:ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simpa using d.theta_lt)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with z hz hz'
    have he := regularize d.bound d.error_nonneg d.theta_nonneg d.theta_lt.le g d.entire d.summable d.euler hz' hz
    change Z z*g z = _
    rw [Z,Function.update_of_ne hz,mul_assoc,he]
    dsimp [F]
    field_simp [sub_ne_zero.mpr (show z≠1 from hz)]
  have hv : Z 1 * g 1 = F 1 :=
    tendsto_nhds_unique ((hG.tendsto.mono_left nhdsWithin_le_nhds).congr' hu) (hF.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [Z,F] using hv

lemma Datum.residue_nonneg (d : Datum f A K θ g) (hf : ∀ n, 0 ≤ f n) : 0 ≤ A := by
  have hx : ∀ x : ℝ, 1 ≤ x → -A ≤ K*x^(θ-1) := by
    intro x h1
    have hc := d.bound x h1
    have h0 : 0 ≤ S f x := Finset.sum_nonneg fun _ _ ↦ hf _
    have hn : -(A*x) ≤ K*x^θ := by linarith [le_abs_self (S f x-A*x)]
    have hp := zero_lt_one.trans_le h1
    rw [Real.rpow_sub_one hp.ne']
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hp).2 (by simpa using hn)
  have lim : Tendsto (fun x : ℝ ↦ K*x^(θ-1)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_const_nhds (x:=K) (f:=atTop (α:=ℝ))).mul
      (tendsto_rpow_neg_atTop (sub_pos.mpr d.theta_lt))
  have hle : -A ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds lim <|
    (eventually_ge_atTop 1).mono fun x hx' ↦ hx x hx'
  linarith

lemma Datum.residue_pos (d : Datum f A K θ g) (hf : ∀ n, 0 ≤ f n) (hne : g 1 ≠ 0) : 0 < A := by
  refine (d.residue_nonneg hf).lt_of_ne ?_
  intro he
  exact hne (by simp [d.residue_eq,← he])

lemma Datum.real_on (d : Datum f A K θ g) {s : ℝ} (hs : θ<s) (hs' : s≤1) : (g (s:ℂ)).im = 0 := by
  rcases hs'.lt_or_eq with hs' | rfl
  · have he := regularize d.bound d.error_nonneg d.theta_nonneg d.theta_lt.le g d.entire d.summable d.euler
      (s:=(s:ℂ)) (by simpa using hs) (by exact_mod_cast hs'.ne)
    rw [mellin_real] at he
    have him : (riemannZeta (s:ℂ)).im = 0 := Complex.conj_eq_iff_im.mp <| by
      rw [← riemannZeta_conj, Complex.conj_ofReal]
    apply congrArg Complex.im at he
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, Complex.ofReal_im, Complex.mul_im, him,zero_mul,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (zeta_neg (d.theta_nonneg.trans_lt hs) hs').ne
  · simp [d.residue_eq]

/-- Small mass forces a zero, assuming only nonvanishing of the analytic
factor at one (e.g. `LFunction_apply_one_ne_zero`). Reality and sign conditions
on the real segment are deduced, not additional assumptions. -/
lemma Datum.root (d : Datum f A K θ g) (hf0 : f 0=0) (hf1 : f 1=1) (hf : ∀ n, 0≤f n) (hne : g 1 ≠ 0)
    {s : ℝ} (hs : θ < s) (hs' : s < 1) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : A*(N:ℝ)^(1-s)/(1-s) + K*(N:ℝ)^(θ-s)*(1+s/(s-θ)) < 1) :
    ∃ β ∈ Ioo s 1, g (β:ℂ) = 0 := by
  apply zero_if_small hf0 hf1 hf d.bound d.error_nonneg d.theta_nonneg g d.entire d.summable d.euler
    hs hs' (fun _ ht ↦ d.real_on (hs.trans_le ht.1) ht.2) _ N hN hsmall
  simpa [d.residue_eq] using d.residue_pos hf hne

/-- The complementary case: an existing real zero forces a quantitative value
at 1. Normalize `f(1)=1`. -/
lemma Datum.lower (d : Datum f A K θ g) (hf0 : f 0=0) (hf1 : f 1=1) (hf : ∀ n, 0≤f n)
    {s : ℝ} (hs : θ < s) (hs' : s < 1) (hz : g (s:ℂ) = 0) {N : ℕ} (hN : 1 ≤ N)
    (herr : K*(N:ℝ)^(θ-s)*(1+s/(s-θ)) ≤ 1/2) :
    (1-s)/(2*(N:ℝ)^(1-s)) ≤ (g 1).re := by
  have he := positivity_at_zero hf0 hf1 hf d.bound d.error_nonneg d.theta_nonneg g d.entire
    d.summable d.euler hs hs' hz N hN
  have hp : 0 < (N:ℝ)^(1-s) := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  rw [d.residue_eq,Complex.ofReal_re]
  apply (div_le_iff₀ (by positivity)).2
  have ht : 1/2 ≤ A*(N:ℝ)^(1-s)/(1-s) := by linarith
  linarith [(le_div_iff₀ (sub_pos.mpr hs')).1 ht]

end
end Erdos970.AbelResidue19
