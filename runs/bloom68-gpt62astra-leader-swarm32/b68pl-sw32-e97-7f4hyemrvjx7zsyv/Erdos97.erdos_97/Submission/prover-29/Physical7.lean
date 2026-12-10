import FormalConjecturesUtil

/-! # Strictly exposing the finite array in a logarithmic complex chart -/

namespace TokenPhysical

open Filter Topology

noncomputable section

/-- The logarithmic perturbation, in tangent and second-order normal coordinates. -/
def expo (s ε t h : ℝ) : ℂ :=
  (ε : ℂ) * ((s : ℂ) + Complex.I) * (t : ℂ) + (((1 + s ^ 2) * ε ^ 2 * h / 2 : ℝ) : ℂ)

private def coeff (s : ℝ) : ℂ := 1 + (s : ℂ) * Complex.I

private def qfun (s ε t h : ℝ) : ℂ :=
  ((s : ℂ) + Complex.I) * (t : ℂ) + (ε : ℂ) * (((1 + s ^ 2) * h / 2 : ℝ) : ℂ)

private lemma expo_factored (s ε t h : ℝ) : expo s ε t h = (ε : ℂ) * qfun s ε t h := by
  simp only [expo, qfun]
  push_cast
  ring

private lemma expo_sub (s ε t1 t2 h1 h2 : ℝ) :
    expo s ε t1 h1 - expo s ε t2 h2 = expo s ε (t1-t2) (h1-h2) := by
  simp only [expo]
  push_cast
  ring

private lemma coeff_re (s : ℝ) : (coeff s).re = 1 := by simp [coeff]

private lemma lin_cancel (s t : ℝ) :
    (coeff s * (((s : ℂ) + Complex.I) * (t : ℂ))).re = 0 := by
  simp [coeff, Complex.mul_re, Complex.mul_im]

private lemma quad_re (s t : ℝ) :
    (coeff s * ((((s : ℂ) + Complex.I) * (t : ℂ)) ^ 2 / 2)).re = -(1+s^2)*t^2/2 := by
  simp [coeff, sq, Complex.mul_re, Complex.mul_im]
  ring

private def remfun (e : ℝ) (q : ℂ) : ℂ :=
  (Complex.exp ((e : ℂ)*q) - (1 + (e : ℂ)*q + ((e : ℂ)*q)^2/2)) / (e : ℂ)^2

private lemma eventually_pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin

private lemma eps_tendsto : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

private lemma remfun_limit {q : ℝ → ℂ} {Q : ℂ} (hq : Tendsto q (𝓝[>] 0) (𝓝 Q)) :
    Tendsto (fun e => remfun e (q e)) (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto (fun e : ℝ => (e : ℂ) * q e) (𝓝[>] 0) (𝓝 0) := by
    simpa using eps_tendsto.ofReal.mul hq
  have hsmall := hz.norm.eventually_lt (tendsto_const_nhds (x := (1:ℝ))) (by simp)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (g := fun e => e * ‖q e‖ ^ 3)
  · filter_upwards [eventually_pos, hsmall] with e he hε
    have hr := Complex.exp_bound (le_of_lt hε) (n := 3) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hr
    rw [remfun, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]
    apply (div_le_iff₀ (sq_pos_of_pos he)).2
    calc
      _ ≤ ‖(e : ℂ) * q e‖ ^ 3 * (2 / 9 : ℝ) := by simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hr
      _ ≤ e * ‖q e‖ ^ 3 * e ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]
        nlinarith [mul_nonneg (pow_nonneg (norm_nonneg (q e)) 3) (pow_nonneg he.le 3)]
  · simpa using eps_tendsto.mul (hq.norm.pow 3)

private lemma qfun_tendsto {s T H : ℝ} {t h : ℝ → ℝ}
    (ht : Tendsto t (𝓝[>] 0) (𝓝 T)) (hh : Tendsto h (𝓝[>] 0) (𝓝 H)) :
    Tendsto (fun e => qfun s e (t e) (h e)) (𝓝[>] 0) (𝓝 (((s:ℂ)+Complex.I)*(T:ℂ))) := by
  have hA : Tendsto (fun e => (1+s^2)*h e/2) (𝓝[>] 0) (𝓝 ((1+s^2)*H/2)) :=
    (tendsto_const_nhds.mul hh).div_const _
  simpa [qfun] using (tendsto_const_nhds.mul ht.ofReal).add (eps_tendsto.ofReal.mul hA.ofReal)

private lemma second_formula (s e t h : ℝ) (he : e ≠ 0) :
    ((coeff s * Complex.exp (expo s e t h)).re - 1) / e ^ 2 =
    (1+s^2)*h/2 + (coeff s * (qfun s e t h^2 / 2)).re +
    (coeff s * remfun e (qfun s e t h)).re := by
  let q := qfun s e t h
  let m := coeff s
  have hec : (e : ℂ) ≠ 0 := by exact_mod_cast he
  have heq : Complex.exp (expo s e t h) = 1 + (e : ℂ)*q +
      (e:ℂ)^2 * (q^2 / 2) + (e:ℂ)^2 * remfun e q := by
    rw [expo_factored]
    change Complex.exp ((e:ℂ)*q) = _
    unfold remfun
    field_simp
    ring
  have hrmul (r : ℝ) (z : ℂ) : ((r:ℂ)*z).re = r*z.re := by simp
  have hlin : (m * ((e:ℂ)*q)).re = e^2 * ((1+s^2)*h/2) := by
    have heq' : m * ((e:ℂ)*q) = (e:ℂ) * (coeff s * (((s:ℂ)+Complex.I) * (t:ℂ))) +
        ((e^2 * ((1+s^2)*h/2) : ℝ) : ℂ) * coeff s := by
      dsimp [m,q,qfun]; push_cast; ring
    rw [heq', Complex.add_re, hrmul, hrmul, lin_cancel, coeff_re]
    ring
  have hmul (z : ℂ) : (m * ((e:ℂ)^2 * z)).re = e^2 * (m*z).re := by
    rw [show m * ((e:ℂ)^2 * z) = (↑(e^2):ℂ)*(m*z) by push_cast; ring, hrmul]
  apply (div_eq_iff (pow_ne_zero _ he)).2
  rw [heq]
  change (m * (1 + (e : ℂ)*q + (e:ℂ)^2 * (q^2 / 2) + (e:ℂ)^2 * remfun e q)).re - 1 = _
  simp only [mul_add, mul_one, Complex.add_re, hlin, hmul]
  change (coeff s).re + _ + _ + _ - _ = _
  rw [coeff_re]
  dsimp [m,q]
  ring

/-- Limit of the strict-support test for two sites with the same base point. -/
theorem comparison_limit (s T H : ℝ) (t h : ℝ → ℝ)
    (ht : Tendsto t (𝓝[>] 0) (𝓝 T)) (hh : Tendsto h (𝓝[>] 0) (𝓝 H)) :
    Tendsto (fun e => (((1 + (s:ℂ)*Complex.I) * Complex.exp (expo s e (t e) (h e))).re - 1) /
      e ^ 2) (𝓝[>] 0) (𝓝 ((1+s^2)*(H-T^2)/2)) := by
  let Q := ((s:ℂ)+Complex.I)*(T:ℂ)
  let q := fun e => qfun s e (t e) (h e)
  have hq : Tendsto q (𝓝[>] 0) (𝓝 Q) := qfun_tendsto ht hh
  have hA : Tendsto (fun e => (1+s^2)*h e/2) (𝓝[>] 0) (𝓝 ((1+s^2)*H/2)) :=
    (tendsto_const_nhds.mul hh).div_const _
  have hB : Tendsto (fun e => (coeff s*(q e^2/2)).re) (𝓝[>] 0) (𝓝 (coeff s*(Q^2/2)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ((hq.pow 2).div_const _))
  have hC : Tendsto (fun e => (coeff s*remfun e (q e)).re) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, Complex.zero_re, Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := coeff s)).mul (remfun_limit hq)))
  have hu := (hA.add hB).add hC
  have hnum : (coeff s*(Q^2/2)).re = -(1+s^2)*T^2/2 := quad_re s T
  rw [add_zero, hnum] at hu
  convert hu.congr' ?_ using 1
  · ring_nf
  · filter_upwards [eventually_pos] with e he
    exact (second_formula s e (t e) (h e) he.ne').symm

private lemma chart_tendsto {s T H : ℝ} {t h : ℝ → ℝ}
    (ht : Tendsto t (𝓝[>] 0) (𝓝 T)) (hh : Tendsto h (𝓝[>] 0) (𝓝 H)) :
    Tendsto (fun e => Complex.exp (expo s e (t e) (h e))) (𝓝[>] 0) (𝓝 1) := by
  simpa [expo_factored] using (eps_tendsto.ofReal.mul (qfun_tendsto (s := s) ht hh)).cexp

/-- Simultaneously expose every site by taking the real part after a suitable complex multiplier. -/
theorem eventually_exposed {ι : Type*} [Finite ι] (s : ℝ) (B : ι → ℂ) (P : ℝ → ι → ℂ)
    (T H : ι → ℝ) (t h : ℝ → ι → ℝ) (hb : ∀ i, B i ≠ 0)
    (ht : ∀ i, Tendsto (fun e => t e i) (𝓝[>] 0) (𝓝 (T i)))
    (hh : ∀ i, Tendsto (fun e => h e i) (𝓝[>] 0) (𝓝 (H i)))
    (hcross : ∀ i j, B j ≠ B i → ((1 + (s:ℂ)*Complex.I)*(B j/B i)).re < 1)
    (hsame : ∀ i j, i ≠ j → B j = B i → H j - H i < (T j - T i)^2)
    (hp : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, P e i = B i * Complex.exp (expo s e (t e i) (h e i))) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ m : ι → ℂ, ∀ i j, i ≠ j →
      (m i * P e j).re < (m i * P e i).re := by
  have hpl (i : ι) : Tendsto (fun e => P e i) (𝓝[>] 0) (𝓝 (B i)) := by
    have h := (tendsto_const_nhds (x := B i)).mul (chart_tendsto (s := s) (ht i) (hh i))
    rw [mul_one] at h
    exact h.congr' (hp.mono (fun e he => (he i).symm))
  have pair (i j : ι) (hij : i ≠ j) : ∀ᶠ e in 𝓝[>] (0:ℝ),
      (coeff s * (P e j / P e i)).re < 1 := by
    by_cases hB : B j = B i
    · have lim := comparison_limit s (T j - T i) (H j - H i) (fun e => t e j - t e i)
          (fun e => h e j - h e i) ((ht j).sub (ht i)) ((hh j).sub (hh i))
      have hneg : (1+s^2)*((H j - H i)-(T j - T i)^2)/2 < 0 := by
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
          (sub_neg.mpr (hsame i j hij hB))) (by norm_num)
      filter_upwards [hp, eventually_pos, lim.eventually_lt tendsto_const_nhds hneg] with e he hepos htest
      have hratio : P e j / P e i = Complex.exp (expo s e (t e j - t e i) (h e j - h e i)) := by
        rw [he j, he i, hB, ← expo_sub, Complex.exp_sub]
        exact mul_div_mul_left _ _ (hb i)
      rw [hratio]
      exact sub_neg.mp (by simpa only [coeff, div_lt_iff₀ (sq_pos_of_pos hepos), zero_mul] using htest)
    · have hdiv := (hpl j).div (hpl i) (hb i)
      have hlim := Complex.continuous_re.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := coeff s)).mul hdiv)
      exact hlim.eventually_lt tendsto_const_nhds (hcross i j hB)
  have hsim : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → (coeff s * (P e j / P e i)).re < 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => by
      by_cases h : i = j
      · exact Eventually.of_forall (fun _ h' => (h' h).elim)
      · exact (pair i j h).mono (fun _ h' _ => h')
  filter_upwards [hp, hsim] with e he hsim
  refine ⟨fun i => coeff s / P e i, fun i j hij => ?_⟩
  have hPi : P e i ≠ 0 := by rw [he i]; exact mul_ne_zero (hb i) (Complex.exp_ne_zero _)
  rw [div_mul_cancel₀ _ hPi, coeff_re]
  convert hsim i j hij using 2
  ring

/-- Real-coordinate version of `eventually_exposed` for the finite-array certificate. -/
theorem eventually_axes {ι : Type*} [Finite ι] (s : ℝ) (B : ι → ℂ) (P : ℝ → ι → ℂ)
    (T H : ι → ℝ) (t h : ℝ → ι → ℝ) (hb : ∀ i, B i ≠ 0)
    (ht : ∀ i, Tendsto (fun e => t e i) (𝓝[>] 0) (𝓝 (T i)))
    (hh : ∀ i, Tendsto (fun e => h e i) (𝓝[>] 0) (𝓝 (H i)))
    (hcross : ∀ i j, B j ≠ B i → ((1 + (s:ℂ)*Complex.I)*(B j/B i)).re < 1)
    (hsame : ∀ i j, i ≠ j → B j = B i → H j - H i < (T j - T i)^2)
    (hp : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, P e i = B i * Complex.exp (expo s e (t e i) (h e i))) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ u v : ι → ℝ, ∀ i j, i ≠ j →
      u i * (P e j).re + v i * (P e j).im < u i * (P e i).re + v i * (P e i).im := by
  filter_upwards [eventually_exposed s B P T H t h hb ht hh hcross hsame hp] with e he
  obtain ⟨m, hm⟩ := he
  refine ⟨fun i => (m i).re, fun i => -(m i).im, fun i j hij => ?_⟩
  simpa only [Complex.mul_re, ← sub_eq_add_neg, neg_mul, sub_eq_add_neg] using hm i j hij

end

end TokenPhysical
