import Mathlib
import Submission.HN13PerErr

/-! # Local angular branches for a unit chord

At a transverse contact, solve `‖d + u t - u s‖ = 1` for the real angle `s`.
Local uniqueness fixes the lift of the angle along any given continuous base trace.
-/

open Filter
open scoped Topology ContDiff ComplexConjugate

namespace HNChord15

noncomputable def u (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

@[simp] theorem norm_u (t : ℝ) : ‖u t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

@[simp] theorem u_re (t : ℝ) : (u t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t

@[simp] theorem u_im (t : ℝ) : (u t).im = Real.sin t := Complex.exp_ofReal_mul_I_im t

@[fun_prop] theorem contDiff_u {n : ℕ∞ω} : ContDiff ℝ n u := by
  change ContDiff ℝ n fun t : ℝ => Complex.exp (Complex.ofRealCLM t * Complex.I)
  fun_prop

private noncomputable def chordSq (v : (ℂ × ℝ) × ℝ) : ℝ :=
  Complex.normSq (v.1.1 + u v.1.2 - u v.2)

private lemma chordSq_eq_one_iff (x : ℂ × ℝ) (s : ℝ) :
    chordSq (x, s) = 1 ↔ ‖x.1 + u x.2 - u s‖ = 1 := by
  simpa only [chordSq, Complex.normSq_eq_norm_sq, one_pow] using
    (sq_eq_sq₀ (norm_nonneg (x.1 + u x.2 - u s)) (zero_le_one : (0 : ℝ) ≤ 1))

private lemma contDiff_chordSq : ContDiff ℝ 1 chordSq := by
  unfold chordSq
  simp only [Complex.normSq_eq_norm_sq]
  exact (contDiff_norm_sq ℝ).comp (by fun_prop)

/-- The derivative in the unknown angle; its imaginary-part factor detects tangency. -/
private lemma slice_hasDerivAt (x : ℂ × ℝ) (s : ℝ) :
    HasDerivAt (fun y => chordSq (x, y)) (-2 * ((x.1 + u x.2) * conj (u s)).im) s := by
  let w := x.1 + u x.2
  have hr := (Real.hasDerivAt_cos s).const_sub w.re
  have hi := (Real.hasDerivAt_sin s).const_sub w.im
  simp only [chordSq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, u_re, u_im]
  apply ((hr.mul hr).add (hi.mul hi)).congr_deriv
  simp only [w, Complex.mul_im, Complex.conj_im, Complex.conj_re, u_re, u_im]
  ring

/-- A continuous solution `g` on the base slice extends (as a germ) to a `C¹` solution
in both the displacement and the input angle, provided the contact is transverse. -/
theorem exists_chordBranch_of_trace {d₀ : ℂ} {t₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousAt g t₀)
    (htrace : ∀ᶠ t in 𝓝 t₀, ‖d₀ + u t - u (g t)‖ = 1)
    (htrans : ((d₀ + u t₀) * conj (u (g t₀))).im ≠ 0) :
    ∃ F : ℂ × ℝ → ℝ, ContDiffAt ℝ 1 F (d₀, t₀) ∧
      (∀ᶠ t in 𝓝 t₀, F (d₀, t) = g t) ∧
      ∀ᶠ p in 𝓝 (d₀, t₀), ‖p.1 + u p.2 - u (F p)‖ = 1 := by
  let x := (d₀, t₀)
  let s := g t₀
  have hc : ContDiffAt ℝ 1 chordSq (x, s) := contDiff_chordSq.contDiffAt
  have hn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  have hinv : (fderiv ℝ chordSq (x, s) ∘L .inr ℝ (ℂ × ℝ) ℝ).IsInvertible := by
    have hslice := (slice_hasDerivAt x s).hasFDerivAt_equiv (mul_ne_zero (by norm_num) htrans)
    exact ⟨_, hslice.unique (((hc.differentiableAt hn).hasFDerivAt).comp s
      (hasFDerivAt_prodMk_right x s))⟩
  have hbase : chordSq (x, s) = 1 := (chordSq_eq_one_iff x s).2 htrace.self_of_nhds
  refine ⟨hc.implicitFunction hn hinv, hc.contDiffAt_implicitFunction hn hinv, ?_, ?_⟩
  · have hpath : Tendsto (fun t => ((d₀, t), g t)) (𝓝 t₀) (𝓝 (x, s)) :=
      ((continuousAt_const.prodMk continuousAt_id).prodMk hg).tendsto
    filter_upwards [htrace, hpath.eventually (hc.eventually_apply_eq_iff_implicitFunction hn hinv)]
      with t ht he
    exact he.mp (((chordSq_eq_one_iff (d₀, t) (g t)).2 ht).trans hbase.symm)
  · filter_upwards [hc.eventually_apply_implicitFunction hn hinv] with p hp
    exact (chordSq_eq_one_iff p _).1 (hp.trans hbase)

/-- At a unit displacement, the transverse branch is exactly the identity on the base slice. -/
theorem exists_chordBranch {d₀ : ℂ} {t₀ : ℝ} (hd : ‖d₀‖ = 1)
    (htrans : (d₀ * conj (u t₀)).im ≠ 0) :
    ∃ F : ℂ × ℝ → ℝ, ContDiffAt ℝ 1 F (d₀, t₀) ∧
      (∀ᶠ t in 𝓝 t₀, F (d₀, t) = t) ∧
      ∀ᶠ p in 𝓝 (d₀, t₀), ‖p.1 + u p.2 - u (F p)‖ = 1 := by
  apply exists_chordBranch_of_trace (g := id) continuousAt_id
  · exact Eventually.of_forall (fun t => by simpa using hd)
  · simpa only [id_eq, add_mul, Complex.add_im, Complex.mul_conj, Complex.ofReal_im,
      add_zero] using htrans

/-- With coincident centers, either equilateral branch extends in the displacement variable. -/
theorem exists_chordBranch_zero_shift (t₀ : ℝ) {s : ℝ}
    (hs : s = Real.pi / 3 ∨ s = -(Real.pi / 3)) :
    ∃ F : ℂ × ℝ → ℝ, ContDiffAt ℝ 1 F (0, t₀) ∧
      (∀ᶠ t in 𝓝 t₀, F (0, t) = t + s) ∧
      ∀ᶠ p : ℂ × ℝ in 𝓝 (0, t₀), ‖p.1 + u p.2 - u (F p)‖ = 1 := by
  have hc : Real.cos s = 1 / 2 := by rcases hs with rfl | rfl <;> simp [Real.cos_pi_div_three]
  have hn : Real.sin s ≠ 0 := by rcases hs with rfl | rfl <;> simp [Real.sin_pi_div_three]
  have hrot (t : ℝ) : u t * conj (u (t + s)) = conj (u s) := by
    have hadd : u (t + s) = u t * u s := by simp [u, add_mul, Complex.exp_add]
    rw [hadd, map_mul, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_u]
    simp
  apply exists_chordBranch_of_trace (g := fun t => t + s) (by fun_prop)
  · refine Eventually.of_forall fun t => (chordSq_eq_one_iff (0, t) (t + s)).1 ?_
    change Complex.normSq ((0 : ℂ) + u t - u (t + s)) = 1
    rw [zero_add, Complex.normSq_sub, hrot, Complex.conj_re, u_re, hc]
    norm_num [Complex.normSq_eq_norm_sq]
  · simpa [hrot] using hn

end HNChord15
