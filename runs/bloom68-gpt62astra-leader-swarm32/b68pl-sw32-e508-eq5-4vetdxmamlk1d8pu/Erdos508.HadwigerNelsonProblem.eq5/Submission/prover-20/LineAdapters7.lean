import Submission.LineContinuity7

noncomputable section
namespace HN.LineContinuity
open Filter Topology Set Submodule
open scoped InnerProductSpace ComplexConjugate
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {A : Type*} [AddCommGroup A] [Module ℚ A] (T : Trans A 𝕜 E)

theorem mem_lineSub_of_continuousAt_zero {f : E} {v : A}
    (h : ContinuousAt (fun q : ℚ => T.act (q • v) f) 0) : f ∈ lineSub T v := by
  change Continuous _
  rw [Metric.continuous_iff]
  rw [Metric.continuousAt_iff] at h
  intro b ε hε
  obtain ⟨δ,hδ,h'⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  intro a ha
  have hh := h' (x := a-b) (by simpa [dist_eq_norm] using ha)
  simp only [zero_smul, T.act_zero] at hh
  rw [show T.act (a • v) f = T.act (b • v) (T.act ((a-b) • v) f) by
    rw [← T.act_add, ← add_smul]; congr 2; abel, (T.act (b • v)).dist_map]
  exact hh

section Metric
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℚ B] (S : Trans B 𝕜 E)

theorem contSub_le_lineSub (v : B) : contSub S.act ≤ lineSub S v := by
  intro x h
  exact (mem_contSub _ _).mpr (h.comp (continuous_id.smul continuous_const))

variable [CompleteSpace E]

theorem contProj_of_split {g b f : E} {v : B} (hs : f=g+b)
    (hc : Continuous (fun x : B => S.act x g)) (hb : b ∈ (lineSub S v)ᗮ) :
    (contSub S.act).starProjection f = g := by
  apply Submodule.eq_starProjection_of_mem_orthogonal hc
  simpa [hs] using Submodule.orthogonal_le (contSub_le_lineSub S v) hb

/-- The continuous factor of a rotation-invariant observable is itself rotation-invariant;
the orthogonal residual is invariant as well. No spectral measures needed. -/
theorem fixed_of_line_proj {z w : B} (r : E ≃ₗᵢ[𝕜] E) {f g : E}
    (hrf : r f=f) (hr : ∀ (q : ℚ) x, r (S.act (q • z) x) = S.act (q • w) (r x))
    (hz : (lineSub S z).starProjection f=g) (hw : (lineSub S w).starProjection f=g) :
    r g=g ∧ r (f-g)=f-g := by
  have hg : r g=g := by simpa [hrf,hw,hz] using lineProj_intertwine S z w r hr f
  exact ⟨hg, by rw [map_sub, hrf, hg]⟩

end Metric

local notation "KA" => algebraicClosure ℚ ℂ

private theorem sqrt_closed {t : ℝ} (ht : 0 ≤ t) (h : (t : ℂ) ∈ KA) :
    (Real.sqrt t : ℂ) ∈ KA := by
  apply mem_algebraicClosure_iff'.mpr <| IsIntegral.of_pow (n := 2) (by decide) ?_
  rw [← Complex.ofReal_pow, Real.sq_sqrt ht]
  exact mem_algebraicClosure_iff'.mp h

private theorem norm_closed {z : ℂ} (h : z ∈ KA) : (‖z‖ : ℂ) ∈ KA := by
  apply mem_algebraicClosure_iff'.mpr <| IsIntegral.of_pow (n := 2) (by decide) ?_
  rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
  have hc : conj z ∈ KA := (map_mem_algebraicClosure_iff (Complex.conjAe.restrictScalars ℚ).toAlgHom).mpr h
  exact mem_algebraicClosure_iff'.mp ((KA).mul_mem h hc)

/-- Rational-radius chords stay inside the algebraic plane. -/
theorem alg_small_chords (a : ℚ) (ha : 0<a) (z : KA) (hz : ‖z‖ ≤ 2 * (a:ℝ)) :
    ∃ w w' : KA, z = w+w' ∧ ‖w‖=(a:ℝ) ∧ ‖w'‖=(a:ℝ) := by
  have har : 0 < (a : ℝ) := by exact_mod_cast ha
  let r : ℝ := ‖(z : ℂ)‖ / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : r ≤ (a : ℝ) := by change ‖(z:ℂ)‖ ≤ 2 * (a:ℝ) at hz; dsimp [r]; linarith
  have hsq : 0 ≤ (a:ℝ)^2 - r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ (a:ℝ)+r by linarith)]
  let b := Real.sqrt ((a : ℝ)^2-r^2)
  have hb : b^2 = (a:ℝ)^2 - r^2 := Real.sq_sqrt hsq
  have hc : (r:ℂ) ∈ KA := by
    dsimp only [r]; rw [Complex.ofReal_div,Complex.ofReal_ofNat]
    exact (KA).div_mem (norm_closed z.property) ((KA).natCast_mem 2)
  have hb' : (b:ℂ) ∈ KA := by
    apply sqrt_closed hsq
    push_cast
    exact (KA).sub_mem ((KA).pow_mem ((KA).algebraMap_mem a) 2) ((KA).pow_mem hc 2)
  have hi : Complex.I ∈ KA := by
    apply mem_algebraicClosure_iff'.mpr <| IsIntegral.of_pow (n := 2) (by decide) ?_
    rw [Complex.I_sq]; exact isIntegral_one.neg
  let q : ℂ := ⟨r,b⟩
  let q' : ℂ := ⟨r,-b⟩
  have hq : q ∈ KA := by simpa [q,Complex.mk_eq_add_mul_I] using (KA).add_mem hc ((KA).mul_mem hb' hi)
  have hq' : q' ∈ KA := by simpa [q',Complex.mk_eq_add_mul_I] using (KA).add_mem hc ((KA).mul_mem ((KA).neg_mem hb') hi)
  have hqN : ‖q‖=(a:ℝ) := by
    have h := Complex.sq_norm q
    simp only [q, Complex.normSq_apply] at h
    nlinarith [norm_nonneg q]
  have hqN' : ‖q'‖=(a:ℝ) := by
    have h := Complex.sq_norm q'
    simp only [q', Complex.normSq_apply] at h
    nlinarith [norm_nonneg q']
  let d := (z : ℂ) / (‖(z : ℂ)‖ : ℂ)
  by_cases h : z = 0
  · refine ⟨(a:KA), -(a:KA), by simp [h], ?_, ?_⟩ <;>
      simpa [norm_neg, Rat.norm_cast_real] using (show ‖(a:ℂ)‖ = (a:ℝ) by simp [Complex.norm_ratCast, ha.le])
  have h0 : (z : ℂ) ≠ 0 := by intro h'; exact h (Subtype.ext h')
  have hn := norm_ne_zero_iff.mpr h0
  have hd : ‖d‖ = 1 := by simp [d,hn]
  have hd' : d∈KA := (KA).div_mem z.property (norm_closed z.property)
  refine ⟨⟨d*q,(KA).mul_mem hd' hq⟩,⟨d*q',(KA).mul_mem hd' hq'⟩,?_,?_,?_⟩
  · apply Subtype.ext; change (z:ℂ) = d*q+d*q'
    have hsum : q+q'=(‖(z:ℂ)‖ : ℂ) := by apply Complex.ext <;> simp [q,q',r]
    rw [← mul_add,hsum]; simp [d,hn]
  · change ‖d*q‖ = (a:ℝ); rw [norm_mul,hd,hqN,one_mul]
  · change ‖d*q'‖ = (a:ℝ); rw [norm_mul,hd,hqN',one_mul]

/-- Multiplicative rotations of a normed field give intertwiners between *any* two
lines of equal length, including the vacuous zero-line case. -/
theorem rotation_for_lines {B : Type*} [NormedField B] [NormedAlgebra ℚ B]
    (S : Trans B 𝕜 E) (f : E)
    (R : ∀ u : B, ‖u‖ = 1 → E ≃ₗᵢ[𝕜] E)
    (hf : ∀ u h, R u h f = f)
    (H : ∀ u h v x, R u h (S.act v x) = S.act (u*v) (R u h x))
    (z w : B) (hwz : ‖z‖ = ‖w‖) :
    ∃ r : E ≃ₗᵢ[𝕜] E, r f=f ∧ ∀ (q : ℚ) x, r (S.act (q•z) x) = S.act (q•w) (r x) := by
  by_cases hz : z = 0
  · have hw : w=0 := norm_eq_zero.mp (by simpa [hz] using hwz.symm)
    refine ⟨LinearIsometryEquiv.refl 𝕜 E, rfl, ?_⟩
    simp [hz,hw]
  have h : ‖w/z‖ = 1 := by rw [norm_div, ← hwz, div_self (norm_ne_zero_iff.mpr hz)]
  refine ⟨R _ h, hf _ h, ?_⟩
  intro q x
  rw [H, mul_smul_comm, div_mul_cancel₀ w hz]

end HN.LineContinuity
#print axioms HN.LineContinuity.alg_small_chords
#print axioms HN.LineContinuity.contProj_of_split
