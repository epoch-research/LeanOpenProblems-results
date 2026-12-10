import Mathlib

/-!
# Measurable functions with polynomial first differences

All differences are taken modulo Lebesgue null sets, separately for each **fixed**
step. No integrability of the original function is assumed. Subtract a polynomial
primitive for the unit difference. The residual is 1-periodic a.e., so each of its
polynomial differences, being periodic, is constant. These constants form a
measurable additive homomorphism (integrate the *difference* on a unit interval).
-/

namespace E101.Ridge
open MeasureTheory Measure Filter Set Polynomial Function
noncomputable section

/-- Equality to the evaluation of an ordinary real polynomial, modulo null sets. -/
def AEPoly (f : ℝ → ℝ) : Prop := ∃ p : ℝ[X], f =ᵐ[volume] fun x ↦ p.eval x

theorem aeShift {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {μ : Measure G} [μ.IsAddRightInvariant] {p : G → Prop} (h : ∀ᵐ x ∂μ, p x) (a : G) :
    ∀ᵐ x ∂μ, p (x + a) := (measurePreserving_add_right μ a).quasiMeasurePreserving.ae h

theorem AEPoly.shift {f : ℝ → ℝ} (hf : AEPoly f) (h : ℝ) : AEPoly (fun x ↦ f (x+h)) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p.comp (X + C h), ?_⟩
  filter_upwards [aeShift hp h] with x hx
  simpa using hx

theorem AEPoly.sub {f g : ℝ → ℝ} (hf : AEPoly f) (hg : AEPoly g) : AEPoly (fun x ↦ f x - g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q, by filter_upwards [hp,hq] with x hx hy; simp [hx,hy]⟩

theorem AEPoly.const_mul {f : ℝ → ℝ} (hf : AEPoly f) (a : ℝ) : AEPoly (fun x ↦ a * f x) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨C a * p, by filter_upwards [hp] with x hx; simp [hx]⟩

private theorem unit_primitive (p : ℝ[X]) :
    ∃ q : ℝ[X], ∀ x : ℝ, q.eval (x+1) - q.eval x = p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := jh
    exact ⟨P+Q, fun x ↦ by simp only [eval_add]; linarith [hP x, hQ x]⟩
  | monomial n a =>
    let B := (Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℝ)
    have hb : B.comp (1+X) = B + (n+1) • X^n := by
      simpa [B, Polynomial.map_comp, nsmul_eq_mul] using
        congrArg (Polynomial.map (algebraMap ℚ ℝ)) (Polynomial.bernoulli_comp_one_add_X (n+1))
    refine ⟨C (a / (n+1)) * B, fun x ↦ ?_⟩
    have h := congrArg (Polynomial.eval x) hb
    simp [nsmul_eq_mul] at h
    rw [add_comm 1 x] at h
    simp only [eval_mul, eval_C, eval_monomial, h]
    field_simp
    ring

private theorem eq_const_of_periodic_poly (p : ℝ[X]) (hp : Periodic (fun x ↦ p.eval x) 1) :
    ∀ x : ℝ, p.eval x = p.eval 0 := by
  have he : p = C (p.eval 0) := by
    apply p.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n,rfl⟩
    simpa using hp.nat_mul n 0
  intro x
  conv_lhs => rw [he, eval_C]

private theorem aePoly_of_const_differences {r : ℝ → ℝ} (hr : Measurable r)
    (hd : ∀ h : ℝ, ∃ b : ℝ, ∀ᵐ x, r (x+h) - r x = b) : AEPoly r := by
  let c (h : ℝ) := ∫ x in Ioc (0:ℝ) 1, r (x+h) - r x
  have hc (h : ℝ) : ∀ᵐ x, r (x+h) - r x = c h := by
    obtain ⟨b,hb⟩ := hd h
    have e : c h = b := by
      change (∫ x in Ioc (0:ℝ) 1, r (x+h) - r x) = b
      rw [integral_congr_ae (g := fun _ ↦ b) (ae_restrict_of_ae hb), setIntegral_const,
        Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
    rwa [e]
  have hadd (h k : ℝ) : c (h+k) = c h + c k := by
    obtain ⟨x,hx,hy,hz⟩ := ((hc (h+k)).and ((hc h).and (aeShift (hc k) h))).exists
    rw [← add_assoc] at hx
    linarith
  let C₀ : ℝ →+ ℝ := { toFun := c, map_zero' := by have := hadd 0 0; simp_all,
                        map_add' := hadd }
  have hm : Measurable C₀ := by
    have hm' : Measurable (fun z : ℝ × ℝ ↦ r (z.2+z.1) - r z.2) := by fun_prop
    exact (hm'.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable
  let L := C₀.toRealLinearMap (Measure.AddMonoidHom.continuous_of_measurable C₀ hm)
  have hlin (h : ℝ) : c h = h * c 1 := by simpa [L, C₀] using L.map_smul h (1:ℝ)
  have hall : ∀ᵐ h : ℝ, ∀ᵐ x : ℝ, r (x+h) - r x = c h := ae_of_all _ hc
  have hs : MeasurableSet {z : ℝ × ℝ | r (z.2+z.1) - r z.2 = c z.1} :=
    measurableSet_eq_fun (by fun_prop) ((show Measurable c from hm).comp measurable_fst)
  obtain ⟨z,hz⟩ := ((ae_ae_comm hs).mp hall).exists
  refine ⟨C (r z - z*c 1) + X * C (c 1), ?_⟩
  filter_upwards [aeShift hz (-z)] with x hx
  rw [show z+(x+ -z) = x by ring, hlin] at hx
  simp only [eval_add, eval_mul, eval_C, eval_X]
  linarith

/-- If every real first difference of a finite measurable function is a.e. a
polynomial, so is the function. There is no uniform degree hypothesis. -/
theorem aePoly_of_differences {f : ℝ → ℝ} (hf : Measurable f)
    (hd : ∀ h : ℝ, AEPoly (fun x ↦ f (x+h) - f x)) : AEPoly f := by
  obtain ⟨p,hp⟩ := hd 1
  obtain ⟨q,hq⟩ := unit_primitive p
  let r (x : ℝ) := f x - q.eval x
  have hper : ∀ᵐ x, r (x+1) = r x := by
    filter_upwards [hp] with x hx
    dsimp [r] at *
    linarith [hq x]
  have hr (h : ℝ) : ∃ b : ℝ, ∀ᵐ x, r (x+h) - r x = b := by
    obtain ⟨s,hs⟩ := hd h
    let P := s - q.comp (X + C h) + q
    have hP : ∀ᵐ x, r (x+h) - r x = P.eval x := by
      filter_upwards [hs] with x hx
      simp [P,r] at *
      linarith
    have per : Periodic (fun x ↦ P.eval x) 1 := by
      apply congrFun (Measure.eq_of_ae_eq (μ := volume) (f := fun x ↦ P.eval (x+1))
        (g := fun x ↦ P.eval x) ?_ (P.continuous.comp (continuous_id.add continuous_const)) P.continuous)
      filter_upwards [aeShift hP 1, hP, aeShift hper h, hper] with x a b c d
      rw [add_right_comm x 1 h, c, d] at a
      exact a.symm.trans b
    exact ⟨P.eval 0, hP.mono fun x hx ↦ hx.trans (eq_const_of_periodic_poly P per x)⟩
  obtain ⟨s,hs⟩ := aePoly_of_const_differences (hr := hf.sub q.continuous.measurable) hr
  refine ⟨s+q, ?_⟩
  filter_upwards [hs] with x hx
  change f x - q.eval x = s.eval x at hx
  simp only [eval_add]
  linarith

end
end E101.Ridge
