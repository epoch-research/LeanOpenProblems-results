import Submission.Proof66.Work66.PairExpect

/-! Sitewise kernels for finite lists of exact representations. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66

open MeasureTheory
open scoped BigOperators

noncomputable def stateHit {A : Type*} (a x : A) : ℝ := by
  classical
  exact if x = a then 1 else 0

/-- A hit at a specified site in a possibly dependent family of state spaces. -/
noncomputable def siteHit {H : Type*} {X : H → Type*} (c : H) (a : X c)
    (h : H) (x : X h) : ℝ := by
  classical
  exact if e : c = h then stateHit (e ▸ a) x else 0

@[simp] theorem siteHit_same {H : Type*} {X : H → Type*} (c : H) (a x : X c) :
    siteHit c a c x = stateHit a x := by simp [siteHit]

@[simp] theorem siteHit_diff {H : Type*} {X : H → Type*} {c h : H} (hne : c ≠ h)
    (a : X c) (x : X h) : siteHit c a h x = 0 := by simp [siteHit, hne]

@[simp] theorem sum_siteHit {H : Type*} [Fintype H] {X : H → Type*} (c : H) (a : X c)
    (x : ∀ h, X h) : ∑ h, siteHit c a h (x h) = stateHit a (x c) := by
  classical
  rw [Finset.sum_eq_single c, siteHit_same]
  · intro i _ hne; exact siteHit_diff hne.symm _ _
  · simp

theorem integral_stateHit {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) (a : A) : (∫ x, stateHit a x ∂μ) = μ.real {a} := by
  classical
  have h : stateHit a = ({a} : Set A).indicator 1 := by
    ext x
    by_cases hx : x = a <;> simp [stateHit, hx]
  rw [h, integral_indicator_one (MeasurableSet.singleton _)]

theorem integral_siteHit_eq {H : Type*} [DecidableEq H] {X : H → Type*}
    [∀ h, MeasurableSpace (X h)] [∀ h, MeasurableSingletonClass (X h)]
    (μ : ∀ h, Measure (X h)) (c : H) (a : X c) (h : H) :
    (∫ x, siteHit c a h x ∂μ h) = if c = h then (μ c).real {a} else 0 := by
  by_cases e : c = h
  · subst h; simp [integral_stateHit]
  · simp [e]

@[simp] theorem sum_integral_siteHit {H : Type*} [Fintype H] {X : H → Type*}
    [∀ h, MeasurableSpace (X h)] [∀ h, MeasurableSingletonClass (X h)]
    (μ : ∀ h, Measure (X h)) (c : H) (a : X c) :
    (∑ h, ∫ x, siteHit c a h x ∂μ h) = (μ c).real {a} := by
  classical
  rw [Finset.sum_eq_single c]
  · simp_rw [siteHit_same, integral_stateHit]
  · intro i _ hne; simp [siteHit_diff hne.symm]
  · simp

section reps

variable {E H G : Type*} [Fintype E] {X : H → Type*} {Y : G → Type*}
variable (l : E → H) (r : E → G) (a : ∀ e, X (l e)) (b : ∀ e, Y (r e))

noncomputable def repPairKernel (h : H) (g : G) (x : X h) (y : Y g) : ℝ :=
  ∑ e, siteHit (l e) (a e) h x * siteHit (r e) (b e) g y

noncomputable def repPairCount (x : ∀ h, X h) (y : ∀ g, Y g) : ℝ :=
  ∑ e, stateHit (a e) (x (l e)) * stateHit (b e) (y (r e))

variable [Fintype H] [Fintype G]

theorem repPairKernel_sum (x : ∀ h, X h) (y : ∀ g, Y g) :
    ∑ h, ∑ g, repPairKernel l r a b h g (x h) (y g) = repPairCount l r a b x y := by
  simp_rw [repPairKernel, Finset.sum_comm (s := (Finset.univ : Finset G))
    (t := (Finset.univ : Finset E)), ← Finset.mul_sum, sum_siteHit]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_siteHit]
  rfl

variable [∀ h, Fintype (X h)] [∀ h, MeasurableSpace (X h)] [∀ h, MeasurableSingletonClass (X h)]
variable (μ : ∀ h, Measure (X h)) [∀ h, IsProbabilityMeasure (μ h)]

omit [Fintype G] in
theorem repPairKernel_cond_site (g : G) (y : Y g) :
    (∑ h, ∫ x, repPairKernel l r a b h g x y ∂μ h) =
      ∑ e, (μ (l e)).real {a e} * siteHit (r e) (b e) g y := by
  simp_rw [repPairKernel, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_mul_const]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_integral_siteHit]

omit [Fintype H] in
theorem repPairKernel_cond_row [DecidableEq H] (h : H) (y : ∀ g, Y g) :
    (∫ x, ∑ g, repPairKernel l r a b h g x (y g) ∂μ h) =
      ∑ e, (if l e = h then (μ (l e)).real {a e} else 0) * stateHit (b e) (y (r e)) := by
  simp_rw [repPairKernel, Finset.sum_comm (s := (Finset.univ : Finset G))
    (t := (Finset.univ : Finset E)), ← Finset.mul_sum, sum_siteHit,
    integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_mul_const, integral_siteHit_eq]

theorem repPairKernel_cond (y : ∀ g, Y g) :
    (∑ h, ∫ x, ∑ g, repPairKernel l r a b h g x (y g) ∂μ h) =
      ∑ e, (μ (l e)).real {a e} * stateHit (b e) (y (r e)) := by
  rw [pair_cond_transpose]
  simp_rw [repPairKernel_cond_site]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_siteHit]

variable [∀ g, Fintype (Y g)] [∀ g, MeasurableSpace (Y g)] [∀ g, MeasurableSingletonClass (Y g)]
variable (ν : ∀ g, Measure (Y g)) [∀ g, IsProbabilityMeasure (ν g)]

theorem repPairCount_expect :
    (∫ z : (∀ h, X h) × (∀ g, Y g), repPairCount l r a b z.1 z.2
      ∂(Measure.pi μ).prod (Measure.pi ν)) =
        ∑ e, (μ (l e)).real {a e} * (ν (r e)).real {b e} := by
  simp only [repPairCount]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [pair_one_pi μ ν (l e) (r e) (fun x y ↦ stateHit (a e) x * stateHit (b e) y)]
  simp_rw [integral_const_mul, integral_stateHit, integral_mul_const, integral_stateHit]

theorem repPairCount_expect_map {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (F : Ω → (∀ h, X h) × (∀ g, Y g)) (hm : AEMeasurable F ρ)
    (hmap : Measure.map F ρ = (Measure.pi μ).prod (Measure.pi ν)) :
    (∫ ω, repPairCount l r a b (F ω).1 (F ω).2 ∂ρ) =
      ∑ e, (μ (l e)).real {a e} * (ν (r e)).real {b e} := by
  let f := fun z : (∀ h, X h) × (∀ g, Y g) ↦ repPairCount l r a b z.1 z.2
  change (∫ ω, f (F ω) ∂ρ) = _
  rw [← integral_map hm (measurable_of_finite f).aestronglyMeasurable, hmap]
  exact repPairCount_expect l r a b μ ν

end reps

end Erdos66
