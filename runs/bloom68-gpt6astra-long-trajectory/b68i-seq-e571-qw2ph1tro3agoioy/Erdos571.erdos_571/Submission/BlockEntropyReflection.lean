import Submission.BlockEntropyGluing

/-!
# Changing an endpoint marginal and reflecting at a midpoint

A half-bridge may be any finite probability space: in particular it may retain
all the internal vertices of a walk. Rebase its endpoint from `π` to `μ`, then
glue two copies over their midpoint. This proves the exact cost
`2 KL(μ || π) - KL(ν || πmid)`. No positivity property of a block kernel is used.
-/

noncomputable section
open scoped Classical

namespace Erdos571.BlockEntropy.Law
open Finset

variable {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]

theorem AC.mul_density {q p : Law X} (h : AC q p) (x : X) :
    p x * (q x / p x) = q x := by
  by_cases hp : p x = 0
  · simp [hp, h x hp]
  · field_simp

/-- Replace one marginal, retaining exactly the original conditional law. -/
def rebase (p : Law A) (f : A → X) (μ : Law X) (h : AC μ (p.map f)) : Law A where
  mass x := p x * (μ (f x) / p.map f (f x))
  nonneg x := mul_nonneg (p.nonneg x) (div_nonneg (μ.nonneg _) ((p.map f).nonneg _))
  total := by
    change p.expect (fun x => μ (f x) / p.map f (f x)) = 1
    rw [← expect_map p f (fun y => μ y / p.map f y)]
    simp_rw [expect, h.mul_density]
    exact μ.total

@[simp] theorem rebase_apply (p : Law A) (f : A → X) (μ : Law X)
    (h : AC μ (p.map f)) (x : A) :
    p.rebase f μ h x = p x * (μ (f x) / p.map f (f x)) := rfl

theorem rebase_ac (p : Law A) (f : A → X) (μ : Law X)
    (h : AC μ (p.map f)) : AC (p.rebase f μ h) p := by
  intro x hx
  simp [rebase, hx]

/-- Changing a marginal really gives the prescribed marginal, even at zero atoms. -/
theorem expect_rebase (p : Law A) (f : A → X) (μ : Law X)
    (h : AC μ (p.map f)) (k : X → ℝ) :
    (p.rebase f μ h).expect (fun x => k (f x)) = μ.expect k := by
  calc
    _ = p.expect (fun x => (μ (f x) / p.map f (f x)) * k (f x)) := by
      apply Finset.sum_congr rfl
      intro x _
      change (p x * (μ (f x) / p.map f (f x))) * k (f x) = _
      ring
    _ = (p.map f).expect (fun y => (μ y / p.map f y) * k y) :=
      (expect_map p f (fun y => (μ y / p.map f y) * k y)).symm
    _ = μ.expect k := by
      unfold expect
      simp_rw [← mul_assoc, h.mul_density]

@[simp] theorem map_rebase (p : Law A) (f : A → X) (μ : Law X)
    (h : AC μ (p.map f)) : (p.rebase f μ h).map f = μ := by
  ext y
  have he := expect_rebase p f μ h (fun x => if x = y then (1 : ℝ) else 0)
  simpa only [expect, mul_ite, mul_one, mul_zero, map_apply, sum_ite_eq', mem_univ, if_true] using he

/-- Adding original conditional branches has zero additional information cost. -/
theorem kl_rebase (p : Law A) (f : A → X) (μ : Law X) (h : AC μ (p.map f)) :
    kl (p.rebase f μ h) p = kl μ (p.map f) := by
  let q := p.rebase f μ h
  calc
    kl q p = q.expect (fun x => Real.log (μ (f x)) - Real.log (p.map f (f x))) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hq : q x = 0
      · simp [hq]
      · have hqpos : 0 < q x := lt_of_le_of_ne (q.nonneg x) (Ne.symm hq)
        have hp := (p.rebase_ac f μ h).pos hqpos
        have hm : μ (f x) ≠ 0 := by
          intro hz
          apply hq
          simp [q, rebase, hz]
        have hπ := p.map_pos f hp
        have he : Real.log (q x) = Real.log (p x) +
            (Real.log (μ (f x)) - Real.log (p.map f (f x))) := by
          change Real.log (p x * (μ (f x) / p.map f (f x))) = _
          rw [Real.log_mul (ne_of_gt hp) (div_ne_zero hm (ne_of_gt hπ)),
            Real.log_div hm (ne_of_gt hπ)]
        rw [he]
        ring
    _ = _ := expect_rebase p f μ h (fun y => Real.log (μ y) - Real.log (p.map f y))

/-- Both halves are retained; their midpoints are identified in support. -/
def reflection (p : Law A) (mid : A → Y) : Law (A × A) := p.glue p mid mid rfl

@[simp] theorem map_reflection_left (p : Law A) (mid : A → Y) (endpt : A → X) :
    (p.reflection mid).map (endpt ∘ Prod.fst) = p.map endpt := by
  rw [← map_map, reflection, map_glue_fst]

@[simp] theorem map_reflection_right (p : Law A) (mid : A → Y) (endpt : A → X) :
    (p.reflection mid).map (endpt ∘ Prod.snd) = p.map endpt := by
  rw [← map_map, reflection, map_glue_snd]

theorem reflection_ac (p : Law A) (endpt : A → X) (mid : A → Y)
    (μ : Law X) (h : AC μ (p.map endpt)) :
    AC ((p.rebase endpt μ h).reflection mid) (p.reflection mid) :=
  (p.rebase_ac endpt μ h).glue (p.rebase_ac endpt μ h) mid mid rfl rfl

/-- The reflection identity, with the actual midpoint marginal, not an assumed
bridge entropy estimate. It covers midpoint laws on a different bipartition. -/
theorem kl_reflection (p : Law A) (endpt : A → X) (mid : A → Y)
    (μ : Law X) (h : AC μ (p.map endpt)) :
    kl ((p.rebase endpt μ h).reflection mid) (p.reflection mid) =
      2 * kl μ (p.map endpt) -
        kl ((p.rebase endpt μ h).map mid) (p.map mid) := by
  rw [reflection, reflection, kl_glue (p.rebase_ac endpt μ h) (p.rebase_ac endpt μ h),
    kl_rebase]
  ring

/-- Reversal invariance gives equal endpoint marginals; no PSD claim occurs. -/
theorem map_eq_of_reversal (p : Law A) (left right : A → X) (rev : A ≃ A)
    (hp : ∀ x, p (rev x) = p x) (he : ∀ x, right (rev x) = left x) :
    p.map left = p.map right := by
  ext y
  change (∑ x, if left x = y then p x else 0) = ∑ x, if right x = y then p x else 0
  rw [← rev.sum_comp (fun x => if right x = y then p x else 0)]
  simp_rw [he, hp]

/-- Tilting the same reversal-invariant block profile preserves equality of its
endpoint marginals. Symmetry alone is all that is required of the block. -/
theorem tilt_endpoints (p : Law A) (left right : A → X) (rev : A ≃ A)
    (hp : ∀ x, p (rev x) = p x) (he : ∀ x, right (rev x) = left x)
    (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (hδ : 0 < p.expect f)
    (hr : ∀ x, f (rev x) = f x) :
    (p.tilt f hf hδ).map left = (p.tilt f hf hδ).map right := by
  apply map_eq_of_reversal _ left right rev _ he
  intro x
  simp only [tilt_apply, hp, hr]

end Erdos571.BlockEntropy.Law
