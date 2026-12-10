import Submission.BuildFrame
import Submission.Supports
import Submission.Stars

/-!
# Passage to the Euclidean polygon

The 336 labels comprise the six rotations/reflections of seven frames of eight
points. We realize the scaled coordinates as Euclidean points, use the strict
support at each label to place the other points in an open half-space, and
use the four head labels of its star to bound the distance-filter cardinal.
-/

namespace Polygon97
open EuclideanGeometry

noncomputable section

private def realize (p : Pt) : ℝ² := !₂[p.1, Real.sqrt 3 * p.2]

private theorem realize_dist_sq (p q : Pt) : dist (realize p) (realize q) ^ 2 = d2 p q := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (p.1-q.1)^2 + (Real.sqrt 3*p.2-Real.sqrt 3*q.2)^2 = _
  rw [← mul_sub, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rfl

/-- A linear functional expressed in the original scaled coordinates. -/
private def functional (s t : ℝ) : ℝ² →ₗ[ℝ] ℝ :=
  s • PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0 + (t / Real.sqrt 3) • PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1

private theorem functional_realize (s t : ℝ) (p : Pt) :
    functional s t (realize p) = s*p.1+t*p.2 := by
  change s*p.1+(t/Real.sqrt 3)*(Real.sqrt 3*p.2) = _
  field_simp

/-- The counterexample, with its size and pinned positive-radius multiplicities. -/
theorem counterexample : ∃ A : Finset ℝ², A.card = 336 ∧ ConvexIndep A ∧
    ∀ p ∈ A, ∃ r : ℝ, 0 < r ∧ 4 ≤ (A.filter fun q ↦ dist p q = r).card := by
  classical
  obtain ⟨g, q, he, hg, hq⟩ := frameExists
  let P := fun a => realize (site g q a)
  let A := Finset.univ.image P
  have supports (a : Label) : ∃ L : ℝ² →ₗ[ℝ] ℝ, ∀ b ≠ a, L (P b) < L (P a) := by
    obtain ⟨s,t,h⟩ := frameSupports g q hg hq a
    exact ⟨functional s t, fun b hn => by simpa only [P, functional_realize] using h b hn⟩
  have hinj : Function.Injective P := by
    intro a b hab
    by_contra hn
    obtain ⟨L,h⟩ := supports b
    exact (h a hn).ne (congrArg L hab)
  refine ⟨A, ?_, ?_, ?_⟩
  · unfold A
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    norm_num [Label]
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨L,h⟩ := supports a
    have sub : (A : Set ℝ²) \ {P a} ⊆ {z | L z < L (P a)} := by
      rintro z ⟨hz, hz'⟩
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
      exact h b (fun hba => hz' (by simp [hba]))
    intro hmem
    exact lt_irrefl (L (P a)) (convexHull_min sub (convex_halfSpace_lt L.isLinear _) hmem)
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨f, hf, hne, heq⟩ := frameStars g q he a
    let r := dist (P a) (P (f 0))
    have hr : 0 < r := dist_pos.mpr (fun H => hne 0 (hinj H).symm)
    have hd (k : Fin 4) : dist (P a) (P (f k)) = r := by
      apply (sq_eq_sq₀ dist_nonneg hr.le).mp
      simpa only [P, r, realize_dist_sq] using heq k
    refine ⟨r, hr, ?_⟩
    let heads := Finset.univ.image (P ∘ f)
    have sub : heads ⊆ A.filter (fun z ↦ dist (P a) z = r) := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem P (Finset.mem_univ _), hd k⟩
    have size : heads.card = 4 := by simp [heads, Finset.card_image_of_injective _ (hinj.comp hf)]
    simpa only [size] using Finset.card_le_card sub

end
end Polygon97
