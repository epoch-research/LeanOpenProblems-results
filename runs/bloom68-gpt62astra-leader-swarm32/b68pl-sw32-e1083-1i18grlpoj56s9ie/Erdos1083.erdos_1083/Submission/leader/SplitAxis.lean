import Submission.SphericalAngular

/-! # A coordinate reflection and the spherical secant scale

`SplitAxis.flip` has the literal signed coordinate formula, also after a change
of scalars. At coordinate zero this recovers the `Fin.cons` convention of the
Householder split chart without importing the packet machinery.
-/

namespace Erdos1083.SplitAxis

open SphericalCoordinates

variable {n : ℕ}

/-- Negate just the coordinate `i0` in real Euclidean space. -/
noncomputable def flip (i0 : Fin n) : E n ≃ₗᵢ[ℝ] E n :=
  let f (v : E n) : E n := WithLp.toLp 2 fun j => if j = i0 then -v j else v j
  have hf : Function.Involutive f := by
    intro v
    ext j
    by_cases h : j = i0 <;> simp [f, h]
  { toFun := f
    invFun := f
    left_inv := hf
    right_inv := hf
    map_add' v w := by
      ext j
      by_cases h : j = i0 <;> simp [f, h, add_comm]
    map_smul' c v := by
      ext j
      by_cases h : j = i0 <;> simp [f, h]
    norm_map' v := by
      change ‖f v‖ = ‖v‖
      rw [EuclideanSpace.norm_eq (f v), EuclideanSpace.norm_eq v]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i0 <;> simp [f, h] }

@[simp] theorem flip_apply (i0 : Fin n) (v : E n) (j : Fin n) :
    flip i0 v j = if j = i0 then -v j else v j := rfl

/-- `true` selects the reflected component, `false` the identity component. -/
noncomputable def signedFlip (i0 : Fin n) (s : Bool) : E n ≃ₗᵢ[ℝ] E n :=
  if s then flip i0 else .refl ℝ (E n)

@[simp] theorem signedFlip_apply (i0 : Fin n) (s : Bool) (v : E n) (j : Fin n) :
    signedFlip i0 s v j = if s = true ∧ j = i0 then -v j else v j := by
  cases s <;> simp [signedFlip]

theorem map_flip_apply {K : Type*} [Ring K] (ρ : ℝ →+* K) (i0 : Fin n) (v : E n) (j : Fin n) :
    ρ (flip i0 v j) = if j = i0 then -ρ (v j) else ρ (v j) := by
  by_cases h : j = i0 <;> simp [h]

/-- After scalar extension, this is the `Fin.cons` tuple used by `HouseholderWalls.flip`. -/
theorem map_flip_zero {K : Type*} [Ring K] (ρ : ℝ →+* K) (v : E (n+1)) :
    ρ ∘ (flip 0 v).ofLp = Fin.cons (-ρ (v 0)) (Fin.tail (ρ ∘ v.ofLp)) := by
  funext j
  cases j using Fin.cases <;> simp [Function.comp_apply, Fin.tail_def, flip_apply]

end Erdos1083.SplitAxis

namespace Erdos1083.SphericalCoordinates

/-- The actual spherical secant scale is nonzero for distinct source endpoints. -/
theorem unitScale_ne_zero {d : ℕ} {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {R : Frame d} (hg : Good R P) {p q : E (d+1) × E (d+1)} (ha : p ∈ P ×ˢ P) (hb : q ∈ P ×ˢ P)
    (hne : p.1 ≠ q.1) : unitScale R p q ≠ 0 :=
  mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr
    (residual_ne_zero hp hn (Finset.mem_product.mp ha).1 (Finset.mem_product.mp hb).1 hne)))
    (hg.pair _ (Finset.mem_product.mp hb).1 _ (Finset.mem_product.mp hb).2)

end Erdos1083.SphericalCoordinates
