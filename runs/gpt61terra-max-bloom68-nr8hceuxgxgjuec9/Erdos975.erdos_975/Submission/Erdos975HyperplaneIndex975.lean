import Mathlib

/-!
Index and affine-coset identities underlying the ideal/hyperplane density
calculation.  These hold for arbitrary additive groups and do not state a
number-field asymptotic or an instance of the Erdős 975 theorem.
-/

namespace Erdos975HyperplaneIndex975

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- For a surjective additive homomorphism, the index of an additive
subgroup decomposes into the relative index on the kernel and the index of
its image.  The statement also uses mathlib's convention that an infinite
index is represented by zero. -/
theorem kernel_relative_index_mul_image_index
    (f : G →+ H) (hf : Function.Surjective f) (I : AddSubgroup G) :
    I.relIndex f.ker * (I.map f).index = I.index := by
  have h1 : I.relIndex (I ⊔ f.ker) = I.relIndex f.ker := by
    rw [sup_comm, AddSubgroup.relIndex_sup_right]
  have h2 : (I.map f).index = (I ⊔ f.ker).index := by
    rw [AddSubgroup.index_map, f.range_eq_top.mpr hf, AddSubgroup.index_top, mul_one]
  rw [h2, ← h1]
  exact AddSubgroup.relIndex_mul_index le_sup_left

/-- Once one point of a subgroup has the prescribed image, all points of
that affine fiber form a translate of the intersection with the kernel. -/
theorem affine_fiber_is_coset
    (f : G →+ H) (I : AddSubgroup G) (a x : G) (c : H)
    (ha : a ∈ I) (hac : f a = c) :
    (x ∈ I ∧ f x = c) ↔ (x - a ∈ I ∧ x - a ∈ f.ker) := by
  constructor
  · rintro ⟨hx, hxc⟩
    exact ⟨I.sub_mem hx ha, by simp [hxc, hac]⟩
  · rintro ⟨hx, hker⟩
    have hfx : f (x - a) = 0 := hker
    constructor
    · have := I.add_mem hx ha
      simpa using this
    · have hsum : f (x - a) + f a = f x := by simp
      rw [hfx, zero_add, hac] at hsum
      exact hsum.symm

#print axioms kernel_relative_index_mul_image_index
#print axioms affine_fiber_is_coset

end Erdos975HyperplaneIndex975
