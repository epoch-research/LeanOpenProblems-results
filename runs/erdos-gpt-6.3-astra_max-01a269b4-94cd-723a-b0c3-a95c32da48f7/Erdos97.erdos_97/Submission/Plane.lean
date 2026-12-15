import Submission.Configuration

/-!
# The planar counterexample

Transport the complex configuration to the Euclidean plane. Each support
functional has a unique maximizer, so the convex hull of all the other points
is in an open half-plane missing that maximizer.
-/

namespace Erdos97.Construction
open EuclideanGeometry Finset

theorem planar_configuration :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
      ∀ p ∈ A, ∃ r : ℝ, r > 0 ∧ (A.filter fun q ↦ dist p q = r).card ≥ 4 := by
  let _ := Fintype.ofFinite Site
  obtain ⟨z, n, hs, hfour⟩ := configuration
  let e := Complex.orthonormalBasisOneI.repr
  let x : Site → ℝ² := fun p => e (z p)
  let L (p : Site) := innerₗ ℝ² (e (n p))
  have support (p q : Site) (h : p ≠ q) : L p (x q) < L p (x p) := by
    change inner ℝ (e (n p)) (e (z q)) < inner ℝ (e (n p)) (e (z p))
    rw [← sub_neg, ← inner_sub_right, ← map_sub, e.inner_map_map, Complex.inner, mul_comm]
    exact hs p q h
  have inj : Function.Injective x := by
    intro p q he
    by_contra hne
    have h := support p q hne
    rw [he] at h
    exact h.false
  let A := univ.image x
  have mem (p : Site) : x p ∈ A := mem_image_of_mem x (mem_univ p)
  refine ⟨A, univ_nonempty.image x, ?_, ?_⟩
  · intro y hy hyc
    obtain ⟨p, -, rfl⟩ := mem_image.mp hy
    have hsub : (A : Set ℝ²) \ {x p} ⊆ {v | L p v < L p (x p)} := by
      rintro v ⟨hv, hne⟩
      obtain ⟨q, -, rfl⟩ := mem_image.mp hv
      apply support p q
      rintro rfl
      exact hne rfl
    have hlt : L p (x p) < L p (x p) :=
      convexHull_min hsub (convex_halfSpace_lt (L p).isLinear _) hyc
    exact hlt.false
  · intro y hy
    obtain ⟨p, -, rfl⟩ := mem_image.mp hy
    obtain ⟨f, R, hfi, hf⟩ := hfour p
    have hd (i : Fin 4) : dist (x p) (x (f i)) = R := by
      unfold x
      rw [e.isometry.dist_eq, dist_comm, dist_eq_norm, (hf i).2]
    refine ⟨R, ?_, ?_⟩
    · rw [← hd 0]
      exact dist_pos.mpr (inj.ne (hf 0).1.symm)
    · change 4 ≤ _
      rw [← card_fin 4]
      refine card_le_card_of_injOn (x ∘ f) ?_ (inj.comp hfi).injOn
      exact fun i _ => mem_filter.mpr ⟨mem _, hd i⟩

end Erdos97.Construction
