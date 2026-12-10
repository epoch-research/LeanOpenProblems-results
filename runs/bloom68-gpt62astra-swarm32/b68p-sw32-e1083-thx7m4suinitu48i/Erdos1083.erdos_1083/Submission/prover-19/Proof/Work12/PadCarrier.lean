import Submission.Proof.Work12.PadModel

/-! # Choosing a canonical component that maps onto a prescribed carrier

The marked null site `x` detects a vector `k` of the projection kernel. Start a
hyperbolic pair at `x`. If the restricted quadratic form factors, its `x`-orthogonal
hyperplane is totally null and still surjects: any lift can be corrected by a multiple
of `k` to land in that hyperplane. If it does not factor, use the whole preimage.
-/

namespace Erdos1083.Pad12
open PolarClaims5
open Module (finrank)

variable {W Z : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]

private theorem pair_at (D : LinearMap.BilinForm ℝ W) (hs : D.IsSymm) {x k : W}
    (hxx : D x x = 0) (hxk : D x k ≠ 0) : ∃ H : QuadricCore.Pair D, H.e = x := by
  let y := QuadricCore.ray D x k
  have hy : D y y = 0 := QuadricCore.ray_null hs hxx k
  have hxy : D x y ≠ 0 := by
    rw [show D x y = -(2 * D x k ^ 2) from QuadricCore.ray_pair hxx k]
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero (pow_ne_zero _ hxk))
  refine ⟨⟨x, (D x y)⁻¹ • y, hxx, ?_, ?_⟩, rfl⟩ <;> simp [hy, hxy]

variable [FiniteDimensional ℝ W]

/-- Exact dimension of the inverse image for a surjection (including a nontrivial kernel). -/
theorem finrank_fiber (π : W →ₗ[ℝ] Z) (hπ : Function.Surjective π) (U : Space Z) :
    finrank ℝ (U.comap π) = finrank ℝ U + finrank ℝ π.ker := by
  have hmap : (U.comap π).map π = U := Submodule.map_comap_eq_self (by rw [π.range_eq_top_of_surjective hπ]; exact le_top)
  have h := (π.domRestrict (U.comap π)).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, hmap,
    (Submodule.comapSubtypeEquivOfLe (π.ker_le_comap (p := U))).finrank_eq, eq_comm] at h

/-- With a marked null site, some genuine canonical space of grade `d` maps *exactly*
onto `U`, whether the restricted quadric is irreducible or a pair of hyperplanes. -/
theorem exists_carrier_of_site (D : LinearMap.BilinForm ℝ W) (hs : D.IsSymm)
    (π : W →ₗ[ℝ] Z) (hπ : Function.Surjective π) (U : Space Z) {d : ℕ}
    (hd : finrank ℝ (U.comap π) = d + 2) {x k : W}
    (hx : π x ∈ U) (hk : π k = 0) (hxx : D x x = 0) (hxk : D x k ≠ 0) :
    ∃ L : Space W, L.map π = U ∧ RealCanon D d L := by
  let J := U.comap π
  let C := D.restrict J
  let x' : J := ⟨x, hx⟩
  let k' : J := ⟨k, show π k ∈ U from hk ▸ U.zero_mem⟩
  have hsC : C.IsSymm := QuadricCore.restrict_symm D hs J
  obtain ⟨H, he⟩ := pair_at C hsC (x := x') (k := k') hxx hxk
  obtain hfactor | hgood := H.factor_or_good hsC
  · -- As `k'` is not orthogonal to `H.e`, the first factor suffices.
    let T := (C H.e).ker
    have hc : C H.e k' ≠ 0 := he ▸ hxk
    refine ⟨T.map J.subtype, le_antisymm ?_ ?_, Or.inl ⟨?_, ?_⟩⟩
    · rintro _ ⟨_, ⟨v, _, rfl⟩, rfl⟩
      exact v.property
    · intro u hu
      obtain ⟨w, hw⟩ := hπ u
      let t : J := ⟨w, show π w ∈ U from hw ▸ hu⟩
      let c := C H.e t / C H.e k'
      let v := t - c • k'
      have hv : v ∈ T := by
        change C H.e (t - (C H.e t / C H.e k') • k') = 0
        simp [hc]
      refine ⟨(v : W), ⟨v, hv, rfl⟩, ?_⟩
      change π (w - c • k) = u
      simp [hk, hw]
    · have hT : QuadricCore.TotallyNull C T := QuadricCore.totallyNull_of_nulls hsC (fun v hv => by
        rw [hfactor, show C H.e v = 0 from hv]; ring)
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
      exact hT v hv w hw
    · rw [Submodule.finrank_map_subtype_eq]
      have hT : finrank ℝ T + 1 = finrank ℝ J := H.kernel_finrank
      change finrank ℝ J = d + 2 at hd
      omega
  · refine ⟨J, Submodule.map_comap_eq_self ?_, Or.inr ⟨hgood, hd⟩⟩
    rw [π.range_eq_top_of_surjective hπ]
    exact le_top

end Erdos1083.Pad12
