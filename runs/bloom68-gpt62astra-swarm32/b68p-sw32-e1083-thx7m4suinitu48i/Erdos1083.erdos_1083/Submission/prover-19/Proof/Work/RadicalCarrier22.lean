import Submission.Proof.Work.CanonicalCut

/-! # Canonical carriers under pullback of bilinear forms

`pullback_carriers` packages the order shift for full inverse images, the kernel
carrier, and the image of an order-zero carrier off the kernel. The field can be
`ℝ`; even symmetry and nondegeneracy are unnecessary for these assertions.
-/

namespace Erdos1083.RadicalCarrier22

open Module LinearMap Submodule Erdos1083.QuadricCore

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {B : LinearMap.BilinForm K V} {B' : LinearMap.BilinForm K W}

/-- Rank-nullity on the full inverse image of a subspace. -/
theorem finrank_comap_of_surjective [FiniteDimensional K V] (π : V →ₗ[K] W)
    (hπ : Function.Surjective π) (U : Submodule K W) :
    finrank K (U.comap π) = finrank K U + finrank K π.ker := by
  have h := (π.domRestrict (U.comap π)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective hπ,
    LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe (π.ker_le_comap (p := U))).finrank_eq] at h
  exact h.symm

/-- Both kinds of canonical carrier pull back, with order shifted by the nullity of `π`. -/
theorem carrier_comap_of_surjective [FiniteDimensional K V] (π : V →ₗ[K] W)
    (hπ : Function.Surjective π) (hB : ∀ x y, B x y = B' (π x) (π y))
    {ord : ℕ} {U : Submodule K W} (hU : Carrier B' ord U) :
    Carrier B (ord + finrank K π.ker) (U.comap π) := by
  have hdim := finrank_comap_of_surjective π hπ U
  rcases hU with ⟨hnull, hr⟩ | ⟨⟨g⟩, hr⟩
  · exact Or.inl ⟨fun x hx y hy => (hB x y).trans (hnull (π x) hx (π y) hy), by omega⟩
  · let lift (y : U) : U.comap π := ⟨Function.surjInv hπ (y : W), by
      change π (Function.surjInv hπ (y : W)) ∈ U
      rw [Function.surjInv_eq hπ y.val]
      exact y.property⟩
    have hlift (y : U) : π (lift y : V) = (y : W) := Function.surjInv_eq hπ _
    refine Or.inr ⟨⟨g.transfer lift ?_⟩, by omega⟩
    intro x y
    change B (lift x) (lift y) = B' x y
    rw [hB, hlift, hlift]

/-- When nonzero, the projective center is itself a canonical null flat. -/
theorem carrier_ker_of_pos (π : V →ₗ[K] W) (hB : ∀ x y, B x y = B' (π x) (π y))
    (hr : 0 < finrank K π.ker) : Carrier B (finrank K π.ker - 1) π.ker := by
  refine Or.inl ⟨?_, by omega⟩
  intro x _ y hy
  rw [hB, LinearMap.mem_ker.mp hy, map_zero]

/-- A `Good` triple is linearly independent, even without symmetry. In particular it
cannot lie in a two-dimensional space. -/
theorem three_le_finrank_of_good [FiniteDimensional K V] (g : Good B) : 3 ≤ finrank K V := by
  let v : Fin 3 → V := ![g.e, g.f, g.z]
  have hv : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    rw [Fin.sum_univ_three] at hc
    have hz := congrArg (fun x => B x g.z) hc
    simp [v, g.ez, g.fz, g.zz] at hz
    have hf := congrArg (B g.e) hc
    simp [v, g.ee, g.ef, g.ez] at hf
    have he := congrArg (fun x => B x g.f) hc
    simp [v, hz, g.ef, g.ff] at he
    intro i
    fin_cases i <;> assumption
  simpa using hv.fintype_card_le_finrank

/-- Canonical order zero means exactly a totally null vector line. -/
theorem carrier_zero_iff [FiniteDimensional K V] {Y : Submodule K V} :
    Carrier B 0 Y ↔ finrank K Y = 1 ∧ TotallyNull B Y := by
  constructor
  · rintro (⟨hnull, hr⟩ | ⟨⟨g⟩, hr⟩)
    · exact ⟨hr, hnull⟩
    · have hdim := three_le_finrank_of_good g
      omega
  · rintro ⟨hr, hnull⟩
    exact Or.inl ⟨hnull, hr⟩

/-- A canonical point not in the kernel maps to a canonical point; this direction
does not require surjectivity of the ambient map. -/
theorem carrier_map_zero [FiniteDimensional K V] (π : V →ₗ[K] W)
    (hB : ∀ x y, B x y = B' (π x) (π y)) {Y : Submodule K V}
    (hY : Carrier B 0 Y) (hker : ¬ Y ≤ π.ker) : Carrier B' 0 (Y.map π) := by
  obtain ⟨hr, hnull⟩ := carrier_zero_iff.mp hY
  have hle := (Submodule.finrank_map_le π Y).trans hr.le
  have hge : 1 ≤ finrank K (Y.map π) :=
    Submodule.one_le_finrank_iff.mpr (fun hbot => hker (LinearMap.le_ker_iff_map.mpr hbot))
  refine Or.inl ⟨?_, le_antisymm hle hge⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hB x y).symm.trans (hnull x hx y hy)

/-- The blue-side carrier geometry of any surjective pullback, uniformly in all subspaces. -/
theorem pullback_carriers [FiniteDimensional K V] (π : V →ₗ[K] W) (hπ : Function.Surjective π)
    (hB : ∀ x y, B x y = B' (π x) (π y)) :
    (∀ (ord : ℕ) (U : Submodule K W), Carrier B' ord U →
      Carrier B (ord + finrank K π.ker) (U.comap π)) ∧
    (0 < finrank K π.ker → Carrier B (finrank K π.ker - 1) π.ker) ∧
    (∀ Y : Submodule K V, Carrier B 0 Y → ¬ Y ≤ π.ker → Carrier B' 0 (Y.map π)) :=
  ⟨fun _ _ => carrier_comap_of_surjective π hπ hB, carrier_ker_of_pos π hB,
    fun _ => carrier_map_zero π hB⟩

end Erdos1083.RadicalCarrier22
