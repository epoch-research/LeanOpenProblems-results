import Submission.Proof.Work.AffineClean6

/-! # Format and projection dimension of real affine readouts





-/

namespace Erdos1083.AffineImage28

open RQE RealRank

variable {ι τ : Type*} [Fintype ι] [Fintype τ] {Y : Set (ι → ℝ)}



theorem uniform_image_format (ι τ : Type*) [Fintype ι] [Fintype τ] (fmt : ℕ) :
    ∃ B : ℕ, ∀ Y : Set (ι → ℝ), HasFormat (RingHom.id ℝ) Y fmt →
      ∀ (L : (ι → ℝ) →ₗ[ℝ] (τ → ℝ)) (b : τ → ℝ),
        HasFormat (RingHom.id ℝ) ((fun y ↦ b + L y) '' Y) B := by
  obtain ⟨B, H⟩ := AffineClean6.uniform_image ι τ fmt
  exact ⟨B, fun Y hY L b ↦ H Y hY b L⟩














theorem dim_image_eq (hY : Semialgebraic (RingHom.id ℝ) Y)
    (L : (ι → ℝ) →ₗ[ℝ] (τ → ℝ)) (b : τ → ℝ) (hL : Function.Injective L) :
    dim ((fun y ↦ b + L y) '' Y) = dim Y :=
  AffineClean6.dim_image hY b L hL

omit [Fintype ι] [Fintype τ] in
private theorem readout_eq (a : (ι → ℝ) →ᵃ[ℝ] (τ → ℝ)) :
    ⇑a = fun y ↦ a 0 + a.linear y :=
  a.decomp.trans (funext fun y ↦ add_comm (a.linear y) (a 0))


theorem uniform_affineMap_format (ι τ : Type*) [Fintype ι] [Fintype τ] (fmt : ℕ) :
    ∃ B : ℕ, ∀ Y : Set (ι → ℝ), HasFormat (RingHom.id ℝ) Y fmt →
      ∀ a : (ι → ℝ) →ᵃ[ℝ] (τ → ℝ), HasFormat (RingHom.id ℝ) (a '' Y) B := by
  obtain ⟨B, H⟩ := uniform_image_format ι τ fmt
  exact ⟨B, fun Y hY a ↦ (readout_eq a) ▸ H Y hY a.linear (a 0)⟩








theorem dim_affineMap_image_eq (hY : Semialgebraic (RingHom.id ℝ) Y)
    (a : (ι → ℝ) →ᵃ[ℝ] (τ → ℝ)) (ha : Function.Injective a) : dim (a '' Y) = dim Y := by
  rw [readout_eq a]
  exact dim_image_eq hY a.linear (a 0) (a.linear_injective_iff.mpr ha)






theorem semialgebraic_affine_slice (hY : Semialgebraic (RingHom.id ℝ) Y)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Submodule ℝ V) [FiniteDimensional ℝ (V ⧸ T)]
    (A : (ι → ℝ) →ₗ[ℝ] V) (b : V) :
    Semialgebraic (RingHom.id ℝ) (Y ∩ (fun y ↦ b + A y) ⁻¹' (T : Set V) : Set _) := by
  apply hY.and
  let e := (Module.finBasis ℝ (V ⧸ T)).equivFun
  let Q := e.toLinearMap.comp T.mkQ
  apply (Semialgebraic.finite_all _ (fun i ↦ (AffineClean6.aff_semi (Q b) (Q.comp A) i).eq _
    (Semiscalar.zero _))).congr _
  intro y
  change (∀ i, (Q b + Q (A y)) i = 0) ↔ b + A y ∈ T
  rw [← map_add]
  exact (funext_iff (f := Q (b + A y)) (g := 0)).symm.trans
    (e.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero T))

end Erdos1083.AffineImage28
