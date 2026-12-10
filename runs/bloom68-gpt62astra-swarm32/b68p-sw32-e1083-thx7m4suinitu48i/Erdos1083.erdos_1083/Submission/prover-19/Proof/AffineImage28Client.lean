import Submission.Proof.Work.AffineImage28
import Submission.Proof.Work.NativeShore28

/-! # Applications to the native chart and to the full polar incidence test -/

noncomputable section
namespace AffineImage28Client
open Erdos1083 AffineImage28 NativeTransport28 NativeShore28 SplitShore32 SplitEndpoint32 PolarClaims5
open RQE RealRank Module Set MvPolynomial
universe u








theorem native_format_dim (m n fmt : ℕ) : ∃ D : ℕ,
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (L : E ≃ₗ[ℝ] (Fin n → ℝ))
      {grade : E →ₗ[ℝ] ℝ} {G : Submodule ℝ E} (c : RootSlice.Chart grade G m)
      (Y : Set (Fin m → ℝ)), HasFormat (RingHom.id ℝ) Y fmt →
        HasFormat (RingHom.id ℝ) (nativeImage L c Y) D ∧ dim (nativeImage L c Y) = dim Y := by
  obtain ⟨D, H⟩ := uniform_affineMap_format (Fin m) (Fin n) fmt
  refine ⟨D, ?_⟩
  intro E _ _ L grade G c Y hY
  exact ⟨H Y hY (affF L c),
    dim_affineMap_image_eq hY.choose_spec.semialgebraic (affF L c) (affF_injective L c)⟩



theorem native_cut_dim {E : Type*} [AddCommGroup E] [Module ℝ E] {m n : ℕ}
    (L : E ≃ₗ[ℝ] (Fin n → ℝ)) (B : LinearMap.BilinForm ℝ E)
    {grade : E →ₗ[ℝ] ℝ} {G : Submodule ℝ E} (c : RootSlice.Chart grade G m)
    {Y : Set (Fin m → ℝ)} (hY : Semialgebraic (RingHom.id ℝ) Y) (U : Submodule ℝ E) :
    dim (nativeImage L c Y ∩ ((pushB L B).orthogonal (pushSpace L U) : Set _)) =
      dim (Y ∩ c.F ⁻¹' (B.orthogonal U : Set E)) := by
  let := L.symm.finiteDimensional
  rw [← image_cut L B c U Y]
  exact dim_affineMap_image_eq (semialgebraic_affine_slice hY (B.orthogonal U) c.A c.x0)
    (affF L c) (affF_injective L c)



















end AffineImage28Client
