import Submission.Proof.BlockJet17
import Submission.Proof.Work.JetScene31

/-! # Rank-five scenes from high traces on a single regular patch -/

namespace Erdos1083.RankFivePatch1
open Module Strat ConeDep17 ConedPatch17 QuadCorePackages21

/-- Construct one rank-five scene on the original red and blue lists. The patch and
all the high tests use the same affine set `s`. The cut dimension and rank refer
to the actual pullbacks by `A`; neither signs, full divisors, nor tangent or
projection certificates are inputs. Nondegeneracy belongs to the original
ambient geometry (and is used by the downstream rank-five price). -/
theorem scene {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n e m D : ℕ} {K : Type*} [CommRing K]
    (P : LinearMap.BilinForm ℝ V) (symm : P.IsSymm) (_hn : P.Nondegenerate)
    (A : (Option (Fin n) → ℝ) ≃ₗ[ℝ] V) (red blue : Finset (Submodule ℝ V))
    (dim : ∀ U ∈ red, finrank ℝ U = e+2)
    (nf : ∀ U ∈ red, 3 ≤ finrank ℝ (P.restrict U).range)
    (hm : 2 ≤ m) (hH : finrank ℝ (Option (Fin n) → ℝ) = m+1+(e+1))
    (dimCut : ∀ U ∈ red, finrank ℝ (cut P A.toLinearMap U) = m)
    (rankCut : ∀ U ∈ red,
      5 ≤ finrank ℝ ((sectionForm P A.toLinearMap).restrict (cut P A.toLinearMap U)).range)
    (s : Set (Fin n → ℝ)) (b : Block (Fin n) K) (ν : K →+* ℝ)
    (hb : b.guardedComplexity ≤ D) (hs : s ⊆ (b.mapCoeff ν).regLocus) (hh : n-b.k ≤ m-1)
    (high : ∀ U ∈ red, Block.ProjGE
      (nullTrace s (cut P A.toLinearMap U) (sectionForm P A.toLinearMap)) (m-2))
    (x : blue → Fin n → ℝ) (point : ∀ c, x c ∈ s)
    (hx : ∀ c, A (gradeOne (x c)) ∈ c.val)
    (hq : ∀ c, sectionForm P A.toLinearMap (gradeOne (x c)) (gradeOne (x c)) = 0) :
    Nonempty (Jet31.FiveScene P (Option (Fin n)) e
      (blockJetDegree n (m-1) D) (blockProjDegree n (m-1) D) red blue) := by
  obtain ⟨H⟩ := of_regular b ν hb hs hh
  let B := sectionForm P A.toLinearMap
  have hB : B.IsSymm := ⟨fun u v ↦ symm.eq (A u) (A v)⟩
  have tests (U : Submodule ℝ V) (hU : U ∈ red) :
      RankSigns B m 5 (cut P A.toLinearMap U) ∧ Full B H.eqs (cut P A.toLinearMap U) := by
    obtain ⟨signs, full⟩ := H.full_quad B hB _ (dimCut U hU)
      ((by decide : 3 ≤ 5).trans (rankCut U hU)) (high U hU)
    exact ⟨⟨dimCut U hU, rankCut U hU, signs⟩, full⟩
  have ht : m-1+1 = m := by omega
  have hp : m-1+2 = m+1 := by omega
  exact ⟨{ A := A
           S := H.eqs
           m := m
           degree := H.degree
           cert := by
             change ConeDep17.ProjectionCertificate (m+1) _ (zeroSet H.eqs)
             simpa only [hp] using H.projection
           rank_ge := hm
           ambientRank := hH
           testDim := dim
           nonflat := nf
           signs := fun U hU ↦ (tests U hU).1
           full := fun U hU ↦ (tests U hU).2
           x := fun c ↦ gradeOne (x c)
           marker := hx
           null := hq
           tangent := fun c ↦ (H.tangent_rank (x c) (point c)).trans ht.le }⟩

end Erdos1083.RankFivePatch1
