import Submission.Proof.QuadCore21Client

/-! .                                                    

                                                                             
                                                                                 
                                                                             
-/

namespace Erdos1083.Jet31
open Module MvPolynomial QuadCorePackages21

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- .                                                                            
                                                                       -/
structure SplitScene (P : LinearMap.BilinForm ℝ V) (σ : Type) [Fintype σ] (d e f D F : ℕ)
    (marked tested : Finset (Submodule ℝ V)) where
  A : (σ → ℝ) →ₗ[ℝ] V
  injective : Function.Injective A
  S : Set (MvPolynomial σ ℝ)
  m : ℕ
  degree : ∀ p ∈ S, p.totalDegree ≤ D
  cert : TopQuad17.ProjectionCertificate (m+1) F {z | ∀ p ∈ S, eval z p = 0}
  polarDim : d+1 ≤ m-2+e
  rank_gt : 2 < m
  ambientRank : finrank ℝ (σ → ℝ) = m+1+f
  codim : finrank ℝ (σ → ℝ) + e = finrank ℝ V
  testDim : ∀ U ∈ tested, finrank ℝ U = f+1
  regular : ∀ U ∈ tested, ∀ W ∈ tested, RegularPair P A e U W
  signs : ∀ U ∈ tested, RankSigns (sectionForm P A) m 3 (cut P A U)
  full : ∀ U ∈ tested, Full (sectionForm P A) S (cut P A U)
  x : marked → σ → ℝ
  marker : ∀ b, A (x b) ∈ b.val
  null : ∀ b, sectionForm P A (x b) (x b) = 0
  tangent : ∀ b, finrank ℝ (FlatDivisor.tangent S (x b)) ≤ m

/-- .                                                                            
                                                                  -/
structure FiveScene (P : LinearMap.BilinForm ℝ V) (σ : Type) [Fintype σ] (e D F : ℕ)
    (tested marked : Finset (Submodule ℝ V)) where
  A : (σ → ℝ) ≃ₗ[ℝ] V
  S : Set (MvPolynomial σ ℝ)
  m : ℕ
  degree : ∀ p ∈ S, p.totalDegree ≤ D
  cert : TopQuad17.ProjectionCertificate (m+1) F {z | ∀ p ∈ S, eval z p = 0}
  rank_ge : 2 ≤ m
  ambientRank : finrank ℝ (σ → ℝ) = m+1+(e+1)
  testDim : ∀ U ∈ tested, finrank ℝ U = e+2
  nonflat : ∀ U ∈ tested, 3 ≤ finrank ℝ (P.restrict U).range
  signs : ∀ U ∈ tested, RankSigns (sectionForm P A.toLinearMap) m 5 (cut P A.toLinearMap U)
  full : ∀ U ∈ tested, Full (sectionForm P A.toLinearMap) S (cut P A.toLinearMap U)
  x : marked → σ → ℝ
  marker : ∀ b, A (x b) ∈ b.val
  null : ∀ b, sectionForm P A.toLinearMap (x b) (x b) = 0
  tangent : ∀ b, finrank ℝ (FlatDivisor.tangent S (x b)) ≤ m

end Erdos1083.Jet31
