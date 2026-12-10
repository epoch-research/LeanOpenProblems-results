import Submission.Proof.Work.QuadCorePackages21

/-! .                                                                                
                                                               -/
namespace Erdos1083.QuadCore21Client
open Module MvPolynomial QuadCorePackages21
open scoped Classical

variable {E σ : Type*} [Fintype σ] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- .                                                                               
                                                                                   
                                                                                    -/
theorem split_selected (P : LinearMap.BilinForm ℝ E) (hs : P.IsSymm) (hn : P.Nondegenerate)
    (A : (σ → ℝ) →ₗ[ℝ] E) (ha : Function.Injective A) (S : Set (MvPolynomial σ ℝ))
    {d e f m D F : ℕ} (deg : ∀ p ∈ S, p.totalDegree ≤ D)
    (cert : TopQuad17.ProjectionCertificate (m+1) F {z | ∀ p ∈ S, eval z p = 0})
    (hd : finrank ℝ E = 2*d+2) (hm : d+1 ≤ m-2+e) (hmp : 2 < m)
    (hH : finrank ℝ (σ → ℝ) = m+1+f) (codim : finrank ℝ (σ → ℝ) + e = finrank ℝ E)
    (XX YY : Finset (Submodule ℝ E)) (hu : ∀ U ∈ YY, finrank ℝ U = f+1)
    (reg : ∀ U ∈ YY, ∀ V ∈ YY, RegularPair P A e U V)
    (test : ∀ U ∈ YY, RankSigns (sectionForm P A) m 3 (cut P A U))
    (full : ∀ U ∈ YY, Full (sectionForm P A) S (cut P A U))
    (edges : Finset (Submodule ℝ E × Submodule ℝ E))
    (trueFlag : ∀ z ∈ edges, z.2 ≤ P.orthogonal z.1) (x : XX → σ → ℝ)
    (hx : ∀ i, A (x i) ∈ i.val) (hq : ∀ i, sectionForm P A (x i) (x i) = 0)
    (ht : ∀ i, finrank ℝ (FlatDivisor.tangent S (x i)) ≤ m) :
    ∃ Ks : Finset (Submodule ℝ E), Ks.card ≤ TopQuad17.bound (Fintype.card σ) F ∧
      (∀ K ∈ Ks, finrank ℝ K = f ∧ ∃ U ∈ YY, K ≤ U) ∧ ∀ i : XX,
      let N := YY.filter fun U ↦ (i.val,U) ∈ edges ∧ ¬ ∃ K ∈ Ks, K ≤ U
      N.card ≤ 2*max D 1 ∨ ∃ M : Submodule ℝ E,
        finrank ℝ M = d+1 ∧ P.orthogonal M = M ∧ i.val ≤ M ∧ ∀ U ∈ N, U ≤ M := by
  classical
  have pair := pairRank_of_section_dims P hn A ha YY codim (fun U hU V hV ↦ (reg U hU V hV).1)
  obtain ⟨Ks, hnum, cores, row⟩ := split_core_packages P hs hn A ha S deg cert hd hm hmp hH YY
    hu pair test full (fun U hU V hV _ ↦ reg U hU V hV)
  refine ⟨Ks, hnum, cores, ?_⟩
  intro i
  let T := YY.filter fun U ↦ (i.val,U) ∈ edges
  have eqN : residual P i.val T Ks = YY.filter (fun U ↦ (i.val,U) ∈ edges ∧ ¬ ∃ K ∈ Ks, K ≤ U) := by
    ext U
    simp only [QuadCorePackages21.mem_residual, T, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hU, hz⟩, -, hK⟩; exact ⟨hU,hz,hK⟩
    · rintro ⟨hU, hz, hK⟩
      refine ⟨⟨hU, hz⟩, ?_, hK⟩
      intro a ha u hu
      exact (hs.eq u a).trans (trueFlag _ hz hu a ha)
  exact eqN ▸ row i.val (x i) T (Finset.filter_subset ..) (hq i) (ht i) (hit_of_mem (hx i) T)

/-- .                                                                               
                                                                                       -/
theorem rank_five_selected (P : LinearMap.BilinForm ℝ E) (hs : P.IsSymm) (hn : P.Nondegenerate)
    (A : (σ → ℝ) ≃ₗ[ℝ] E) (S : Set (MvPolynomial σ ℝ)) {e m D F : ℕ}
    (deg : ∀ p ∈ S, p.totalDegree ≤ D)
    (cert : TopQuad17.ProjectionCertificate (m+1) F {z | ∀ p ∈ S, eval z p = 0})
    (hm : 2 ≤ m) (hH : finrank ℝ (σ → ℝ) = m+1+(e+1)) (red blue : Finset (Submodule ℝ E))
    (dim : ∀ U ∈ red, finrank ℝ U = e+2) (nf : ∀ U ∈ red, 3 ≤ finrank ℝ (P.restrict U).range)
    (test : ∀ U ∈ red, RankSigns (sectionForm P A.toLinearMap) m 5 (cut P A.toLinearMap U))
    (full : ∀ U ∈ red, Full (sectionForm P A.toLinearMap) S (cut P A.toLinearMap U))
    (T : blue → Finset (Submodule ℝ E)) (sel : ∀ b, T b ⊆ red) (x : blue → σ → ℝ)
    (hx : ∀ b, A (x b) ∈ b.val) (hq : ∀ b, sectionForm P A.toLinearMap (x b) (x b) = 0)
    (ht : ∀ b, finrank ℝ (FlatDivisor.tangent S (x b)) ≤ m) :
    ∃ Ks : Finset (Submodule ℝ E), Ks.card ≤ TopQuad17.bound (Fintype.card σ) F ∧
      (∀ K ∈ Ks, finrank ℝ K = e+1 ∧ (∃ U ∈ red, K ≤ U) ∧ ∃ z ∈ K, P z z ≠ 0) ∧
      ∀ b : blue, (residual P b.val (T b) Ks).card ≤ max D 1 := by
  obtain ⟨Ks,hnum,cores,row⟩ := rank_five_core_packages P hs A.toLinearMap S deg cert hm hH red
    dim nf (pairRank_of_equiv P hn A red) test full
  exact ⟨Ks,hnum,cores,fun b ↦ row _ _ _ (sel b) (hq b) (ht b) (hit_of_mem (hx b) _)⟩

end Erdos1083.QuadCore21Client
