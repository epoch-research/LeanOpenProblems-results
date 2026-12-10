import Submission.Proof.JetPackages17
import Submission.Proof.ProjCore17

/-! .                                                                            

                                                                            
                                                                            
                                                                      -/
noncomputable section
namespace Erdos1083.QuadJet17
open Module Submodule LinearMap MvPolynomial FlatDivisor QuadSec17 TopQuad17
open scoped Classical

variable {K V H ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup H] [Module K H] [FiniteDimensional K H]

omit [FiniteDimensional K V] [FiniteDimensional K H] in
/-- .                                                                                -/
theorem cutPolar_eq (P : LinearMap.BilinForm K V) (A : H →ₗ[K] V) (U : Submodule K V) :
    (P.orthogonal U).comap A = (U.map (A.dualMap.comp P)).dualCoannihilator := by
  ext x; rw [mem_dualCoannihilator]
  constructor
  · rintro hx φ ⟨u,hu,rfl⟩; exact hx u hu
  · intro hx u hu; exact hx _ (mem_map_of_mem (f := A.dualMap.comp P) hu)

/-- .                                                                      
                                                                               
                                                               -/
theorem package_core [Nonempty ι] (P : LinearMap.BilinForm K V) (A : H →ₗ[K] V)
    (U : ι → Submodule K V) (W : Submodule K H) {f m : ℕ} (hm : 2 ≤ m)
    (hH : finrank K H = m+1+f) (hW : finrank K W = m+1) (hu : ∀ i, finrank K (U i) = f+1)
    (hle : ∀ i, (P.orthogonal (U i)).comap A ≤ W)
    (pair_rank : ∀ i j, finrank K ((U i ⊔ U j).map (A.dualMap.comp P)) =
      min (finrank K ↥(U i ⊔ U j)) (finrank K H)) :
    ∃ C : Submodule K V, finrank K C = f ∧ (∀ i, C ≤ U i) ∧
      C.map (A.dualMap.comp P) = W.dualAnnihilator := by
  apply ProjCore.exists_common_lift_of_pairwise_minrank _ U W.dualAnnihilator (m := finrank K H)
    (by omega) hu _ _ pair_rank
  · have := Subspace.finrank_add_finrank_dualAnnihilator_eq W; omega
  · intro i
    have hh := Submodule.dualAnnihilator_anti (hle i)
    rwa [cutPolar_eq, Subspace.dualCoannihilator_dualAnnihilator_eq] at hh

omit [FiniteDimensional K H] in
/-- .                                                                                  
                                                          -/
theorem cross_at_section [CharZero K] (P : LinearMap.BilinForm K V) (hs : P.IsSymm)
    (hn : P.Nondegenerate) (A : H →ₗ[K] V) (ha : Function.Injective A)
    {d e m : ℕ} (hN : finrank K V = 2*d+2) (hm : d+1 ≤ m-2+e) (hmpos : 2 < m)
    (U₁ U₂ : Submodule K V)
    (hcut : let P' := P.orthogonal (U₁ ⊔ U₂)
     
      finrank K (A.range ⊓ P' : Submodule K V) = finrank K P' - e ∧
      finrank K (P.restrict (A.range ⊓ P')).range =
        min (finrank K (P.restrict P').range) (finrank K (A.range ⊓ P' : Submodule K V)))
    (hbig : m-2 ≤ finrank K ((P.orthogonal U₁).comap A ⊓ (P.orthogonal U₂).comap A : Submodule K H))
    (hz : ∀ v ∈ (P.orthogonal U₁).comap A ⊓ (P.orthogonal U₂).comap A, P (A v) (A v) = 0) :
    finrank K (U₁ ⊔ U₂ : Submodule K V) = d+1 ∧ P.orthogonal (U₁ ⊔ U₂) = U₁ ⊔ U₂ := by
  obtain ⟨h₁,h₂⟩  := hcut
  refine lift_cross P hs hn hN hm hmpos _ _ h₁ h₂ ?_ ?_
  have he : ((P.orthogonal U₁).comap A ⊓ (P.orthogonal U₂).comap A).map A =
      A.range ⊓ P.orthogonal (U₁⊔U₂) := by rw [← Submodule.comap_inf, ← polar_sup_eq, map_comap_eq]
  · exact hbig.trans_eq ((Submodule.equivMapOfInjective A ha _).finrank_eq.trans (congrArg (fun T : Submodule K V ↦ finrank K T) he))
  · intro v hv
    obtain ⟨z,hz',rfl⟩ := (Submodule.map_comap_eq A (P.orthogonal (U₁ ⊔ U₂))).symm ▸ hv
    rw [polar_sup_eq, comap_inf] at hz'
    exact hz z hz'

section Real
variable {σ : Type*} [Fintype σ] {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- .                                                                                    
                                                                                          
                                                                                    
                                                             -/
theorem split_packages (P : LinearMap.BilinForm ℝ E) (hs : P.IsSymm) (hn : P.Nondegenerate)
    (A : (σ → ℝ) →ₗ[ℝ] E) (ha : Function.Injective A) (S : Set (MvPolynomial σ ℝ))
    {D F m d e : ℕ} (deg : ∀ p ∈ S, p.totalDegree ≤ D)
    (cert : ProjectionCertificate (m+1) F {z | ∀ p ∈ S, eval z p = 0})
    (hN : finrank ℝ E = 2*d+2) (hm : d+1 ≤ m-2+e) (hmpos : 2 < m) :
    let B : LinearMap.BilinForm ℝ (σ → ℝ) := P.compl₁₂ A A
    let L := fun (U : Submodule ℝ E) ↦ (P.orthogonal U).comap A
    ∃ Z : Finset (Submodule ℝ (σ → ℝ)), Z.card ≤ bound (Fintype.card σ) F ∧
      (∀ W ∈ Z, finrank ℝ W = m+1 ∧ ∀ z ∈ W, B z z = 0 → ∀ p ∈ S, eval z p = 0) ∧
      ∀ (x : σ → ℝ) (X : Submodule ℝ E) (Y : Finset (Submodule ℝ E)),
        Set.InjOn L Y → B x x = 0 → finrank ℝ (tangent S x) ≤ m →
        (∀ U ∈ Y, X ≤ P.orthogonal U ∧ x ∈ L U) →
        (∀ U ∈ Y, finrank ℝ (L U) = m ∧ 3 ≤ finrank ℝ (B.restrict (L U)).range ∧
         (∃ z ∈ L U, 0 < B z z) ∧ (∃ z ∈ L U, B z z < 0)) →
        (∀ U ∈ Y, ∀ y ∈ L U, B y y = 0 → ∀ p ∈ S, eval y p = 0) →
        (∀ U ∈ Y, ∀ W ∈ Z, ¬L U ≤ W) →
        (∀ U ∈ Y, ∀ V ∈ Y, U ≠ V →
         let P' := P.orthogonal (U ⊔ V)
         
         finrank ℝ (A.range ⊓ P' : Submodule ℝ E) = finrank ℝ P'-e ∧
         finrank ℝ (P.restrict (A.range ⊓ P')).range =
           min (finrank ℝ (P.restrict P').range) (finrank ℝ (A.range ⊓ P' : Submodule ℝ E))) →
        Y.card ≤ 2*max D 1 ∨ ∃ M : Submodule ℝ E,
          finrank ℝ M = d+1 ∧ P.orthogonal M = M ∧ X ≤ M ∧ ∀ U ∈ Y, U ≤ M := by
  dsimp only
  let B : LinearMap.BilinForm ℝ (σ → ℝ) := P.compl₁₂ A A
  let L (U : Submodule ℝ E) := (P.orthogonal U).comap A
  obtain ⟨Z,hZ,hinfo,hcls⟩ := residual_classes m D F S deg B ⟨fun x y ↦ hs.eq (A x) (A y)⟩ cert
  refine ⟨Z,hZ,hinfo,?_⟩
  intro x X Y hi hxx ht hx hgood hvan hres hpair
  obtain ⟨c,hcap,hcross⟩ := hcls Y x (fun i : Y ↦ L i.val)
    (fun i j he ↦ Subtype.ext (hi i.property j.property he)) (fun i ↦ (hx i.val i.property).2) hxx ht
    (fun i ↦ (hgood i.val i.property).1) (fun i ↦ (hgood i.val i.property).2.1)
    (fun i ↦ (hgood i.val i.property).2.2.1) (fun i ↦ (hgood i.val i.property).2.2.2)
    (fun i ↦ hvan i.val i.property) (fun i ↦ hres i.val i.property)
  by_cases small : Y.card ≤ 2 * max D 1
  · exact Or.inl small
  right
  have bill (i j : Y) (hnj : c i ≠ c j) := cross_at_section P hs hn A ha hN hm hmpos i.val j.val
    (hpair i.val i.property j.val j.property (fun h ↦ hnj (congrArg c (Subtype.ext h))))
    (hcross i j hnj).1 (hcross i j hnj).2
  obtain ⟨i,j,k,hij,hik,hjk⟩ := three_classes c hcap (by simpa using lt_of_not_ge small)
  obtain ⟨hM,hX,hY⟩ := row_clique P (Subtype.val : Y → _) c (fun a b hab ↦ (bill a b hab).2)
    (fun i ↦ (hx _ i.property).1) i j k hij hik hjk
  exact ⟨i.val ⊔ j.val,(bill i j hij).1,hM,hX,fun U hU ↦ hY ⟨U,hU⟩⟩

end Real
end Erdos1083.QuadJet17
