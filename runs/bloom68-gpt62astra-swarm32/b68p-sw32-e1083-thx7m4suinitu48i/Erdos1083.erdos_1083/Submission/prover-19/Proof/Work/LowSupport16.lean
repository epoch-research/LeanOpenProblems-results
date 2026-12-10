import Submission.Proof.Work.NormalizedSpan16
import Submission.Proof.ExceptionalJoint16

/-! .                                                                       

                                                                                    
                                                                                   
                                                                                       
-/

noncomputable section
namespace Erdos1083.LowSupport16
open Module (finrank)
open Submodule QuadraticMap PolarClaims5 PolarForest32 PolarJoint19

abbrev blueSpan {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (o : V) (A : U →ₗ[ℝ] V) (S : Set U) := Submodule.span ℝ ((fun x => o+A x) '' S)

abbrev core {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (o : V) (A : U →ₗ[ℝ] V) (S : Set U) :=
  LinearMap.BilinForm.orthogonal (associated Q) (blueSpan o A S)

/-- .                                                                                   
                                                                                     
                                                  -/
theorem selected {d e L : ℕ} {ε : ℝ} (he : 0 < e) (ht : e+1 < d) (hL : 2 ≤ L)
    (hε : 0 < ε) (calls : SplitGate d e 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : SplitInput RealCanon d e 0 L) (U : Type) [AddCommGroup U] [Module ℝ U],
      ∀ (S : Set U) (o : i.A.V) (A : U →ₗ[ℝ] i.A.V), Function.Injective A →
      ∀ (g : Module.Dual ℝ i.A.V), (∀ x ∈ S, g (o+A x) = 1) → (∀ x ∈ S, i.A.Q (o+A x) = 0) →
      ∀ π : U →ₗ[ℝ] (Fin (2*d-e-1) → ℝ), (interior (π '' S)).Nonempty →
      ∀ E ⊆ (splitFamily RealCanon d e 0 L).flags i,
        (∀ z ∈ E, Perp (associated i.A.Q) z.1 z.1 ∧ finrank ℝ z.1 = e+1 ∧
          finrank ℝ (z.1.map (core i.A.Q o A S).mkQ) ≤ 1 ∧ ∃ x ∈ S, z.2 ≤ ℝ ∙ (o+A x)) →
        (E.card : ℝ) ≤ C * price (d-e) d i.R ε := by
  classical
  obtain ⟨C,hC,pay⟩ := ExceptionalJoint16.low_rank_selected he ht hL hε calls
  refine ⟨C,hC,?_⟩
  intro i U _ _ S o A hA g hg hz π ho E hE hrow
  let K := core i.A.Q o A S
  let B : LinearMap.BilinForm ℝ i.A.V := associated i.A.Q
  let Z := E.image Prod.fst
  have hB : B.IsSymm := ⟨QuadraticMap.associated_isSymm ℝ _⟩
  have hK : finrank ℝ K ≤ e+1 := NormalizedSpan16.polar_span_affine ht i.A.Q i.hdim i.hpos i.hneg S o A hA g hg hz π ho
  have hZ : Z ⊆ i.X := by
    intro U h
    obtain ⟨z,hm,rfl⟩ := Finset.mem_image.mp h
    exact (mem_flags.mp (hE hm)).1
  refine pay i.A.V i.A.Q i.hdim i.hpos i.hneg K hK i.R i.R_one i.X i.Y Z i.hX i.hY hZ ?_ ?_ E hE ?_
  · intro U h
    obtain ⟨z,hm,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(hrow _ hm).1,(hrow _ hm).2.1⟩
  · intro U h
    obtain ⟨z,hm,rfl⟩ := Finset.mem_image.mp h
    exact (hrow _ hm).2.2.1

  · intro z h
    obtain ⟨x,hx,hxle⟩ := (hrow _ h).2.2.2
    refine ⟨Finset.mem_image_of_mem _ h,hxle.trans ?_⟩
    have hle : blueSpan o A S ≤ B.orthogonal K := LinearMap.BilinForm.le_orthogonal_orthogonal hB.isRefl
    have hxs : o+A x ∈ (fun y => o + A y) '' S := ⟨x,hx,rfl⟩
    have hv : o+A x ∈ blueSpan o A S := Submodule.subset_span hxs
    exact ((span_singleton_le_iff_mem (o+A x) (blueSpan o A S)).mpr hv).trans hle

end Erdos1083.LowSupport16
