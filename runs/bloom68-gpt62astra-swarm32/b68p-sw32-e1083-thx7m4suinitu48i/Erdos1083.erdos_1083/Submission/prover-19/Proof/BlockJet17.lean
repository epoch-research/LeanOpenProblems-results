import Submission.Proof.TopQuad17
import Submission.Proof.AffineTrace17
import Submission.Proof.RegularPatch17

/-! .                                                                            

                                                                               
                                                                               
                                                                         
-/
namespace Erdos1083.ConedPatch17
noncomputable section
open Module MvPolynomial ConeDep17 Strat FlatDivisor RegularPatch17
variable {n h D m : ℕ} {K : Type*} [CommRing K] {s : Set (Fin n → ℝ)}

/-- .                                                                       -/
def blockProjDegree (n h D : ℕ) := projDegree h (realProbeBound n (h+1) (max 1 D))
def blockJetDegree (n h D : ℕ) := jetDegree h D (realProbeBound n (h+1) (max 1 D))

/-- .                                                                                
                                                          -/
theorem of_regular (b : Block (Fin n) K) (ν : K →+* ℝ) (hb : b.guardedComplexity ≤ D)
    (hs : s ⊆ (b.mapCoeff ν).regLocus) (hh : n-b.k ≤ h) :
    Nonempty (Data s h (blockJetDegree n h D) (blockProjDegree n h D)) := by
  have c := regular_support b ν hb hs
  exact exists_data s (equations b ν) c.degree c.vanishes (fun x hx ↦ (c.tangent_eq x hx).le.trans hh)
    (regular_projection b ν (fun i ↦ (b.eqnDegree_le_guard i).trans hb) hs hh)

/-- .                                                                             
                                                                                    
                                                                                   
                                                                                  
                                                                                     -/
theorem regular_inputs (b : Block (Fin n) K) (ν : K →+* ℝ) (hb : b.guardedComplexity ≤ D)
    (hs : s ⊆ (b.mapCoeff ν).regLocus) (hh : n-b.k ≤ h) :
    ∃ E : Set (MvPolynomial (Option (Fin n)) ℝ),
      (∀ q ∈ E, q.totalDegree ≤ blockJetDegree n h D) ∧
      TopQuad17.ProjectionCertificate (h+2) (blockProjDegree n h D) {z | ∀ q ∈ E, eval z q = 0} ∧
      (∀ x ∈ s, finrank ℝ (tangent E (gradeOne x)) ≤ h+1) ∧
      (∀ (m : ℕ) (L : Submodule ℝ (Option (Fin n) → ℝ)), finrank ℝ L = m+1 →
        Block.ProjGE (flatTrace s L) m → ∀ v ∈ L, ∀ q ∈ E, eval v q = 0) ∧
      ∀ (B : LinearMap.BilinForm ℝ (Option (Fin n) → ℝ)), B.IsSymm →
        ∀ (m : ℕ) (L : Submodule ℝ (Option (Fin n) → ℝ)), finrank ℝ L = m →
          3 ≤ finrank ℝ (B.restrict L).range → Block.ProjGE (nullTrace s L B) (m-2) →
          ((∃ v ∈ L, 0 < B v v) ∧ ∃ v ∈ L, B v v < 0) ∧
          ∀ v ∈ L, B v v = 0 → ∀ q ∈ E, eval v q = 0 := by
  obtain ⟨H⟩ := of_regular b ν hb hs hh
  exact ⟨H.eqs,H.degree,H.projection,H.tangent_rank,fun _ L hm ↦ H.full_flat L hm,
    fun B hB _ L hm hr ↦ H.full_quad B hB L hm hr⟩

end
end Erdos1083.ConedPatch17
