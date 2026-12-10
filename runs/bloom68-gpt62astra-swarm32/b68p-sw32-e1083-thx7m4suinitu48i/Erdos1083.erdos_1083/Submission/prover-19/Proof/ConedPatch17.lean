import Submission.Proof.HomogJet17

/-! .                                                                    

                                                                               
                                                                                 
                                                             -/

namespace Erdos1083.ConedPatch17
noncomputable section
open Module MvPolynomial HomogJet17 ConeDep17 FlatDivisor
variable {σ K : Type*} [Field K] [Fintype σ] [Infinite K]

/-- .                                                                      -/
def projDegree (h P : ℕ) : ℕ := bound h (max P 1)
def jetDegree (h D P : ℕ) : ℕ := max D (projDegree h P)

/-- .                                                                           
                                                                         -/
structure Data (s : Set (σ → K)) (h D P : ℕ) where
  eqs : Set (MvPolynomial (Option σ) K)
  homogeneous : ∀ f ∈ eqs, ∃ d, f.IsHomogeneous d
  degree : ∀ f ∈ eqs, f.totalDegree ≤ D
  vanish : ∀ x ∈ s, ∀ p ∈ eqs, eval (gradeOne x) p = 0
  tangent_rank : ∀ x ∈ s, finrank K (tangent eqs (gradeOne x)) ≤ h+1
  projection : ProjectionCertificate (h+2) P (zeroSet eqs)

/-- .                                                                           
                                                                                    -/
theorem exists_data {D P h : ℕ} (s : Set (σ → K)) (S : Set (MvPolynomial σ K))
    (hD : ∀ f ∈ S, f.totalDegree ≤ D) (hz : ∀ x ∈ s, ∀ f ∈ S, eval x f = 0)
    (ht : ∀ x ∈ s, finrank K (tangent S x) ≤ h) (hc : ProjectionCertificate (h+1) P s) :
    Nonempty (Data s h (jetDegree h D P) (projDegree h P)) := by
  obtain ⟨F,_,hf,hC,cert⟩ := support_equations (gradeOne_certificate hc)
  let E := homog '' S ∪ ↑F
  refine ⟨⟨E,?_,?_,?_,fun x hx ↦ (tangent_cone_le S E Set.subset_union_left x).trans (Nat.add_le_add_right (ht x hx) 1),
    cert E Set.subset_union_right⟩⟩
  · rintro f (⟨g,_,rfl⟩|hf')
    · exact ⟨_,homog_isHomogeneous g⟩
    · exact ⟨_,(hf f hf').2.1⟩
  · rintro f (⟨g,hg,rfl⟩|hf')
    · exact (homog_isHomogeneous g).totalDegree_le.trans ((hD g hg).trans (le_max_left ..))
    · exact (hf f hf').2.2.trans (le_max_right ..)
  · rintro x hx f (⟨g,hg,rfl⟩|hf')
    · rw [eval_homog_gradeOne]; exact hz x hx g hg
    · exact hC ⟨1,gradeOne x,⟨x,hx,rfl⟩,one_smul _ _⟩ f hf'

end
end Erdos1083.ConedPatch17
