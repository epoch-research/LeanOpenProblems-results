import Submission.Proof.HighTrace17
import Submission.Proof.Work.JetSigns9

/-! .                                                

                                                                     
-/

namespace Erdos1083.HighNull9
open Module MvPolynomial

/-- .                                                                                 
                                                                                     
                                                                             -/
theorem real_submodule_full {σ : Type*} [Finite σ] {m d : ℕ}
    (B : LinearMap.BilinForm ℝ (σ → ℝ)) (hs : B.IsSymm)
    (L : Submodule ℝ (σ → ℝ)) (hm : finrank ℝ L = m) (hr : 3 ≤ finrank ℝ (B.restrict L).range)
    (grade : Dual ℝ (σ → ℝ)) (π : (σ → ℝ) →ₗ[ℝ] (Fin (m - 2) → ℝ))
    (Z : Set (σ → ℝ)) (hL : Z ⊆ L) (hg : ∀ x ∈ Z, grade x = 1) (hq : ∀ x ∈ Z, B x x = 0)
    (ho : (interior (π '' Z)).Nonempty) (f : MvPolynomial σ ℝ) (hh : f.IsHomogeneous d)
    (hf : ∀ x ∈ Z, eval x f = 0) : ∀ x ∈ L, B x x = 0 → eval x f = 0 := by
  obtain ⟨⟨p, hp⟩, ⟨n, hn⟩⟩ := JetSigns9.signs_of_high hs L hm hr π Z hL hq ho
  exact HighTrace17.real_submodule_full B hs L hm hr ⟨p.val, p.property, hp⟩ ⟨n.val, n.property, hn⟩
    grade π Z hL hg hq ho f hh hf

end Erdos1083.HighNull9
