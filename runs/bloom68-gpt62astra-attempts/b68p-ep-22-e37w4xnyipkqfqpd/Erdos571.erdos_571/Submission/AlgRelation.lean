import Submission.AlgIncidence
import Submission.AlgPetals

/-! The uniform relation for `s = br+1` ordered petals. All designated
scalar positions are allowed, including different choices on different petals. -/
namespace E571.Alg
open Function SimpleGraph MvPolynomial
noncomputable section

/-- On every copy with `s` petals, the coefficients together with `s` chosen
vertex coordinates satisfy a field-independent, nonzero polynomial. -/
theorem petal_relation (P : Rooted) (hab : P.a < P.b) :
    ∃ p : MvPolynomial (Fin (s P) ⊕ I P) (ZMod 2), p ≠ 0 ∧
    ∀ (K : Type*) [Field K] [Algebra (ZMod 2) K] (θ : I P → K)
      (f : Copy (P.power (s P)).graph (graph P θ)) (w : Fin (s P) → P.PV (s P) × W P),
      aeval (Sum.elim (fun i => coord P (f (w i).1) (w i).2) θ) p = 0 := by
  classical
  let A := P.power (s P)
  have he : Fintype.card A.E = s P * P.b := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (Fin (s P) × P.E) = _
    rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card]; rfl
  have hv : Fintype.card A.V = Nat.card P.R + s P * P.a := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (P.R ⊕ Fin (s P) × P.U) = _
    rw [Nat.card_sum, Nat.card_prod, Nat.card_fin]; rfl
  have hw : Fintype.card (W P) = P.b := by
    simp only [W, Head, Tail, Fintype.card_sum, Fintype.card_fin]; omega
  have hdim : Fintype.card (A.V × W P) < Fintype.card (Head P) * Fintype.card A.E +
      Fintype.card (Fin (s P)) := by
    rw [Fintype.card_prod, hv, hw, he, Fintype.card_fin, Fintype.card_fin]
    have hh : Nat.card P.R * P.b < s P := by simp [s,Nat.mul_comm]
    nlinarith only [hh]
  have hd : Fintype.card A.E < D P := by rw [he,D]; omega
  obtain ⟨p,hn,hp⟩ := incidence_relation (Z := Z P) (ZMod 2) hd hdim
  refine ⟨p,hn,?_⟩
  intro K _ _ θ f w
  obtain ⟨q,y,hi,he⟩ := copy_queries P A θ f
  exact hp K (fun c => coord P (f c.1) c.2) θ q y w hi he

end
end E571.Alg
