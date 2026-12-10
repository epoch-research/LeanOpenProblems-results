import Submission.Proof.Work.NativeRaw11

/-! .                                                                            

                                                                                           
                                                                                         
                                                                                       
-/

namespace Erdos1083.SecondaryExit29
open PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 MvPolynomial RealRank

abbrev Clean {n : ℕ} (S : Set (Pt n)) := ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ 1 →
    (∀ x∈S, eval x p=0) ∨ (∀ J : Finset (Fin n), dim S ≤ J.card → ¬ OpenProjection {x | x∈S ∧ eval x p=0} J)

/-- .                                                                                     
                                                                                           
                                                                                             -/
def Rule (d e L fmt out : ℕ) (ε A : ℝ) : Prop := ∀ (r : ℕ) (i : SplitInput RealCanon d e 0 L)
    (X Y : Finset (Space i.A.V)) (T : Charts i X Y 0 0) (V : Set (Pt (width d 0)))
    (E : Finset ((splitFamily RealCanon d e 0 L).Pair i)),
    2*((d-e)+d)-1 ≤ r → E ⊆ (splitFamily RealCanon d e 0 L).flags i → E ⊆ X ×ˢ Y →
    V ⊆ T.blueRoot → RQE.HasFormat (RingHom.id ℝ) V fmt → Clean V →
    dim V = (d-e)+d-1 → (∀ z∈E, T.by' z.2 ∈ V) →
    (∀ z∈E, (d-e)+d-2 ≤ dim (V ∩ {w | eval w (T.blueEq z.1)=0})) →
      ∃ Z ⊆ E, (E.card : ℝ) ≤ A * price (d-e) d i.R ε + Z.card ∧
        (Z.Nonempty → ∃ t < r, NativeRaw11.Mask d e 0 L t out i Z)

end Erdos1083.SecondaryExit29
