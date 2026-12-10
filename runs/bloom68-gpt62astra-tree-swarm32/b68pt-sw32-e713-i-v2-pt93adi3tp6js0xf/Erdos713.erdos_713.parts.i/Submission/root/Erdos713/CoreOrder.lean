import Submission.Erdos713.CoreInduce
import Submission.Erdos713.CorePeel
import Submission.Erdos713.CoreParams
import Submission.Erdos713.BoolCoreWitness
import Submission.Erdos713.BoolOrder

/-! Quantitative high-minimum-degree form of the incidence stability criterion. -/
namespace Erdos713.BoolNet

/-- Remove bounded-degree vertices from a near-design. On a core of almost full size the
remaining alternative is either a jointly injective failed Boolean intercalate or proximity
to a power-of-two order. No assumption of exact linearity is needed in the original graph. -/
theorem coreOrder (K : ℕ) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/10) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ q0 : ℝ, 1 ≤ q0 ∧
    ∀ {X : Type*} [Fintype X] (Q : SimpleGraph X) (q : ℝ), q0 ≤ q →
      (1-δ)*q^2 ≤ Fintype.card X → (Fintype.card X : ℝ) ≤ (1+δ)*q^2 →
      (∀ x, (Dg Q x : ℝ) ≤ (1+δ)*q) →
      (1-δ)*Fintype.card X*q ≤ ∑ x, (Dg Q x : ℝ) →
      defect Q ≤ δ*(Fintype.card X : ℝ)^2 →
      ∃ W : Finset X, CoreCert Q K W ∧ (1-η)*Fintype.card X ≤ W.card ∧
        (1-η)*q ≤ Real.sqrt W.card ∧ Real.sqrt W.card ≤ (1+η)*q ∧
        (¬HasStrongFailure (Q.induce (W : Set X)) → Near2 (Real.sqrt W.card) (1/10)) := by
  obtain ⟨δ,hδ,hδ',q0,hq0,hpar⟩ := coreParams K η hη hη'
  refine ⟨δ,hδ,hδ',q0,hq0,?_⟩
  intro X _ Q q hq hnl hnu hmax hsum hdef
  classical
  obtain ⟨W, hW⟩ := exists_coreCert Q K
  let Q' := Q.induce (W : Set X)
  have hc : Fintype.card (W : Set X) = W.card := Fintype.card_coe W
  have hdg (x : (W:Set X)) : (Dg Q' x : ℝ) ≤ (1+δ)*q :=
    (Nat.cast_le.mpr (CoreInduce.maxDg_induce Q x)).trans (hmax x)
  have hupper : (∑ x, (Dg Q' x : ℝ)) ≤ W.card * ((1+δ)*q) := calc
    _ ≤ ∑ _x : (W:Set X), (1+δ)*q := Finset.sum_le_sum fun x _ => hdg x
    _ = _ := by simp
  have hlow := (CoreInduce.degLoss_induce Q hW)
  have hdef' := (CoreInduce.defect_induce_le Q hW)
  obtain ⟨hkeep,lo,hi,hlarge,hmax',havg',hdef''⟩ := hpar q (Fintype.card X)
    W.card (∑ x, (Dg Q' x : ℝ)) (defect Q') hq hnl hnu
    (by exact_mod_cast Finset.card_le_univ W)
    (sub_le_iff_le_add.mpr (hsum.trans hlow)) hupper
    (hdef'.trans (add_le_add_left hdef _))
  refine ⟨W,hW,hkeep,lo,hi,fun hno => ?_⟩
  have hs : Real.sqrt (W.card : ℝ)^2 = W.card := Real.sq_sqrt (by positivity)
  apply near2_of_no_failure Q' _ hlarge (by rw [hc,hs]) (fun x => (hdg x).trans hmax') _ _ hno
  · simpa only [hc] using havg'
  · convert hdef'' using 2 <;> nlinarith only [congrArg (fun a : ℝ => a^2) hs]

end Erdos713.BoolNet
