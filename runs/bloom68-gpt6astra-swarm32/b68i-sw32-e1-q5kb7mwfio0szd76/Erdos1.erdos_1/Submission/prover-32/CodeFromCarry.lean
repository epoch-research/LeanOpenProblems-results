import Submission.CarryCore
import Submission.CarryWeakCode
import Submission.MaskFinsetBridge

/-! From recursive carry certificates to modular codes on finite subsets. -/

namespace Erdos1.Carry

variable {I : Type*} [Fintype I]

lemma value_eq_weight (w : I → ℕ) (x : I → Bool) :
    value w x = MaskFinsetBridge.weight w x := by
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> simp [h]

namespace Certificate

variable (C : Certificate I)

lemma weak_mod :
    ∀ s t : Finset I, s.card = t.card →
      (∑ i ∈ s, C.weights i) % C.q = (∑ i ∈ t, C.weights i) % C.q → s = t := by
  apply MaskFinsetBridge.weak_of_masks C.weights C.q
  have hi := CarryWeakCode.injective_mod_grade (value C.weights) grade
    C.advance C.wrap (C.q + C.r) C.q C.total_pos
    C.advance_value C.advance_grade C.injective_mod
  simpa only [value_eq_weight, grade, MaskFinsetBridge.grade] using hi

lemma weak_mod_residues :
    ∀ s t : Finset I, s.card = t.card →
      (∑ i ∈ s, C.weights i % C.q) % C.q =
        (∑ i ∈ t, C.weights i % C.q) % C.q → s = t := by
  intro s t hcard hmod
  apply C.weak_mod s t hcard
  exact (Finset.sum_nat_mod s C.q C.weights).trans
    (hmod.trans (Finset.sum_nat_mod t C.q C.weights).symm)

end Certificate

end Erdos1.Carry

#print axioms Erdos1.Carry.Certificate.weak_mod
#print axioms Erdos1.Carry.Certificate.weak_mod_residues
