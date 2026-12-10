import Submission.DRC.Counting
import Submission.DRC.Bounds

/-! Specialization of the finite averaging lemma to the scales used in `Classes`. -/

noncomputable section
open Finset
namespace EG.DRC

open scoped Classical in
lemma extract_from_dense {α β : Type*} (T : Finset α) (U : Finset β) (R : α → β → Prop)
    {n m : ℕ} (hm : 513*513 ≤ m) (hT : m^999500 ≤ T.card) (hTn : T.card ≤ n)
    (hn : n ≤ m^1000001) (hU : m^969999 ≤ U.card)
    (hinc : T.card*U.card ≤ m^11 * ∑ x ∈ T, (U.filter (R x)).card) :
    ∃ C ⊆ T, m^993000 ≤ C.card ∧ ∃ W ⊆ U, W.card = 513 ∧
      (∀ x ∈ C, ∀ z ∈ W, R x z) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        m^950000 ≤ (U.filter fun z ↦ R x z ∧ R y z).card := by
  classical
  have hm3 : 3 ≤ m := le_trans (by decide : 3 ≤ 513*513) hm
  have hm0 : 0 < m := (by decide : 0 < 3).trans_le hm3
  have hUne := card_pos.mp ((pow_pos_nat hm0 _).trans_le hU)
  obtain ⟨H,hHT,hsize,hdeg⟩ := dense_rows T hUne R (m^11) hinc
  have scale := twice_density_le (m := m) (by omega)
  apply extract_of_budgets R T U H 512 (m^993000) (m^950000) n (m^12) hUne
    (pow_pos_nat hm0 _) (pow_pos_nat hm0 _) hTn hHT
  · exact fun x hx ↦ (hdeg x hx).trans (Nat.mul_le_mul_right _ scale)
  · simp only [show 512+1 = 513 by decide]
    apply Nat.le_of_mul_le_mul_right (c := m^12) _ (pow_pos_nat hm0 _)
    calc
      _ ≤ m^999500 := mass_budget hm3
      _ ≤ T.card := hT
      _ ≤ (2*m^11)*H.card := hsize
      _ ≤ H.card*m^12 := by rw [mul_comm H.card]; exact Nat.mul_le_mul_right _ scale
  · simp only [show 512+1 = 513 by decide]
    exact bad_budget hm0 hn hU
  · exact repeats_budget hm hn hU

end EG.DRC
