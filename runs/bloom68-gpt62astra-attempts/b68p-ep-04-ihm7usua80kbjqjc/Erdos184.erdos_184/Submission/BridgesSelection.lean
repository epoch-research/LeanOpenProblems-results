import Submission.BridgesBudget
import Submission.BridgesRounding

/-! Exclude all saturated terminals before thinning the large rows. -/

namespace EG.BridgeConstruction
open Finset

set_option exponentiation.threshold 2000 in
/-- No selected vertex is saturated in any relevant pair. Simultaneously,
for every large pair the edges meeting the selected set use at most half of
the row, even when counted by incidences. -/
theorem select_terminals {V I : Type*} (Q : Finset I) (H : I → Finset (Sym2 V)) (T : Finset V)
    {k s r : ℕ} (b : Budget k s r Q.card) (hT : s ≤ 8*T.card)
    (hcap : ∀ i ∈ Q, (H i).card ≤ 64*s) (hdeg : ∀ i ∈ Q, ∀ v, inc (H i) v ≤ k^700) :
    ∃ A ⊆ T, s ≤ 256*A.card ∧ (∀ i ∈ Q, ∀ v ∈ A, inc (H i) v < k^700) ∧
      ∀ i ∈ Q, k^850 ≤ (H i).card → 2*(∑ v ∈ A, inc (H i) v) ≤ (H i).card := by
  classical
  let Z := marks Q H T (k^700)
  let X := T \ Z
  have hz : 16 * Z.card ≤ s := by
    apply Nat.le_of_mul_le_mul_right (c := k^700) _ (Nat.pow_pos b.pos)
    calc
      _ = 16*(Z.card*k^700) := by ac_rfl
      _ ≤ 16*(Q.card*(2*(64*s))) := Nat.mul_le_mul_left _ (card_marks_mul Q H T _ _ hcap)
      _ = (2048*Q.card)*s := by ring
      _ ≤ k^700*s := Nat.mul_le_mul_right _ b.marksRate
      _ = _ := mul_comm ..
  have hsize : s ≤ 16*X.card := by
    have : T.card ≤ X.card + Z.card := card_le_card_sdiff_add_card
    omega
  let P := Q.filter (fun i => k^850 ≤ (H i).card)
  have hP : P.card ≤ Q.card := card_filter_le ..
  have hnum : 32*P.card*k^700 ≤ k^850 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)).trans b.discrepancy
  obtain ⟨A, ha, hc, hrow⟩ := thin_rows P H X (Nat.pow_pos b.pos) hnum
    (fun i hi => (mem_filter.mp hi).2) (fun i hi => hdeg i (mem_filter.mp hi).1)
  exact ⟨A, ha.trans sdiff_subset, by omega, fun _ hi _ hv => unmarked_lt (ha hv) hi,
    fun i hi hgi => hrow i (mem_filter.mpr ⟨hi, hgi⟩)⟩

end EG.BridgeConstruction
