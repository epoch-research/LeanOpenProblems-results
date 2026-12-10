import Submission.Erdos713.ChooseTrace

/-! Routing all incidence paths while preserving the privacy of their labels. -/
open scoped Classical
set_option linter.unusedSectionVars false
namespace E713.Fine
open Finset PPath RunKernel
noncomputable section
variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

lemma card_coreSet {k : ℕ} (r : Trace k V) : (coreSet r).card ≤ 4*k := by
  apply Finset.card_image_le.trans
  have : Fintype.card Pattern.Cell = 4 := by decide
  simp [this,Nat.mul_comm]

lemma card_markSet {k ℓ : ℕ} (r : Trace k V) (pin : V→V→Finset W) (hm:∀x u,(pin x u).card≤ℓ) :
    (markSet pin r).card ≤ k*(2*ℓ) := by
  calc
    _ ≤ ∑i:Fin k,(mr pin (r i)).card := Finset.card_biUnion_le
    _ ≤ ∑_i:Fin k,2*ℓ := sum_le_sum fun i _=> (Finset.card_union_le _ _).trans (by
      have := hm (r i).2.2.2 (r i).2.1; have := hm (r i).2.2.2 (r i).2.2.1; omega)
    _ = _ := by simp


end
end E713.Fine
