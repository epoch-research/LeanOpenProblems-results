import Submission.Proof.Work.JointCalls19
import Submission.Proof.Work.WittSector24

/-! Singular bare Witt roots need only the strict blue-budget call. -/
namespace Erdos1083.WittPrecharge24
open PolarClaims5 PolarJoint19 WittSector24

abbrev RemovedPrice (a b : ℕ) (ε : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ i : Input a b,
  0 < Module.finrank ℝ i.A.Q.radical → ((removed i).card : ℝ) ≤ C * price a b i.R ε
abbrev RootPrice (a b : ℕ) (ε : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ i : Input a b,
  0 < Module.finrank ℝ i.A.Q.radical → ((flags Annihilates i.X i.Y).card : ℝ) ≤ C * price a b i.R ε +
    (flags Annihilates (transverse i) (offCenter i)).card

variable {a b : ℕ} {ε : ℝ} (ha : 2 ≤ a) (hε : 0 < ε)
variable (lowerBlue : ∀ k, k < b → a ≤ k → 0 < a → PolarOuter19.TermDone .witt a k 0 0)
include ha hε lowerBlue

theorem removed_price_of_lowerBlue : RemovedPrice a b ε :=
  WittSector24.removed_price ha hε.le (fun k hak hkb => lowerBlue k hkb hak (by omega) ε hε)
theorem root_price_of_lowerBlue : RootPrice a b ε :=
  WittSector24.root_price ha hε.le (fun k hak hkb => lowerBlue k hkb hak (by omega) ε hε)

omit lowerBlue
theorem removed_price_of_calls (calls : BareCalls .witt a b) : RemovedPrice a b ε :=
  removed_price_of_lowerBlue ha hε calls.lowerBlue
theorem root_price_of_calls (calls : BareCalls .witt a b) : RootPrice a b ε :=
  root_price_of_lowerBlue ha hε calls.lowerBlue

end Erdos1083.WittPrecharge24
