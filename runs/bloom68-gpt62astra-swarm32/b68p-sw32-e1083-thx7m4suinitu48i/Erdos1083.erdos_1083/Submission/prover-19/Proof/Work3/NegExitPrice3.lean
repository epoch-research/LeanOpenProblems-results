import Submission.Proof.Work3.NegLowFold3
import Submission.Proof.Work3.NegSafeCuts3
import Submission.Proof.Work.SafePackets24

/-! # Pricing the original exit classes of the negative root

Both the low-rank witness cut and the ordinary endpoints use the native flags of the
parent family. The price of the initial cut's strict leaves uses its dirty bill,
no good-child assumption. -/

namespace Erdos1083.NegExitPrice3
open NegInstance3 PolarForest32 PolarClaims5 FoldedForest

variable {a b nx ny : ℕ} {F : Family a b} {ε : ℝ}

/-- The single exit predicate used by the root cutter, with one uniform format. -/
abbrev Either (F : Family a b) (ha : 2 ≤ a) (hab : a ≤ b) (nx ny : ℕ) : Mask F :=
  fun D i E => Safe F nx ny D i E ∨ SceneMask F ha hab nx ny (2^(a+b-1)) D i E

/-- Uniformly price both exit classes on any original family. The endpoints use the
actual scheduled provider. The witness class permits the entire chart dimension,
not a closure assumption on its walls. -/
theorem affordable (ha : 2 ≤ a) (hab : a ≤ b) (hε : 0 < ε) (bill : DirtyBill F ε) :
    Affordable F ε (Either F ha hab nx ny) := by
  have ps : Affordable F ε (Safe F nx ny) := NegSafe3.safe_affordable_of_provider ha hab hε
    (Safe26.provider_of_schedule F (by omega) (by omega) hε) bill
  have pw := NegLow3.scene_affordable ha hab hε bill ps (2^(a+b-1))
  let M : Bool → Mask F
    | false => Safe F nx ny
    | true => SceneMask F ha hab nx ny (2^(a+b-1))
  have pay : ∀ z, Affordable F ε (M z) := by rintro (_|_); exacts [ps,pw]
  apply Affordable.of_subsets (Affordable.anyOf pay)
  intro d
  refine ⟨d,fun i E he hor => ?_⟩
  rcases hor with hs|hw
  · exact ⟨E,fun _ h => h,he,false,hs⟩
  · exact ⟨E,fun _ h => h,he,true,hw⟩

/-- The original compressed claim from the one pre-priced geometric root capture,
without any additional family, scale, increasing-format, or subordinate-forest I.H. -/
theorem finish {Cn : CanonicalSystem} (ha : 2 ≤ a) (hab : a ≤ b) (hε : 0 < ε)
    (geo : Captures (termFamily Cn .neg a b 0 0) ε (full _)
      (Either _ ha hab ((a+b-1)+1) (a+b-1)))
    (bill : DirtyBill (termFamily Cn .neg a b 0 0) ε) : TermClaim Cn .neg a b 0 0 ε :=
  term_of_affordable (assemble geo (affordable ha hab hε bill) bill)

end Erdos1083.NegExitPrice3
