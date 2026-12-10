import Submission.RawGuide
import Submission.HighInput
import Submission.SparseCutoff
import Submission.ReadyJetField

/-! # Combining prepared diagrams, jet fields and the contact cutoff

The two field/valuation laws below are separate: `ContactCut` bounds rich high
configurations subject to a raw quota, and `RawGuide` supplies that quota subject
to the jet test. Both quantifier orders leave one uniform small-seed cutoff. -/

namespace Erdos104.CurveDiagram
open TauCeti GaugeLayer Diagram JetInterpolation.TC ScalarContact

/-- A definitional handoff on the same diagram, points, marks, height and labels. -/
def Ready.highInput {F I E : Type*} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
    [Fintype I] [Fintype E] {hF : IsFunctionField ℂ F} {D : Diagram F I E} {d R H L : ℕ}
    (r : Ready hF D d R H L) : HighInput hF D 1 d R H :=
  ⟨r.marks,r.cap,r.snap,r.pos,r.raw_z,r.raw_w,r.dense,r.high⟩

/-- Supplying the raw quota from the *actual* curve basis on all its test sets. -/
theorem Ready.raw_quota {F I E : Type} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
    [IsScalarTower ℂ (RatFunc ℂ) F] [Fintype I] [Fintype E] {hF : IsFunctionField ℂ F}
    {D : Diagram F I E} {d R H L q K A : ℕ} (r : Ready hF D d R H L) (g : RawGuide q K A)
    (hn : (9*A)*(L+1)^2 ≤ Fintype.card I) : Quota hF I q H K :=
  g hF r.pos r.jetField (room_jet hn)

/-- The integer scale `H` is not part of the size requirement. In particular no
factor depending on the transcendence degree, the height or the number of marks
is hidden in the coefficient of the quadratic seed-width bound. -/
theorem bankBan_of_contactCut {d R q K N A : ℕ} (cut : ContactCut.{0,0,0} 1 d R q K N) (g : RawGuide q K A) :
    BankBan d R (max N (9*A)) := by
  intro F I E _ _ _ _ _ _ hF D H L r hn
  have hp : 0<(L+1)^2 := Nat.pow_pos (Nat.succ_pos L)
  exact cut r.highInput ((le_max_left ..).trans ((Nat.le_mul_of_pos_right _ hp).trans hn))
    (r.raw_quota g ((Nat.mul_le_mul_right _ (le_max_right ..)).trans hn))

/-- Combining the two literal interfaces before taking any limits or selecting
a dense sequence. A kernel-facing assembler supplies `cuts` and `guide` directly. -/
theorem bankBan_uniform
    (cuts : ∀ d R, ∃q, 0<q ∧ ∃K, 0<K ∧ ∃N,ContactCut.{0,0,0} 1 d R q K N)
    (guide : ∀ q K, 0<q → 0<K → ∃A,RawGuide q K A) :
    ∀ d R, ∃B,BankBan d R B := by
  intro d R; obtain ⟨q,hq,K,hK,N,cut⟩ := cuts d R
  obtain ⟨A,gg⟩ := guide q K hq hK
  exact ⟨_,bankBan_of_contactCut cut gg⟩

end Erdos104.CurveDiagram
