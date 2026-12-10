import Submission.ScalarPacketRanks
namespace Erdos104.ThreePort
open Finset MvPolynomial
attribute [local instance low] Classical.propDecidable
open ScalarPacketRanks
def OrderLaw (d A : ℕ) : Prop := ∀ {Q : Finset ℂ} (H : MvPolynomial (Fin 3) ℂ), H ≠ 0 → H.totalDegree ≤ d →
  ∀ (E : Finset Q) (a b c : Q → ℝ) (n J : ℕ),
  (E.image a).card ≤ n → (E.image b).card ≤ n → (E.image c).card ≤ n →
  PairCap E a b 2 → PairCap E a c 2 →
  (∀e∈E, eval ![(c e : ℂ),(b e : ℂ),(a e : ℂ)] H = 0) → n^2 ≤ J*E.card →
  n ≤ 6*d*2*J ∨ ∃ T rev, Rows E T a b c n rev ∧ n^2 ≤ (4*A*2*J)*T.card
end Erdos104.ThreePort
