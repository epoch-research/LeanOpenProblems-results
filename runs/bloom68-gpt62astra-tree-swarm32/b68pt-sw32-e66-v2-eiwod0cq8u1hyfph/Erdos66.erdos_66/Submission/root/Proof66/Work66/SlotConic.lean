import Submission.Proof66.Work66.Quadratic
import Submission.Proof66.Work66.Local
/-! # Exact cardinality of the natural root masks for parabolic slots -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace E66.Slot

/-- Exact ordered root count for a normalized two-digit target. The actual digit values need
only agree with the quadratic masks modulo the prime on the specified two rows. -/
theorem card_roots_conic (l : Slot) {P u v sx sy : ℕ} [Fact P.Prime] (hl : l.p = P)
    (hP : P ≠ 2) (hsx : sx < P) (hsy : sy < P) (d e : ZMod P)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d+e ≠ 0)
    (hu : ∀ x < P, (l.val u x : ZMod P) = (x:ZMod P)^2/d)
    (hv : ∀ y < P, (l.val v y : ZMod P) = (y:ZMod P)^2/e) :
    ((l.roots u v sx sy).card : ℤ) =
      1 + quadraticChar (ZMod P) (d*e) * quadraticChar (ZMod P) ((d+e)*sy-(sx:ZMod P)^2) := by
  simpa only [roots,hl,Nat.mod_eq_of_lt hsx,Nat.mod_eq_of_lt hsy] using
    Quadratic.card_range_pair_conic hP sx sy d e hd he hde (l.val u) (l.val v) hu hv

end E66.Slot
