import Submission.Proof.SignedRow15

/-! # The signed physical readout shared by the two inverse branches

This module imports neither a square kernel nor an inverse book. Its predicate
uses the integer abscissae and the genuine row on the signed interval. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.RowRead13

def Row (K : ℕ) (δ c : ℝ) (a : ℤ) (Y b N : ℕ) (v : ℕ × ℕ) : Prop :=
  let w := b^(500*N)
  let R := Y.sqrt
  let q := v.1.lcm v.2
  let k := (Nat.log b (R/v.1) + Nat.log b (R/v.2) + Nat.log b (v.1.gcd v.2))/N
  (0<v.1 ∧ v.1≤R) ∧ (0<v.2 ∧ v.2≤R) ∧ k≤K ∧
    ((w:ℝ)^c+2<(Y:ℝ)/q ∧ (Y:ℝ)/q≤(w:ℝ)^(K+1)) ∧
    (w:ℝ)^c ≤ Row15.size a Y q ∧ (∀p∈Row15.small ((w:ℝ)^2),¬p∣q) ∧
    (Y:ℝ)*Row15.V (Row15.small w)*(Row15.clip w k+δ)/q <
      |Row15.disc (Row15.Z a Y (Row15.small ((w:ℝ)^2))) ((Y:ℝ)*Row15.V (Row15.small ((w:ℝ)^2))) q|

end Erdos970.RowRead13
