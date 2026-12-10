import Submission.WireDensity

/-! # Finite rarity exponents for the two near-plane rerouting steps

At either step both state spaces have at most `q^6` members, while degree costs one
more power of `q` than exposure. A failed density test for all bad atoms bounds their
fourth moment at scale `q^(s+7)`, with a saving of a full factor `q`. No rounding,
iteration of the trace estimate, or limiting argument is needed.
-/
namespace Erdos713.WireMacro
open WireConflict

/-- `cD*q^(s+1)` and `cE*q^s` are respectively degree and exposure on both sides.
The blocker size is already included in `b`. This factor does not depend on `q`. -/
def rarityFactor (k b cD cE : ℕ) : ℕ := 4 * (Bip.cost k b cD cD cE cE)^2

private theorem cost_scale (k b q cD cE s : ℕ) :
    Bip.cost k b (cD*q^(s+1)) (cD*q^(s+1)) (cE*q^s) (cE*q^s) =
      Bip.cost k b cD cD cE cE * q^(2*s+1) := by
  simp only [Bip.cost, max_self]
  rw [show 2*s+1 = (s+1)+s by omega, pow_add]; ring

/-- Substitute the geometric powers in the *actual* integer hypothesis of f261.
Works for any `j=k+1≥12`, in particular the required `j=1000`. `nBad` need not be
a whole atom space; this is normally applied on the subset whose fixed-size lists
block a fully private return. -/
theorem bad_fourth_of_density_fail {q k b s cD cE nx ny nBad : ℕ}
    (hq : 0 < q) (hj : 12 ≤ k+1) (hx : nx ≤ q^6) (hy : ny ≤ q^6)
    (hbad : nBad^(2*(k+1)) ≤ (nx+ny)*(nx*ny*
      Bip.cost k b (cD*q^(s+1)) (cD*q^(s+1)) (cE*q^s) (cE*q^s))^(k+1)) :
    nBad^4 * q ≤ rarityFactor k b cD cE * (q^(s+7))^4 := by
  let j := k+1
  let C := Bip.cost k b cD cD cE cE
  have hhouse : nx + ny ≤ 2 * q^6 := by omega
  have hinner : nx*ny*Bip.cost k b (cD*q^(s+1)) (cD*q^(s+1)) (cE*q^s) (cE*q^s) ≤
      C*q^(2*s+13) := by
    rw [cost_scale]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy)).trans_eq ?_
    change q^6*q^6*(C*q^(2*s+1)) = C*q^(2*s+13)
    ring
  have h : nBad^(2*j) ≤ (2*q^6) * (C*q^(2*s+13))^j :=
    hbad.trans (Nat.mul_le_mul hhouse (Nat.pow_le_pow_left hinner _))
  have hsmall : (2*q^6)^2 ≤ (4*q)^j := by
    rw [mul_pow, ← pow_mul, mul_pow]
    apply Nat.mul_le_mul
    · simpa using (Nat.pow_le_pow_right (n := 4) (by decide) (show 1 ≤ j by omega))
    · exact Nat.pow_le_pow_right hq (by omega)
  apply (Nat.pow_le_pow_iff_left (n := j) (by omega)).mp
  calc
    (nBad^4*q)^j = (nBad^(2*j))^2*q^j := by ring
    _ ≤ ((2*q^6)*(C*q^(2*s+13))^j)^2*q^j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = (2*q^6)^2 * ((C*q^(2*s+13))^j)^2 * q^j := by rw [mul_pow]
    _ ≤ (4*q)^j * ((C*q^(2*s+13))^j)^2 * q^j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsmall)
    _ = (4*q * (C*q^(2*s+13))^2 * q)^j := by ring
    _ = (rarityFactor k b cD cE * (q^(s+7))^4)^j := by
      congr 1
      change 4*q*(C*q^(2*s+13))^2*q = 4*C^2*(q^(s+7))^4
      ring

end Erdos713.WireMacro
