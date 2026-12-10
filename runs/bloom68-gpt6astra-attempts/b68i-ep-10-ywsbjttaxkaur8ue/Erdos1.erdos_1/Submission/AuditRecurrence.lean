import Submission.AuditCore

/-!
The all-depth telescoping identity, concretely instantiated with the numerical
recurrences, in any commutative ring and for any multiplicative exponential
`m : ℤ → R`. Thus it applies directly to a cyclic group algebra, despite zero
divisors. There is no rational-function field and no cancellation hypothesis.
-/

namespace Audit4c

-- Integer parameters remove all truncated-subtraction side conditions.
def counts : ℕ → ℤ × ℤ
  | 0 => (2,1)
  | t + 1 => let (a,c) := counts t; (2*a*a, a*a+c*c)

def aCount (t : ℕ) : ℤ := (counts t).1
def cCount (t : ℕ) : ℤ := (counts t).2
def bCount (t : ℕ) : ℤ := aCount t - cCount t
def pCount (t : ℕ) : ℤ := 2*aCount t - cCount t

@[simp] theorem aCount_zero : aCount 0 = 2 := rfl
@[simp] theorem cCount_zero : cCount 0 = 1 := rfl
@[simp] theorem aCount_succ (t : ℕ) : aCount (t+1) = 2*aCount t*aCount t := rfl
@[simp] theorem cCount_succ (t : ℕ) :
    cCount (t+1) = aCount t*aCount t + cCount t*cCount t := rfl

section Exponential
variable {R : Type*} [CommRing R]
variable (m : ℤ → R)

/-- F and I are defined by the exact binary-state/edge recurrences. -/
def FI : ℕ → ℤ → R × R
  | 0, d => (1 + m d, 1)
  | t + 1, d =>
    let a := aCount t
    let c := cCount t
    let b := a*a-c*c
    let L := FI t (2*c*d)
    let Rr := FI t (2*a*d)
    ((1 + m (d*b))*L.1*Rr.1,
      L.1*Rr.1 + m (d*b)*L.2*Rr.2)

/-- The closed, all-depth cross-identity. The sole assumption is exponential
multiplicativity; it does not even need a nonzero or a domain assumption. -/
theorem FI_telescope
    (hm : ∀ x y : ℤ, m (x+y) = m x * m y) (t : ℕ) (d : ℤ) :
    (FI m t d).2 * (1 - m (d*aCount t)) =
      (FI m t d).1 * (1 - m (d*cCount t)) := by
  induction t generalizing d with
  | zero =>
    simp only [FI, aCount_zero, cCount_zero, mul_one, one_mul]
    rw [show d*2 = d+d by ring, hm]
    ring
  | succ t ih =>
    let a := aCount t
    let c := cCount t
    let b := a*a-c*c
    let FL := (FI m t (2*c*d)).1
    let IL := (FI m t (2*c*d)).2
    let FR := (FI m t (2*a*d)).1
    let IR := (FI m t (2*a*d)).2
    have hL : IL * (1-m (d*(2*a*c))) = FL * (1-m (d*(2*c*c))) := by
      have hh := ih (2*c*d)
      change IL * (1-m ((2*c*d)*a)) = FL * (1-m ((2*c*d)*c)) at hh
      rw [show (2*c*d)*a = d*(2*a*c) by ring,
        show (2*c*d)*c = d*(2*c*c) by ring] at hh
      exact hh
    have hR : IR * (1-m (d*(2*a*a))) = FR * (1-m (d*(2*a*c))) := by
      have hh := ih (2*a*d)
      change IR * (1-m ((2*a*d)*a)) = FR * (1-m ((2*a*d)*c)) at hh
      rw [show (2*a*d)*a = d*(2*a*a) by ring,
        show (2*a*d)*c = d*(2*a*c) by ring] at hh
      exact hh
    have hw : m (d*(2*a*a)) = m (d*b) * m (d*b) * m (d*(2*c*c)) := by
      rw [show d*(2*a*a) = (d*b+d*b)+d*(2*c*c) by dsimp [b]; ring, hm, hm]
    have hc : m (d*(a*a+c*c)) = m (d*b) * m (d*(2*c*c)) := by
      rw [show d*(a*a+c*c) = d*b+d*(2*c*c) by dsimp [b]; ring, hm]
    have hh := telescope_parent FL FR IL IR (m (d*b))
      (m (d*(2*a*c))) (m (d*(2*c*c))) (m (d*(2*a*a))) hL hR hw
    change (FL*FR + m (d*b)*IL*IR) * (1-m (d*(2*a*a))) =
      ((1+m (d*b))*FL*FR) * (1-m (d*(a*a+c*c)))
    rw [hc]
    exact hh

/-- After the positive partition F=J+X^B I is supplied from the state
bijection, the all-depth guarded identity follows in the same ring. -/
theorem FI_guarded (hm : ∀ x y : ℤ, m (x+y) = m x * m y)
    (t : ℕ) (d : ℤ) (J : R)
    (hpart : (FI m t d).1 = J + m (d*bCount t)*(FI m t d).2) :
    (1-m (d*aCount t)) * (m (d*bCount t)*(FI m t d).1 + J) =
      (1-m (d*pCount t)) * (FI m t d).1 := by
  have ha : m (d*aCount t) = m (d*bCount t) * m (d*cCount t) := by
    rw [show d*aCount t = d*bCount t + d*cCount t by dsimp [bCount]; ring, hm]
  have hp : m (d*pCount t) = m (d*aCount t) * m (d*bCount t) := by
    rw [show d*pCount t = d*aCount t + d*bCount t by dsimp [pCount,bCount]; ring, hm]
  rw [hp]
  exact guarded_identity (FI m t d).1 (FI m t d).2 J
    (m (d*aCount t)) (m (d*bCount t)) (m (d*cCount t)) hpart
    (FI_telescope m hm t d) ha

end Exponential


end Audit4c
