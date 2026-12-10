import Submission.VW.Interface

/-! Bounds used in the finite construction. All division in an exponent below is natural division. -/
namespace VW

def cap (k N R : ℕ) := 100 * (R+1) * (k+1) * (Nat.log 2 N+3)
def totalBound (h k L R N : ℕ) := (k+L*R+R+cap k N R+2)^(14*h)
def localBound (h k R N : ℕ) := (k+R+cap k N R+2)^(3+21*h)
noncomputable def guardCost (k r P T : ℕ) : ℝ :=
  (k : ℝ) * (4*(P : ℝ)*Real.exp (-(r : ℝ)/128) + 4*(T : ℝ)*Real.exp (-(k : ℝ)/128))
noncomputable def softUnit (p k D J : ℕ) : ℝ :=
  (p:ℝ)^2 * (1-1/(J:ℝ))^(k/(2*D))
noncomputable def flipCost (N p k D T J : ℕ) : ℝ :=
  2*(N:ℝ)^2*(1/(J:ℝ))^(k/8) +
    2*(T:ℝ)*(k:ℝ)^(D+1)*((D+1:ℕ):ℝ)^(D+1)*((D+1:ℕ):ℝ)*softUnit p k D J

/-- Strong collection of conditions used by the finite lemma; no W numbers appear. -/
structure Setting (m k r p L J : ℕ) : Prop where
  hm : 0 < m
  hk : 2 ≤ k
  hDk : 2*m < k
  hr : 0 < r
  hrk : r ≤ k
  hrare : 32*(m^2+1) ≤ r
  hp : p.Prime
  hkp : k < p
  hL : 0 < L
  hLp : L < p
  hcode : (k^3)^(m^2) ≤ p
  hsat : Saturates k r L
  hJ : 2 ≤ J
  hguard : guardCost k r (localBound (m^2) k (k^3) (p^(m^2)))
    (totalBound (m^2) k L (k^3) (p^(m^2))) ≤ 1/2
  hunit : softUnit p k (2*m) J ≤ 1
  hflip : flipCost (p^(m^2)) p k (2*m) (totalBound (m^2) k L (k^3) (p^(m^2))) J < 1

end VW
