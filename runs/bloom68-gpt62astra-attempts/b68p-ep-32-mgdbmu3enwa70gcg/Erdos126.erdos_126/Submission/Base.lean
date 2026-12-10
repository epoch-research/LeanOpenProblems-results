import FormalConjecturesUtil

/-! Reduced sums, reduced differences and prime-power level kernels. -/

namespace Erdos126

def redSum (a b : ℕ) : ℕ := a / a.gcd b + b / a.gcd b

def redGap (a b : ℕ) : ℕ := Nat.dist (a / a.gcd b) (b / a.gcd b)

def height (a b : ℕ) : ℕ := max (a / a.gcd b) (b / a.gcd b)

def delta (p : ℕ) : ℕ := (2 : ℕ).factorization p

noncomputable def tag (p j a : ℕ) : ℕ × ZMod (p ^ j) :=
  (a.factorization p, ((a / p ^ (a.factorization p) : ℕ) : ZMod (p ^ j)))

def flipTag {m : ℕ} (t : ℕ × ZMod m) : ℕ × ZMod m := (t.1, -t.2)

@[simp] theorem flipTag_flipTag {m : ℕ} (t : ℕ × ZMod m) : flipTag (flipTag t) = t := by
  simp [flipTag]

noncomputable def kern1 (p j a b : ℕ) : ℝ := by
  classical exact (if tag p j a = tag p j b then 1 else 0) -
    (if tag p j a = flipTag (tag p j b) then 1 else 0)

noncomputable def kern (H p a b : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (Nat.log p H), kern1 p (i+1) a b

@[simp] theorem redSum_self {a : ℕ} (ha : 0 < a) : redSum a a = 2 := by
  simp [redSum, Nat.div_self ha]

theorem redGap_le (a b : ℕ) : redGap a b ≤ redSum a b := by
  unfold redGap redSum Nat.dist
  exact Nat.add_le_add (Nat.sub_le ..) (Nat.sub_le ..)

theorem redGap_pos {a b : ℕ} (hab : a ≠ b) : 0 < redGap a b := by
  have hn : a / a.gcd b ≠ b / a.gcd b := by
    intro h
    have h' := congrArg (· * a.gcd b) h
    apply hab
    simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left a b), Nat.div_mul_cancel (Nat.gcd_dvd_right a b)] using h'
  unfold redGap Nat.dist
  omega

end Erdos126
