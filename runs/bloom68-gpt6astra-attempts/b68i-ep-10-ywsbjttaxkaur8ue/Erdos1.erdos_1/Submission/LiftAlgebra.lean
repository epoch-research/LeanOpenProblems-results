import Submission.AuditPacking

/-! Division-free integer operations and lifts for the audited cyclic trees. -/
namespace Audit4c

/-- Coordinatewise zero on a recursive tree. -/
def wZero : (t : ℕ) → Weights t
  | 0 => 0
  | t+1 => (0, wZero t, wZero t)

/-- Coordinatewise addition on recursive trees. -/
def wAdd : (t : ℕ) → Weights t → Weights t → Weights t
  | 0, x, y => x+y
  | t+1, (a,l,r), (b,m,s) => (a+b,wAdd t l m,wAdd t r s)

/-- Integer scaling, with no coordinate division. -/
def wScale : (t : ℕ) → ℤ → Weights t → Weights t
  | 0, z, x => z*x
  | t+1, z, (a,l,r) => (z*a,wScale t z l,wScale t z r)

@[simp] theorem root_wZero (t : ℕ) : root t (wZero t) = 0 := by
  cases t <;> rfl

@[simp] theorem root_wAdd (t : ℕ) (x y : Weights t) :
    root t (wAdd t x y) = root t x + root t y := by
  cases t <;> rfl

@[simp] theorem root_wScale (t : ℕ) (z : ℤ) (x : Weights t) :
    root t (wScale t z x) = z * root t x := by
  cases t <;> rfl

@[simp] theorem value_wZero (t : ℕ) (s : Bits t) : value t (wZero t) s = 0 := by
  induction t with
  | zero => simp [value, wZero]
  | succ t ih => rcases s with ⟨b,x,y⟩; simp [value, wZero, ih]

@[simp] theorem value_wAdd (t : ℕ) (u v : Weights t) (s : Bits t) :
    value t (wAdd t u v) s = value t u s + value t v s := by
  induction t with
  | zero => cases s <;> simp [value, wAdd]
  | succ t ih =>
    rcases u with ⟨a,l,r⟩
    rcases v with ⟨b,m,n⟩
    rcases s with ⟨c,x,y⟩
    cases c <;> simp [value, wAdd, ih] <;> ring

@[simp] theorem value_wScale (t : ℕ) (z : ℤ) (w : Weights t) (s : Bits t) :
    value t (wScale t z w) s = z * value t w s := by
  induction t with
  | zero => cases s <;> simp [value, wScale]
  | succ t ih =>
    rcases w with ⟨a,l,r⟩
    rcases s with ⟨b,x,y⟩
    cases b <;> simp [value, wScale, ih] <;> ring

/-- Equality can be tested on binary subset evaluations. -/
theorem weights_ext (t : ℕ) (u v : Weights t)
    (h : ∀ s, value t u s = value t v s) : u = v := by
  induction t with
  | zero => simpa [value] using h true
  | succ t ih =>
    rcases u with ⟨a,l,r⟩
    rcases v with ⟨b,m,n⟩
    have hzero (w : Weights t) : value t w (zeroBits t) = 0 := by
      clear h ih a b l r m n
      induction t with
      | zero => simp [value, zeroBits]
      | succ t ih => rcases w with ⟨a,l,r⟩; simp [value, zeroBits, ih]
    have hab : a = b := by simpa [value, hzero] using h (true,zeroBits t,zeroBits t)
    have hl : l = m := ih l m (fun s => by simpa [value, hzero] using h (false,s,zeroBits t))
    have hr : r = n := ih r n (fun s => by simpa [value, hzero] using h (false,zeroBits t,s))
    simp [hab, hl, hr]

/-- The raw integer tree whose evaluation is the audited rawValue. -/
def rawWeights : (t : ℕ) → Weights t
  | 0 => 1
  | t+1 => (bCount (t+1),wScale t (2*cCount t) (rawWeights t),
      wScale t (2*aCount t) (rawWeights t))

@[simp] theorem root_rawWeights (t : ℕ) : root t (rawWeights t) = bCount t := by
  cases t <;> rfl

@[simp] theorem value_rawWeights (t : ℕ) (s : Bits t) :
    value t (rawWeights t) s = rawValue t s := by
  induction t with
  | zero => rfl
  | succ t ih => rcases s with ⟨b,x,y⟩; simp [value, rawWeights, rawValue, ih]

/-- Index u denotes positive tree depth u+1. -/
def liftK : (u : ℕ) → Weights (u+1)
  | 0 => (1,-2,4)
  | u+1 => (1,wScale (u+1) 2 (liftK u),wZero (u+1))

def liftC : ℕ → ℤ
  | 0 => 1
  | u+1 => aCount (u+1) * liftC u

def liftQ (u : ℕ) : ℤ := 2 ^ (u+3)

/-- The integral lift, constructed only by integer sums and products. -/
def liftL : (u : ℕ) → Weights (u+1)
  | 0 => (1,-3,5)
  | u+1 => (aCount (u+1) * liftC u,
      wAdd (u+1) (wScale (u+1) (cCount (u+1)) (liftL u))
        (wScale (u+1) (liftC u * (3*aCount (u+1)-2*cCount (u+1))) (liftK u)),
      wScale (u+1) (-liftC u) (rawWeights (u+1)))

@[simp] theorem liftQ_zero : liftQ 0 = 8 := rfl
@[simp] theorem liftQ_succ (u : ℕ) : liftQ (u+1) = 2 * liftQ u := by
  unfold liftQ
  rw [show u+1+3 = (u+3)+1 by omega, pow_succ]
  ring

theorem liftQ_pos (u : ℕ) : 0 < liftQ u := by unfold liftQ; positivity

@[simp] theorem root_liftK (u : ℕ) : root (u+1) (liftK u) = 1 := by
  cases u <;> rfl

@[simp] theorem root_liftL (u : ℕ) : root (u+1) (liftL u) = liftC u := by
  cases u <;> rfl

/-- The auxiliary scalar is the exact integer quotient A/q. -/
theorem liftQ_mul_liftC (u : ℕ) : liftQ u * liftC u = aCount (u+1) := by
  induction u with
  | zero => norm_num [liftC, aCount_succ]
  | succ u ih =>
    rw [liftQ_succ, liftC, aCount_succ (u+1)]
    calc
      2 * liftQ u * (aCount (u+1) * liftC u) =
          2 * aCount (u+1) * (liftQ u * liftC u) := by ring
      _ = _ := by rw [ih]

/-- The key integer identity, at the level of every subset evaluation. -/
theorem lift_value_identity (u : ℕ) (s : Bits (u+1)) :
    liftQ u * value (u+1) (liftL u) s =
      pCount (u+1) * value (u+1) (liftK u) s - rawValue (u+1) s := by
  induction u with
  | zero =>
    rcases s with ⟨b,x,y⟩
    cases b <;> cases x <;> cases y <;>
      norm_num [liftL, liftK, value, rawValue, pCount, bCount, aCount_succ,
        cCount_succ]
  | succ u ih =>
    rcases s with ⟨b,x,y⟩
    have hx := ih x
    have hy := liftQ_mul_liftC u
    change liftQ (u+1) *
        ((if b = true then aCount (u+1)*liftC u else 0) +
          value (u+1)
            (wAdd (u+1) (wScale (u+1) (cCount (u+1)) (liftL u))
              (wScale (u+1) (liftC u*(3*aCount (u+1)-2*cCount (u+1))) (liftK u))) x +
          value (u+1) (wScale (u+1) (-liftC u) (rawWeights (u+1))) y) =
      pCount (u+1+1) * ((if b = true then 1 else 0) +
        value (u+1) (wScale (u+1) 2 (liftK u)) x + value (u+1) (wZero (u+1)) y) -
      ((if b = true then bCount (u+1+1) else 0) +
        2*cCount (u+1)*rawValue (u+1) x + 2*aCount (u+1)*rawValue (u+1) y)
    simp only [value_wAdd, value_wScale, value_wZero, value_rawWeights, liftQ_succ]
    unfold pCount at *
    rw [aCount_succ (u+1), cCount_succ (u+1), bCount_next (u+1)]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · linear_combination 2*cCount (u+1)*hx +
        (2*(3*aCount (u+1)-2*cCount (u+1))*value (u+1) (liftK u) x -
          2*rawValue (u+1) y)*hy
    · linear_combination 2*cCount (u+1)*hx +
        (2*aCount (u+1) + 2*(3*aCount (u+1)-2*cCount (u+1))*value (u+1) (liftK u) x -
          2*rawValue (u+1) y)*hy

/-- The division-free vector identity qL=PK-R. -/
theorem lift_weights_identity (u : ℕ) :
    wScale (u+1) (liftQ u) (liftL u) =
      wAdd (u+1) (wScale (u+1) (pCount (u+1)) (liftK u))
        (wScale (u+1) (-1) (rawWeights (u+1))) := by
  apply weights_ext
  intro s
  simpa only [value_wScale, value_wAdd, value_rawWeights, neg_one_mul, sub_eq_add_neg]
    using lift_value_identity u s

/-- Reduction of the integer lift identity is precisely the cyclic transfer hypothesis. -/
theorem lift_value_mod (u : ℕ) (s : Bits (u+1)) :
    (rawValue (u+1) s : ZMod (modulus (u+1))) =
      -(liftQ u : ZMod (modulus (u+1))) *
        (value (u+1) (liftL u) s : ZMod (modulus (u+1))) := by
  have h := congrArg (fun z : ℤ => (z : ZMod (modulus (u+1))))
    (lift_value_identity u s)
  simp only [Int.cast_mul, Int.cast_sub, pCount_card, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, zero_sub] at h
  linear_combination h

/-- The distinguished root has the matching raw cyclic increment. -/
theorem lift_root_mod (u : ℕ) :
    (bCount (u+1) : ZMod (modulus (u+1))) =
      -(liftQ u : ZMod (modulus (u+1))) * (liftC u : ZMod (modulus (u+1))) := by
  have h : bCount (u+1) + liftQ u * liftC u = pCount (u+1) := by
    rw [liftQ_mul_liftC]
    unfold bCount pCount
    ring
  have hz := congrArg (fun z : ℤ => (z : ZMod (modulus (u+1)))) h
  simp only [Int.cast_mul, Int.cast_add, pCount_card, Int.cast_natCast,
    ZMod.natCast_self] at hz
  linear_combination hz

/-- Every lifted tree has distinct integer binary subset sums. -/
theorem lift_binary_injective (u : ℕ) :
    Function.Injective (value (u+1) (liftL u)) :=
  lifted_binary_injective (u+1) _ (liftQ u) (lift_value_mod u)

/-- The lifted root gap always raises the subset cardinality by one. -/
theorem lift_rank (u : ℕ) (x y : Bits (u+1))
    (hxy : value (u+1) (liftL u) y = value (u+1) (liftL u) x + liftC u) :
    rank (u+1) y = rank (u+1) x + 1 :=
  lifted_root_rank (u+1) _ (liftC u) (liftQ u)
    (lift_value_mod u) (lift_root_mod u) x y hxy

end Audit4c
