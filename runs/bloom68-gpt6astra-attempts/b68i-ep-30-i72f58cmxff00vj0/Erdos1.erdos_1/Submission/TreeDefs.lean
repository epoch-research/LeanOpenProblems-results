import FormalConjecturesUtil

/-! Recursive parameters, configurations, and coordinates for the binary-tree construction. -/

namespace TreeDSS

/-- The parameters of the complete-tree construction. -/
def pq : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let p := (pq k).1
    let q := (pq k).2
    let P := p * (p + 2 * q)
    (P, P + 2 * q ^ 2)

def p (k : ℕ) : ℕ := (pq k).1
def q (k : ℕ) : ℕ := (pq k).2
def N (k : ℕ) : ℕ := p k + q k
def D (k : ℕ) : ℕ := 2 ^ (k + 1)
def size : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * size k + 1

@[simp] theorem p_zero : p 0 = 1 := rfl
@[simp] theorem q_zero : q 0 = 1 := rfl
@[simp] theorem N_zero : N 0 = 2 := rfl
@[simp] theorem D_zero : D 0 = 2 := rfl
@[simp] theorem p_succ (k : ℕ) : p (k+1) = p k * (p k + 2 * q k) := rfl
@[simp] theorem q_succ (k : ℕ) : q (k+1) = p (k+1) + 2 * q k ^ 2 := rfl
@[simp] theorem size_zero : size 0 = 1 := rfl
@[simp] theorem size_succ (k : ℕ) : size (k+1) = 2 * size k + 1 := rfl

/-- Binary configurations on a full tree; the middle bit is the root. -/
def Config : ℕ → Type
  | 0 => Bool
  | k + 1 => Config k × Bool × Config k

instance configFintype : (k : ℕ) → Fintype (Config k)
  | 0 => inferInstanceAs (Fintype Bool)
  | k+1 => by
    letI := configFintype k
    exact inferInstanceAs (Fintype (Config k × Bool × Config k))

instance configDecidableEq : (k : ℕ) → DecidableEq (Config k)
  | 0 => inferInstanceAs (DecidableEq Bool)
  | k+1 => by
    letI := configDecidableEq k
    exact inferInstanceAs (DecidableEq (Config k × Bool × Config k))

/-- Profiles retain child profiles and the difference of child cardinalities. -/
def Profile : ℕ → Type
  | 0 => PUnit
  | k+1 => ℤ × Profile k × Profile k

instance profileDecidableEq : (k : ℕ) → DecidableEq (Profile k)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | k+1 => by
    letI := profileDecidableEq k
    exact inferInstanceAs (DecidableEq (ℤ × Profile k × Profile k))

def bit (b : Bool) : ℕ := if b then 1 else 0
@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

def count : (k : ℕ) → Config k → ℕ
  | 0, b => bit b
  | k+1, (l,b,r) => count k l + bit b + count k r

def profile : (k : ℕ) → Config k → Profile k
  | 0, _ => PUnit.unit
  | k+1, (l,_,r) => ((count k l : ℤ) - count k r, profile k l, profile k r)

def IsMin : (k : ℕ) → Config k → Prop
  | 0, b => b = false
  | k+1, (l,b,r) => b = false ∧ (IsMin k l ∨ IsMin k r)

def IsMax : (k : ℕ) → Config k → Prop
  | 0, b => b = true
  | k+1, (l,b,r) => b = true ∧ (IsMax k l ∨ IsMax k r)

abbrev MinConfig (k : ℕ) := {x : Config k // IsMin k x}
abbrev MaxConfig (k : ℕ) := {x : Config k // IsMax k x}

noncomputable instance minConfigFintype (k : ℕ) : Fintype (MinConfig k) :=
  Fintype.ofFinite _
noncomputable instance maxConfigFintype (k : ℕ) : Fintype (MaxConfig k) :=
  Fintype.ofFinite _

def emptyConfig : (k : ℕ) → Config k
  | 0 => false
  | k+1 => (emptyConfig k, false, emptyConfig k)

def auxSum : (k : ℕ) → Config k → ℤ
  | 0, b => bit b
  | k+1, (l,b,r) =>
    2 * (q k : ℤ) * auxSum k l + (p (k+1) : ℤ) * bit b +
      2 * (N k : ℤ) * auxSum k r

def spineSum : (k : ℕ) → Config k → ℤ
  | 0, b => bit b
  | k+1, (l,b,_) => 2 * spineSum k l + bit b

/-- Coordinates on which the integer labels will be placed. -/
def Node : ℕ → Type
  | 0 => PUnit
  | k+1 => PUnit ⊕ (Node k ⊕ Node k)

instance nodeFintype : (k : ℕ) → Fintype (Node k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k+1 => by
    letI := nodeFintype k
    exact inferInstanceAs (Fintype (PUnit ⊕ (Node k ⊕ Node k)))

instance nodeDecidableEq : (k : ℕ) → DecidableEq (Node k)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | k+1 => by
    letI := nodeDecidableEq k
    exact inferInstanceAs (DecidableEq (PUnit ⊕ (Node k ⊕ Node k)))

def coeff : (k : ℕ) → Config k → Node k → ℕ
  | 0, b, _ => bit b
  | _+1, (_,b,_), Sum.inl _ => bit b
  | k+1, (l,_,_), Sum.inr (Sum.inl i) => coeff k l i
  | k+1, (_,_,r), Sum.inr (Sum.inr i) => coeff k r i

end TreeDSS
