import Mathlib

namespace ErdosTree

/-- Values on the complete binary tree of height `h`, in root/left/right order. -/
abbrev Tree : ℕ → Type → Type
  | 0, α => α
  | h + 1, α => α × Tree h α × Tree h α

instance treeDecidableEq (h : ℕ) (α : Type) [DecidableEq α] : DecidableEq (Tree h α) := by
  induction h with
  | zero => exact inferInstanceAs (DecidableEq α)
  | succ h ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (α × Tree h α × Tree h α))

instance treeFintype (h : ℕ) (α : Type) [Fintype α] : Fintype (Tree h α) := by
  induction h with
  | zero => exact inferInstanceAs (Fintype α)
  | succ h ih =>
    letI := ih
    exact inferInstanceAs (Fintype (α × Tree h α × Tree h α))

namespace Tree

variable {α β : Type}

def root : {h : ℕ} → Tree h α → α
  | 0, x => x
  | _ + 1, x => x.1

def map (f : α → β) : {h : ℕ} → Tree h α → Tree h β
  | 0, x => f x
  | _ + 1, x => (f x.1, map f x.2.1, map f x.2.2)

def All (p : α → Prop) : {h : ℕ} → Tree h α → Prop
  | 0, x => p x
  | _ + 1, x => p x.1 ∧ All p x.2.1 ∧ All p x.2.2

def Rel (p : α → β → Prop) : {h : ℕ} → Tree h α → Tree h β → Prop
  | 0, x, y => p x y
  | _ + 1, x, y => p x.1 y.1 ∧ Rel p x.2.1 y.2.1 ∧ Rel p x.2.2 y.2.2

def flatten : {h : ℕ} → Tree h α → List α
  | 0, x => [x]
  | _ + 1, x => x.1 :: (flatten x.2.1 ++ flatten x.2.2)

def total : {h : ℕ} → Tree h Bool → ℤ
  | 0, x => if x then 1 else 0
  | _ + 1, x => (if x.1 then 1 else 0) + total x.2.1 + total x.2.2

def sum : {h : ℕ} → Tree h ℤ → Tree h Bool → ℤ
  | 0, w, x => if x then w else 0
  | _ + 1, w, x => (if x.1 then w.1 else 0) + sum w.2.1 x.2.1 + sum w.2.2 x.2.2

def coeffSum : {h : ℕ} → Tree h ℤ → Tree h ℕ → ℤ
  | 0, w, x => x * w
  | _ + 1, w, x => x.1 * w.1 + coeffSum w.2.1 x.2.1 + coeffSum w.2.2 x.2.2

def Averaging : {h : ℕ} → Tree h ℤ → Prop
  | 0, _ => True
  | _ + 1, w => root w.2.1 + root w.2.2 = 2 * w.1 ∧
      Averaging w.2.1 ∧ Averaging w.2.2

@[simp] theorem root_map {h : ℕ} (f : α → β) (w : Tree h α) :
    root (map f w) = f (root w) := by
  cases h <;> rfl

@[simp] theorem map_map {γ : Type} {h : ℕ} (f : α → β) (g : β → γ)
    (w : Tree h α) : map g (map f w) = map (g ∘ f) w := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rcases w with ⟨a, l, r⟩
    simp only [map, ih]
    rfl

@[simp] theorem all_map {h : ℕ} (p : β → Prop) (f : α → β) (w : Tree h α) :
    All p (map f w) ↔ All (fun x => p (f x)) w := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rcases w with ⟨a, l, r⟩
    simp only [map, All, ih]

 theorem all_root {h : ℕ} {p : α → Prop} {w : Tree h α} (hw : All p w) :
    p (root w) := by
  cases h with
  | zero => exact hw
  | succ h => exact hw.1

 theorem all_mono {h : ℕ} {p q : α → Prop} {w : Tree h α}
    (hw : All p w) (hpq : ∀ x, p x → q x) : All q w := by
  induction h with
  | zero => exact hpq w hw
  | succ h ih => exact ⟨hpq w.1 hw.1, ih hw.2.1, ih hw.2.2⟩

 theorem averaging_affine {h : ℕ} {w : Tree h ℤ} (hw : Averaging w) (a b : ℤ) :
    Averaging (map (fun x => a * x + b) w) := by
  induction h with
  | zero => trivial
  | succ h ih =>
    refine ⟨?_, ih hw.2.1, ih hw.2.2⟩
    simp only [map, root_map]
    have hh := congrArg (fun z : ℤ => a * z) hw.1
    nlinarith [hh]

@[simp] theorem sum_map_mul {h : ℕ} (w : Tree h ℤ) (x : Tree h Bool) (a : ℤ) :
    sum (map (a * ·) w) x = a * sum w x := by
  induction h with
  | zero => cases x <;> simp [sum, map]
  | succ h ih =>
    rcases w with ⟨w, l, r⟩
    rcases x with ⟨x, xl, xr⟩
    cases x <;> simp [sum, map, ih, mul_add]

@[simp] theorem sum_affine {h : ℕ} (w : Tree h ℤ) (x : Tree h Bool) (a b : ℤ) :
    sum (map (fun v => a * v + b) w) x = a * sum w x + b * total x := by
  induction h with
  | zero => cases x <;> simp [sum, map, total]
  | succ h ih =>
    rcases w with ⟨w, l, r⟩
    rcases x with ⟨x, xl, xr⟩
    cases x <;> simp only [sum, map, total, Bool.false_eq_true, if_false, if_true, ih] <;> ring

end Tree

/-- Number of nodes. -/
def nodes : ℕ → ℕ
  | 0 => 1
  | h + 1 => 1 + 2 * nodes h

/-- Number of binary assignments. -/
def mass (h : ℕ) : ℕ := 2 ^ nodes h

/-- Number of contrast signatures. -/
def codeSize : ℕ → ℕ
  | 0 => 1
  | h + 1 => codeSize h * (2 * mass h - codeSize h)

@[simp] theorem nodes_zero : nodes 0 = 1 := rfl
@[simp] theorem nodes_succ (h : ℕ) : nodes (h+1) = 1 + 2 * nodes h := rfl
@[simp] theorem mass_zero : mass 0 = 2 := rfl
@[simp] theorem codeSize_zero : codeSize 0 = 1 := rfl
 theorem codeSize_succ (h : ℕ) :
    codeSize (h+1) = codeSize h * (2 * mass h - codeSize h) := rfl

 theorem nodes_add_one (h : ℕ) : nodes h + 1 = 2 ^ (h + 1) := by
  induction h with
  | zero => norm_num [nodes]
  | succ h ih => rw [nodes_succ, pow_succ]; omega

 theorem mass_succ (h : ℕ) : mass (h+1) = 2 * mass h ^ 2 := by
  change 2 ^ (1 + 2 * nodes h) = 2 * (2 ^ nodes h) ^ 2
  rw [pow_add, mul_comm 2 (nodes h), pow_mul]
  norm_num

 theorem card_bits (h : ℕ) : Fintype.card (Tree h Bool) = mass h := by
  induction h with
  | zero => exact Fintype.card_bool
  | succ h ih =>
    change Fintype.card (Bool × Tree h Bool × Tree h Bool) = _
    simp only [Fintype.card_prod, Fintype.card_bool, ih, mass_succ]
    ring

 theorem flatten_length {α : Type} {h : ℕ} (w : Tree h α) :
    w.flatten.length = nodes h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [Tree.flatten, nodes, ih]; omega

/-- The positive auxiliary averaging tree. -/
def auxiliary : (h : ℕ) → Tree h ℤ
  | 0 => 1
  | h + 1 =>
    ((codeSize (h+1) : ℤ),
     Tree.map (2 * ((mass h : ℤ) - codeSize h) * ·) (auxiliary h),
     Tree.map (2 * (mass h : ℤ) * ·) (auxiliary h))

@[simp] theorem auxiliary_root (h : ℕ) : (auxiliary h).root = (codeSize h : ℤ) := by
  cases h <;> rfl

/-- Contrast vectors, one integer at every internal vertex. -/
def Signature : ℕ → Type
  | 0 => Unit
  | h + 1 => ℤ × Signature h × Signature h

instance signatureDecidableEq (h : ℕ) : DecidableEq (Signature h) := by
  induction h with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ h ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (ℤ × Signature h × Signature h))

def signature : {h : ℕ} → Tree h Bool → Signature h
  | 0, _ => ()
  | _ + 1, x => (x.2.1.total - x.2.2.total, signature x.2.1, signature x.2.2)

def signatures (h : ℕ) : Finset (Signature h) := Finset.univ.image (signature (h := h))

end ErdosTree
