import FormalConjecturesUtil

/-! # Finite graph shapes and paths for the rational Turán exponent construction -/

namespace TuranReal
open Finset Fintype SimpleGraph
open scoped Classical

/-- A finite graph presented by its oriented, bicolored incidence diagram. -/
structure Shape where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  src : E → V
  dst : E → V
  side : V → Bool
  src_side : ∀ e, side (src e) = false
  dst_side : ∀ e, side (dst e) = true
attribute [instance] Shape.fv Shape.fe

variable (F : Shape)

def Occurs {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : F.V ↪ V, ∀ e, G.Adj (f (F.src e)) (f (F.dst e))

def Coherent : Prop := ∀ c : F.V → Bool, (∀ e, c (F.src e) ≠ c (F.dst e)) →
  (∀ v, c v = F.side v) ∨ (∀ v, c v = !(F.side v))

def Upper (x : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    C * (Fintype.card V : ℝ) ^ (1+x) < (G.edgeFinset.card : ℝ) → Occurs F G

abbrev PoleV (h : ℕ) := Bool ⊕ (F.V ⊕ (F.E × Fin h))
/-- `h` counts the interior vertices of each substituted path. -/
def thread (h : ℕ) (e : F.E) (i : ℕ) : PoleV F h :=
  if i = 0 then .inr (.inl (F.src e)) else
  if hi : i-1 < h then .inr (.inr (e,⟨i-1,hi⟩)) else .inr (.inl (F.dst e))

def Routes (h : ℕ) {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : PoleV F h ↪ V, (∀ v, G.Adj (f (.inl (F.side v))) (f (.inr (.inl v)))) ∧
    ∀ e i, i ≤ h → G.Adj (f (thread F h e i)) (f (thread F h e (i+1)))

abbrev Vec (V : Type) (j : ℕ) := Fin (j+1) → V
namespace Vec
variable {V : Type} {j : ℕ}
def atN (p : Vec V j) (i : ℕ) : V := p (Fin.ofNat (j+1) i)
def seg (s m : ℕ) (p : Vec V j) : Vec V m := fun i => atN p (s+i.val)
def Walk (G : SimpleGraph V) (p : Vec V j) : Prop := ∀ i<j, G.Adj (atN p i) (atN p (i+1))
@[simp] theorem atN_val (p : Vec V j) (i : Fin (j+1)) : atN p i.val = p i := by
  unfold atN; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
@[simp] theorem atN_seg (p : Vec V j) (s m i : ℕ) (hi : i ≤ m) :
    atN (seg s m p) i = atN p (s+i) := by
  simp only [atN, seg, Fin.val_ofNat, Nat.mod_eq_of_lt (show i < m+1 by omega)]
@[simp] theorem seg_zero_full (p : Vec V j) : seg 0 j p = p := by ext i; simp [seg]
end Vec
open Vec
variable {V : Type} {j : ℕ}

def Partite (A : Finset (Vec V j)) : Prop := ∀ p ∈ A, ∀ q ∈ A, ∀ i l : Fin (j+1),
    i ≠ l → p i ≠ q l

noncomputable def fiber (A : Finset (Vec V j)) (x y : V) : Finset (Vec V j) :=
  A.filter fun p => atN p 0 = x ∧ atN p j = y

def Bounded (A : Finset (Vec V j)) (s m L : ℕ) : Prop :=
  ∀ x y, (fiber (A.image (seg s m)) x y).card ≤ L

end TuranReal
