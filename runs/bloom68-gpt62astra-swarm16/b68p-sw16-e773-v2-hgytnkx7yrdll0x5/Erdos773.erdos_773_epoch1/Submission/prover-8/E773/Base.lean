import FormalConjecturesUtil

/-! Core normalizations for the square-trade chart. The root cutoff is a
100th power, since only a cofinal collection of cutoffs is needed. -/
noncomputable section
namespace E773
open Finset Complex

def rootN (Y : ℕ) : ℕ := Y ^ 100
def longU (Y : ℕ) : ℕ := Y ^ 99
def gapH (Y : ℕ) : ℕ := Y ^ 98

def intBox (k : ℕ) : Finset ℤ := Icc (-(k : ℤ)) (k : ℤ)
def rootBox (Y : ℕ) : Finset ℤ := (intBox (rootN Y)).erase 0
def paramBox (Y : ℕ) : Finset ℤ := intBox (2 * longU Y)
def palette (Y : ℕ) : Finset ℕ := (Icc 0 Y).filter (fun p => p.Prime ∧ Y ≤ 2*p)

abbrev Wave := ℤ → ℂ

def Supported (Y : ℕ) (w : Wave) : Prop := ∀ z ∉ rootBox Y, w z = 0
def UnitBound (w : Wave) : Prop := ∀ z, ‖w z‖ ≤ 1
def massSq (Y : ℕ) (w : Wave) : ℝ := (∑ z ∈ rootBox Y, ‖w z‖ ^ 2) / (rootN Y : ℝ)
def mean (Y : ℕ) (w : Wave) : ℂ := (∑ z ∈ rootBox Y, w z) / (rootN Y : ℂ)

def e (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
def chirp (α β : ℝ) : Wave := fun z => e (α * (z : ℝ)^2 + β * (z : ℝ))
def corr (Y : ℕ) (w : Wave) (α β : ℝ) : ℂ := mean Y (fun z => w z * chirp α β z)
def Flat (Y : ℕ) (w : Wave) (η : ℝ) : Prop := ∀ α β : ℝ, ‖corr Y w α β‖ ≤ η

def L1 (m n : ℕ) (x y : ℤ) : ℤ := m*x+n*y
def L2 (m n : ℕ) (x y : ℤ) : ℤ := m*x-n*y
def L3 (m n : ℕ) (x y : ℤ) : ℤ := n*x+m*y
def L4 (m n : ℕ) (x y : ℤ) : ℤ := n*x-m*y

def Clean (a b c d : ℤ) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
  a.natAbs ≠ b.natAbs ∧ a.natAbs ≠ c.natAbs ∧ a.natAbs ≠ d.natAbs ∧
  b.natAbs ≠ c.natAbs ∧ b.natAbs ≠ d.natAbs ∧ c.natAbs ≠ d.natAbs

instance (a b c d : ℤ) : Decidable (Clean a b c d) := by unfold Clean; infer_instance

def starTerm (a b c d : ℤ) (f g h k : Wave) : ℂ := if Clean a b c d then
  f a * g b * h c * k d else 0

def axis (Y m n : ℕ) (f g h k : Wave) : ℂ :=
  (∑ x ∈ paramBox Y, ∑ y ∈ paramBox Y, starTerm (L1 m n x y) (L2 m n x y)
    (L3 m n x y) (L4 m n x y) f g h k) / (longU Y : ℂ)^2

def tradeForm (Y : ℕ) (f g h k : Wave) : ℂ :=
  (∑ m ∈ palette Y, ∑ n ∈ (palette Y).erase m, axis Y m n f g h k) / ((palette Y).card : ℂ)^2

lemma norm_id (m n : ℕ) (x y : ℤ) :
    L1 m n x y ^ 2 + L4 m n x y ^ 2 = L2 m n x y ^ 2 + L3 m n x y ^ 2 := by
  unfold L1 L2 L3 L4; ring

end E773
