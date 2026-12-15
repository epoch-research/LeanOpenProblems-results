import Mathlib

/-! The analytic reference sequence and blocks in logarithmic coordinates. -/
namespace Erdos66
open Finset Real
noncomputable section

/-- Normalized central binomial coefficients. -/
def refSeq (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

def refZ (x : ℤ) : ℝ := refSeq x.toNat

def block (a : ℕ) : Finset ℤ := Ico ⌈exp a⌉ ⌈exp ((a:ℝ)+1)⌉

lemma mem_block {a : ℕ} {x : ℤ} : x ∈ block a ↔ exp a ≤ (x : ℝ) ∧ (x : ℝ) < exp ((a:ℝ)+1) := by
  simp [block, Int.ceil_le, Int.lt_ceil]

/-- An upper envelope for the possible targets when one of the two terms
is in block `b` and the other is in block `b` or earlier. -/
def targets (b : ℕ) : Finset ℤ := Ico ⌈exp b⌉ ⌈2 * exp ((b:ℝ)+1)⌉

lemma mem_targets {b : ℕ} {n : ℤ} : n ∈ targets b ↔
    exp b ≤ (n : ℝ) ∧ (n : ℝ) < 2 * exp ((b:ℝ)+1) := by
  simp [targets, Int.ceil_le, Int.lt_ceil]

def cells (n : ℤ) (S T : Finset ℤ) : Finset ℤ := S.filter fun x ↦ n-x ∈ T

@[simp] lemma mem_cells {n x : ℤ} {S T : Finset ℤ} :
    x ∈ cells n S T ↔ x ∈ S ∧ n-x ∈ T := by simp [cells]

/-- Both orders when the blocks are different. -/
def ords (a b : ℕ) : ℕ := if a = b then 1 else 2

def ideal (a b : ℕ) (n : ℤ) : ℝ := (ords a b : ℝ) *
  ∑ x ∈ cells n (block a) (block b), refZ x * refZ (n-x)

def actual (A : ℕ → Finset ℤ) (a b : ℕ) (n : ℤ) : ℝ :=
  (ords a b : ℝ) * (#(cells n (A a) (A b)) : ℝ)

def Fits (A : ℕ → Finset ℤ) : Prop := ∀ a, A a ⊆ block a

def BlockOK (A : ℕ → Finset ℤ) (b₀ b : ℕ) (ε : ℝ) : Prop :=
  ∀ n ∈ targets b,
    |(∑ a ∈ Icc b₀ b, actual A a b n) - b * ∑ a ∈ Icc b₀ b, ideal a b n| ≤ ε * b

end
end Erdos66
