import Submission.E773.RichBranch32
import Submission.E773.BranchCap32
import Submission.E773.CRTTriangle6
import Submission.E773.WQuadrature13

/-! # Inputs for rich-branch pruning on one frequency grid

The branch variable in all three slots is the same `j < P * (d*u*v)`. The
smaller grids are used only to estimate the count and the two truncated sums.
All sums use counting measure (in particular, there is no factor of `P`).
-/

namespace E773.PacketRow32
noncomputable section
open Finset
open Alias13 (gridPt lowSq)

/-- The common grid cardinality. The three slot periods are `P*(u*v)`, `P*(d*v)`, `P*(d*u)`. -/
abbrev rowLen (P d u v : ℕ) : ℕ := P * (d * u * v)

/-- Positive-frequency branch of a circle amplitude on the common grid. -/
abbrev branch (L c : ℕ) (A : T → ℝ) (j : ℕ) : ℝ := A ((c : ℤ) • gridPt L j)

/-- Full packet square mass, using precisely the samples in `Alias13.lowSq`. -/
def sqFull (P m : ℕ) (A : T → ℝ) (b : ℕ) : ℝ :=
  ∑ s ∈ range m, A (gridPt (P * m) (b + P * s)) ^ 2

/-- Packet norms can be squared without assuming positivity of the amplitude. -/
@[simp] theorem sq_sqrt_sqFull (P m : ℕ) (A : T → ℝ) (b : ℕ) :
    (√(sqFull P m A b)) ^ 2 = sqFull P m A b :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

@[simp] theorem sq_sqrt_lowSq (P m : ℕ) (A : T → ℝ) (τ : ℝ) (b : ℕ) :
    (√(lowSq P m A τ b)) ^ 2 = lowSq P m A τ b := by
  apply Real.sq_sqrt
  exact sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

@[simp] theorem pow_four_sqrt_lowSq (P m : ℕ) (A : T → ℝ) (τ : ℝ) (b : ℕ) :
    (√(lowSq P m A τ b)) ^ 4 = lowSq P m A τ b ^ 2 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, sq_sqrt_lowSq]

/-- The packet masses partition a *single* period, not the repeated grid of row branches. -/
theorem sum_sqFull (P m : ℕ) (A : T → ℝ) :
    (∑ b ∈ range P, sqFull P m A b) = ∑ j ∈ range (P * m), A (gridPt (P * m) j) ^ 2 :=
  (CRTTriangle6.sum_split P m (fun j => A (gridPt (P * m) j) ^ 2)).symm

/-- Direct specialization to the unnormalized `W` energy used in the row moments. -/
theorem sum_sqFull_W {N P m : ℕ} (hL : 2 * N < P * m) (z : RF) (k : ℤ) :
    (∑ b ∈ range P, sqFull P m (fun x => ‖W N z k x‖) b) =
      ((P * m : ℕ) : ℝ) / N * l2sq N (fun n => z (n + k) * z n) :=
  (sum_sqFull P m _).trans (Alias13.sum_grid_W_sq hL z k)

/-- The Euclidean remainder selects the correct point of the smaller circle grid. -/
theorem branch_mod {L c q : ℕ} (hc : 0 < c) (hq : 0 < q) (hL : L = c * q)
    (A : T → ℝ) (j : ℕ) : branch L c A j = A (gridPt q (j % q)) :=
  congrArg A (CRTTriangle6.gridPoint_stride hc hq hL j)

section Row
variable {P d u v : ℕ}
local notation "ℓ" => rowLen P d u v
local notation "m₁" => u * v
local notation "m₂" => d * v
local notation "m₃" => d * u

/-- In the Rich32 notation, the two-heavy test is the CRT two-residue test on
one single period per slot. No coprimality with `P` or `v` is needed here. -/
theorem firstTwo_card_le (hP : 0 < P) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (hdu : d.Coprime u) (A B : T → ℝ) {τ E : ℝ} (hτ : 0 < τ)
    (hA : (∑ j ∈ range (P * m₁), A (gridPt (P * m₁) j) ^ 2) ≤ E)
    (hB : (∑ j ∈ range (P * m₂), B (gridPt (P * m₂) j) ^ 2) ≤ E) :
    ((Rich32.firstTwo (range ℓ) (branch ℓ d A) (branch ℓ u B) τ).card : ℝ) ≤ E ^ 2 / τ ^ 4 := by
  have h₁ := branch_mod (L := ℓ) hd (Nat.mul_pos hP (Nat.mul_pos hu hv))
    (by dsimp [rowLen]; ac_rfl) A
  have h₂ := branch_mod (L := ℓ) hu (Nat.mul_pos hP (Nat.mul_pos hd hv))
    (by dsimp [rowLen]; ac_rfl) B
  simpa only [Branch32.heavyBranches, Branch32.jointHeavy, Rich32.firstTwo, h₁, h₂] using
    Branch32.heavyBranches_card_le_sq_div (F := fun j => A (gridPt (P * m₁) j))
      (G := fun j => B (gridPt (P * m₂) j)) hP hd hu hv hdu hτ hA hB

/-- `hs₁` for `Rich32.count_of_moments`: only the first slot is masked. -/
theorem low_first_le (hP : 0 < P) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (hdu : d.Coprime u) (hdv : d.Coprime v) (huv : u.Coprime v) (A B C : T → ℝ) (τ : ℝ) :
    (∑ j ∈ Rich32.low (range ℓ) (branch ℓ d A) τ,
      branch ℓ d A j * branch ℓ u B j * branch ℓ v C j) ≤ ∑ b ∈ range P,
      √(lowSq P m₁ A τ b) * √(sqFull P m₂ B b) * √(sqFull P m₃ C b) := by
  have ht := CRTTriangle6.grid_triangle_filter hP hd hu hv hdu hdv huv A B C
    (fun t => A t < τ) (fun _ => True) (fun _ => True)
  simp only [and_true, ite_true, CRTTriangle6.gridPacketL2, CRTTriangle6.packetL2,
    ite_pow, zero_pow (by decide : 2 ≠ 0)] at ht
  unfold Rich32.low sqFull Alias13.lowSq
  exact ht

/-- `hs₂` for `Rich32.count_of_moments`: the second slot is masked, with the product
still in the same order as on the unfiltered row. -/
theorem low_second_le (hP : 0 < P) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (hdu : d.Coprime u) (hdv : d.Coprime v) (huv : u.Coprime v) (A B C : T → ℝ) (τ : ℝ) :
    (∑ j ∈ Rich32.low (range ℓ) (branch ℓ u B) τ,
      branch ℓ d A j * branch ℓ u B j * branch ℓ v C j) ≤ ∑ b ∈ range P,
      √(sqFull P m₁ A b) * √(lowSq P m₂ B τ b) * √(sqFull P m₃ C b) := by
  have ht := CRTTriangle6.grid_triangle_filter hP hd hu hv hdu hdv huv A B C
    (fun _ => True) (fun t => B t < τ) (fun _ => True)
  simp only [true_and, and_true, ite_true, CRTTriangle6.gridPacketL2, CRTTriangle6.packetL2,
    ite_pow, zero_pow (by decide : 2 ≠ 0)] at ht
  unfold Rich32.low sqFull Alias13.lowSq
  exact ht

end Row
end
end E773.PacketRow32
