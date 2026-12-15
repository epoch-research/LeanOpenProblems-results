import Submission.Sieve
/-! Ordered lists of prime blocks and the invariants of the descending split. -/
noncomputable section
namespace E821
open Finset Real

def blend (A P : Finset ℕ) := (A ×ˢ P).image fun z => z.1 * z.2

def chain (W : ℕ → Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | i+1 => blend (chain W i) (W i)

structure Blocks (a : Frame) where
  m : ℕ
  W : ℕ → Finset ℕ
  L : ℕ → ℕ
  B : ℕ → ℕ
  prime : ∀ j < m, ∀ p ∈ W j, p.Prime
  large : ∀ j < m, ∀ p ∈ W j, a.large p
  disj : ∀ i j : ℕ, i < j → j < m → Disjoint (W i) (W j)
  lo : ∀ j < m, ∀ p ∈ W j, L j ≤ p
  hi : ∀ j < m, ∀ p ∈ W j, p ≤ B j
  cover : ∀ i < m, B i ≤ a.K^8000 * ∏ j ∈ range i, L j

namespace Blocks
variable {a : Frame} (b : Blocks a)

structure Ready (r : ℕ) : Prop where
  count : 2^b.m ≤ a.K
  big : a.X ≤ (∏ j ∈ range b.m, b.L j)^2
  size : a.X^(r-1) ≤ (∏ j ∈ range b.m, b.L j)^r
  small : ∀ j < b.m, b.B j ^ r ≤ a.X
  room : (∏ j ∈ range b.m, b.B j)*a.U^20 ≤ a.X
  mass : 1/(a.K:ℝ) ≤ ∏ j ∈ range b.m, harm (b.W j)

def family := chain b.W b.m

structure Fresh (i : ℕ) (A : Finset ℕ) : Prop where
  good : ∀ x ∈ A, a.large x
  clear : ∀ x ∈ A, ∀ j < i, ∀ p ∈ b.W j, ¬p ∣ x

structure Scan (N i : ℕ) (A E : Finset ℕ) : Prop where
  len : i ≤ b.m
  left : b.Fresh i A
  right : b.Fresh i E
  lower : ∀ x ∈ A, N ≤ x*a.K^10000 * ∏ j ∈ range i, b.L j
  upper : ∀ x ∈ A, x*a.K^2000 ≤ N
  size : ∀ x ∈ A, ∀ y ∈ E, ∀ d ∈ chain b.W i, x*y*d*a.U^20 ≤ a.X

end Blocks
end E821
