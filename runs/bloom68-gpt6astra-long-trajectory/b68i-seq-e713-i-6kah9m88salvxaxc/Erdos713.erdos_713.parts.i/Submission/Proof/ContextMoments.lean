import Submission.Proof.ContextIncidence

/-! Ordered, diagonal-inclusive moments, with no synthetic moment assumptions. -/

open Finset
open scoped BigOperators

namespace ActualContext

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- Integer size of an actual intersection. -/
def overlap (C D : Finset V) : ℕ := (C ∩ D).card

/-- Ordered and diagonal-inclusive intersecting-context mass. -/
def Q : ℕ := ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
  if 0 < overlap C D then t J H C * t J H D else 0

/-- Positive triple defect, including context diagonals. -/
def P3 : ℕ := ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
  (overlap C D - 3) * t J H C * t J H D

/-- Negative triple defect only at nonempty intersections. -/
def N3 : ℕ := ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
  if 0 < overlap C D then (3 - overlap C D) * t J H C * t J H D else 0

/-- Actual common neighborhood, on the original vertex type. -/
def commonNeighbors (u v : V) : Finset V := J.neighborFinset u ∩ J.neighborFinset v

@[simp] theorem mem_commonNeighbors (u v x : V) :
    x ∈ commonNeighbors J u v ↔ J.Adj u x ∧ J.Adj v x := by simp [commonNeighbors]

def codeg (u v : V) : ℕ := (commonNeighbors J u v).card

/-- Nonempty intersections of the two actual local component partitions. -/
def pairParts (u v : V) : Finset (Finset V × Finset V) :=
  ((parts J H u).product (parts J H v)).filter (fun p => 0 < overlap p.1 p.2)

@[simp] theorem mem_pairParts (u v : V) (p : Finset V × Finset V) :
    p ∈ pairParts J H u v ↔ p.1 ∈ parts J H u ∧ p.2 ∈ parts J H v ∧
      0 < overlap p.1 p.2 := by simp [pairParts, and_assoc]

/-- Number of actual common-neighborhood components; proved as such below. -/
def k (u v : V) : ℕ := (pairParts J H u v).card

theorem k_eq_sum (u v : V) :
    k J H u v = ∑ C ∈ parts J H u, ∑ D ∈ parts J H v,
      if 0 < overlap C D then 1 else 0 := by
  unfold k pairParts
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]

/-- Two successive whole-context/root Fubini identities. -/
theorem sum_context_pairs_roots {A : Type*} [AddCommMonoid A]
    (f : Finset V → Finset V → V → V → A) :
    (∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
      ∑ u ∈ rootPool J H C, ∑ v ∈ rootPool J H D, f C D u v) =
    ∑ u, ∑ v, ∑ C ∈ parts J H u, ∑ D ∈ parts J H v, f C D u v := by
  calc
    _ = ∑ C ∈ contexts J H, ∑ u ∈ rootPool J H C,
        ∑ D ∈ contexts J H, ∑ v ∈ rootPool J H D, f C D u v := by
      apply Finset.sum_congr rfl
      intro C _
      rw [Finset.sum_comm]
    _ = ∑ u, ∑ C ∈ parts J H u, ∑ v, ∑ D ∈ parts J H v, f C D u v := by
      rw [sum_context_roots]
      simp_rw [sum_context_roots]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]

/-- Counting each intersection point once. -/
theorem sum_intersection_points {A : Type*} [AddCommMonoid A]
    (s t : Finset (Finset V)) (f : Finset V → Finset V → A) :
    (∑ x : V, ∑ C ∈ s, ∑ D ∈ t, if x ∈ C ∧ x ∈ D then f C D else 0) =
      ∑ C ∈ s, ∑ D ∈ t, overlap C D • f C D := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro D _
  rw [← Finset.sum_filter]
  have hf : (univ.filter fun x => x ∈ C ∧ x ∈ D) = C ∩ D := by ext; simp
  rw [hf]
  simp [overlap]

theorem degree_square_eq_overlap (h : LocallyClustered J H) :
    (∑ x, J.degree x ^ 2) = ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
      overlap C D * (t J H C * t J H D) := by
  calc
    _ = ∑ x : V, ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
        if x ∈ C ∧ x ∈ D then t J H C * t J H D else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [degree_eq_sum_indicator J H h x, pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro C _
      apply Finset.sum_congr rfl
      intro D _
      by_cases hc : x ∈ C <;> by_cases hd : x ∈ D <;> simp [hc, hd]
    _ = _ := by
      simpa [nsmul_eq_mul] using
        sum_intersection_points (contexts J H) (contexts J H) (fun C D => t J H C * t J H D)

/-- Pointwise truncated-natural balance. -/
theorem triple_balance (z w : ℕ) :
    z * w + (if 0 < z then (3 - z) * w else 0) =
      3 * (if 0 < z then w else 0) + (z - 3) * w := by
  by_cases hz : 0 < z
  · simp only [if_pos hz]
    have ht : z + (3 - z) = 3 + (z - 3) := by omega
    calc
      z * w + (3 - z) * w = (z + (3 - z)) * w := by ring
      _ = (3 + (z - 3)) * w := by rw [ht]
      _ = _ := by ring
  · have : z = 0 := by omega
    subst z
    simp

/-- Exact natural identity; no negative integer subtraction is hidden. -/
theorem moment_identity_nat (h : LocallyClustered J H) :
    (∑ x, J.degree x ^ 2) + N3 J H = 3 * Q J H + P3 J H := by
  rw [degree_square_eq_overlap J H h]
  simp only [N3, Q, P3, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro D _
  simpa only [mul_assoc, ite_mul, zero_mul] using
    triple_balance (overlap C D) (t J H C * t J H D)

/-- The same identity in the reals, with N3 on the left. -/
theorem moment_identity_real (h : LocallyClustered J H) :
    (∑ x, (J.degree x : ℝ) ^ 2) + (N3 J H : ℝ) =
      3 * (Q J H : ℝ) + (P3 J H : ℝ) := by
  exact_mod_cast moment_identity_nat J H h

/-- Signed real form of the actual moment identity. -/
theorem moment_identity_real_sub (h : LocallyClustered J H) :
    (∑ x, (J.degree x : ℝ) ^ 2) = 3 * (Q J H : ℝ) + (P3 J H : ℝ) - (N3 J H : ℝ) := by
  linarith [moment_identity_real J H h]

/-- Intersecting contexts count actual ordered root pairs, diagonals included. -/
theorem Q_eq_sum_k : Q J H = ∑ u, ∑ v, k J H u v := by
  calc
    Q J H = ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
        ∑ u ∈ rootPool J H C, ∑ v ∈ rootPool J H D,
          if 0 < overlap C D then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      apply Finset.sum_congr rfl
      intro D _
      by_cases hCD : 0 < overlap C D <;> simp [hCD, t]
    _ = _ := by
      rw [sum_context_pairs_roots]
      simp_rw [k_eq_sum]

end ActualContext
