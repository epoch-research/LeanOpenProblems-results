import Submission.FrameStage713
import Submission.StabDefs713

/-!
# Bad-pair mass from holes and a maximum degree bound

All pair sums here are over ordered pairs, including the diagonal. Counting
length-two walks by their middle vertex bounds their total by `n * m^2`.
-/

namespace Erdos713.Stage

open Finset SimpleGraph FrameInter
open scoped Classical

variable {V : Type*} [Fintype V]

private theorem codeg_as_ncard (G : SimpleGraph V) (x y : V) :
    Stab.codeg G x y = ((G.commonNeighbors x y).ncard : ℝ) := by
  simp only [Stab.codeg, Stab.N, ← Set.ncard_coe_finset, coe_inter, coe_neighborFinset,
    commonNeighbors]

private theorem d_le (G : SimpleGraph V) {m : ℕ} (D : ∀ v, (G.neighborSet v).ncard ≤ m)
    (v : V) : Stab.d G v ≤ (m : ℝ) := by
  have h := D v
  rw [← G.coe_neighborFinset v, Set.ncard_coe_finset] at h
  exact_mod_cast h

/-- Double count triples `(x,z,y)` with `x,y ∈ N(z)`; `x=y` is allowed. -/
private theorem sum_codeg_eq (G : SimpleGraph V) :
    (∑ p : V × V, Stab.codeg G p.1 p.2) = ∑ z, (Stab.d G z)^2 := by
  have hxy (x y : V) : Stab.codeg G x y =
      ∑ z, if G.Adj z x ∧ G.Adj z y then (1 : ℝ) else 0 := by
    rw [sum_boole]
    have hs : (univ.filter fun z => G.Adj z x ∧ G.Adj z y) = Stab.N G x ∩ Stab.N G y := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_inter, Stab.N, mem_neighborFinset]
      exact and_congr (G.adj_comm z x) (G.adj_comm z y)
    rw [hs]
  simp_rw [hxy]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_boole]
  have hz : (univ.filter fun p : V × V => G.Adj z p.1 ∧ G.Adj z p.2) =
      Stab.N G z ×ˢ Stab.N G z := by ext p; simp [Stab.N]
  rw [hz, card_product, Nat.cast_mul, sq]

private theorem sum_codeg_le (G : SimpleGraph V) {m : ℕ} (D : ∀ v, (G.neighborSet v).ncard ≤ m) :
    (∑ p : V × V, Stab.codeg G p.1 p.2) ≤ (Fintype.card V : ℝ) * (m : ℝ)^2 := by
  rw [sum_codeg_eq]
  calc
    _ ≤ ∑ _ : V, (m : ℝ)^2 := sum_le_sum fun v _ =>
      (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (d_le G D v)
    _ = _ := by simp

private theorem sum_holes (G : SimpleGraph V) :
    (∑ p : V × V, if Stab.codeg G p.1 p.2 < 1 then (1 : ℝ) else 0) =
      Stab.smallPairs G 1 := sum_boole _ _

private theorem sum_diag :
    (∑ p : V × V, if p.1 = p.2 then (1 : ℝ) else 0) = Fintype.card V := by
  rw [Fintype.sum_prod_type]
  simp

private theorem sum_adj_le (G : SimpleGraph V) {m : ℕ} (D : ∀ v, (G.neighborSet v).ncard ≤ m) :
    (∑ p : V × V, if G.Adj p.1 p.2 then (1 : ℝ) else 0) ≤ (Fintype.card V : ℝ) * m := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ v, Stab.d G v := by
      apply sum_congr rfl
      intro v _
      rw [sum_boole]
      have hv : univ.filter (G.Adj v) = Stab.N G v := by ext x; simp [Stab.N]
      rw [hv]
    _ ≤ ∑ _ : V, (m : ℝ) := sum_le_sum fun v _ => d_le G D v
    _ = _ := by simp

/-- A hole costs one; a pair of codegree `c ≥ 2` costs at most `3*(c-1)`.
At codegree one only the diagonal and ordered edges can cost anything. Adding
three on the left allows one inequality without any truncated subtraction. -/
private theorem weight_charge (G : SimpleGraph V) (x y : V) :
    ((if good G x y then 0 else 1 + (G.commonNeighbors x y).ncard : ℕ) : ℝ) + 3 ≤
      4 * (if Stab.codeg G x y < 1 then 1 else 0) + 3 * Stab.codeg G x y +
        2 * ((if x = y then 1 else 0) + (if G.Adj x y then 1 else 0)) := by
  rw [codeg_as_ncard]
  unfold good uc
  split_ifs <;> norm_cast at * <;> try omega
  have hc : (G.commonNeighbors x y).ncard ≠ 1 := fun h =>
    ‹¬(x ≠ y ∧ ¬G.Adj x y ∧ (G.commonNeighbors x y).ncard = 1)› ⟨by assumption, by assumption, h⟩
  omega

/-- Weighted mass of all failed `good` pairs, in terms of the number of holes
and the maximum degree. The subtraction on the right is in `ℝ`. -/
theorem mass_bound (G : SimpleGraph V) (m : ℕ) (D : ∀ v, (G.neighborSet v).ncard ≤ m) :
    (mass G : ℝ) ≤ 4 * Stab.smallPairs G 1 +
      3 * ((Fintype.card V : ℝ) * (m : ℝ)^2 - (Fintype.card V : ℝ)^2) +
      2 * (Fintype.card V : ℝ) * ((m : ℝ) + 1) := by
  have h := sum_le_sum (s := (univ : Finset (V × V))) fun p _ => weight_charge G p.1 p.2
  rw [mass, Nat.cast_sum]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, sum_holes, sum_diag] at h
  linarith only [h, sum_codeg_le G D, sum_adj_le G D]

/-- Every ordered pair is a hole or contributes at least one two-edge walk. -/
theorem holes_lower (G : SimpleGraph V) {m : ℕ} (D : ∀ v, (G.neighborSet v).ncard ≤ m) :
    (Fintype.card V : ℝ)^2 ≤ Stab.smallPairs G 1 + (Fintype.card V : ℝ) * (m : ℝ)^2 := by
  have hp (p : V × V) : (1 : ℝ) ≤
      (if Stab.codeg G p.1 p.2 < 1 then 1 else 0) + Stab.codeg G p.1 p.2 := by
    split_ifs with h
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · simpa using le_of_not_gt h
  have h := sum_le_sum (s := univ) fun p _ => hp p
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul,
    Nat.cast_mul, mul_one, sum_holes] at h
  linarith only [h, sum_codeg_le G D]

end Erdos713.Stage
