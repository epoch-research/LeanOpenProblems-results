import Submission.Trident.ClusterDefs

/-! # Error mass of finite pencils

A leaf pair `(x,y)` occurs in exactly `w G x y` pencils. Keeping the diagonal
in this count gives the degree-square sum; separating it charges the repeated
leaves exactly once to the graph volume. All pairs here are ordered.
-/

namespace Trident.Descent
open Finset Fintype SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
/-- Sum of the squared degrees, including every vertex. -/
noncomputable def degreeSqSum : ℕ := ∑ l : V, (G.degree l) ^ 2

open scoped Classical in
/-- Shortfall of the common-neighbor counts from `k` on ordered distinct pairs. -/
noncomputable def codegDeficit (k : ℕ) : ℕ :=
  ∑ x : V, ∑ y ∈ univ.erase x, (k - w G x y)

open scoped Classical in
theorem vol_eq_twice_card_edges : vol G = 2 * G.edgeFinset.card :=
  G.sum_degrees_eq_twice_card_edges

open scoped Classical in
@[simp] theorem w_self (x : V) : w G x x = G.degree x := by
  simp [w, cn, SimpleGraph.degree, G.neighborFinset_eq_filter]

open scoped Classical in
/-- Count weighted pairs of leaves by center, or by their two endpoints. -/
theorem sum_neighbor_pairs_eq_sum_w_mul (f : V → V → ℕ) :
    (∑ l : V, ∑ x ∈ G.neighborFinset l, ∑ y ∈ G.neighborFinset l, f x y) =
      ∑ x : V, ∑ y : V, w G x y * f x y := by
  calc
    _ = ∑ l : V, ∑ x : V, ∑ y : V, if G.Adj x l ∧ G.Adj y l then f x y else 0 := by
      refine sum_congr rfl fun l _ => ?_
      simp_rw [G.neighborFinset_eq_filter, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : G.Adj x l <;> simp [G.adj_comm l, hx]
    _ = ∑ x : V, ∑ y : V, ∑ l : V, if G.Adj x l ∧ G.Adj y l then f x y else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, w, cn]

/-- The second degree moment counts common neighbors, including self pairs. -/
theorem degreeSqSum_eq_sum_w : degreeSqSum G = ∑ x : V, ∑ y : V, w G x y := by
  simpa [degreeSqSum, pow_two] using sum_neighbor_pairs_eq_sum_w_mul G (fun _ _ => 1)

open scoped Classical in
private theorem sum_pairs_eq_diag_add (f : V → V → ℕ) :
    (∑ x : V, ∑ y : V, f x y) = (∑ x : V, f x x) + ∑ x : V, ∑ y ∈ univ.erase x, f x y := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => (add_sum_erase univ (f x) (mem_univ x)).symm

open scoped Classical in
theorem degreeSqSum_eq_vol_add_offdiag :
    degreeSqSum G = vol G + ∑ x : V, ∑ y ∈ univ.erase x, w G x y := by
  rw [degreeSqSum_eq_sum_w, sum_pairs_eq_diag_add]
  simp only [w_self, vol]

open scoped Classical in
theorem excess_eq_sum_erase (k : ℕ) :
    excess k G = ∑ x : V, ∑ y ∈ univ.erase x, (w G x y - k) := by
  simp only [excess, ← filter_ne univ, sum_filter, ite_not]

/-- Exact balance of the two truncated deviations on the `n*(n-1)` distinct pairs. -/
theorem degreeSqSum_sub_vol_add_deficit (k : ℕ) :
    degreeSqSum G - vol G + codegDeficit G k =
      k * Fintype.card V * (Fintype.card V - 1) + excess k G := by
  classical
  have hc : (∑ x : V, ∑ _y ∈ univ.erase x, k) = k * Fintype.card V * (Fintype.card V - 1) := by
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_erase_of_mem (mem_univ _), card_univ]
    ring
  rw [degreeSqSum_eq_vol_add_offdiag, Nat.add_sub_cancel_left, codegDeficit,
    ← hc, excess_eq_sum_erase]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by omega

open scoped Classical in
/-- Exact total bad mass: diagonal volume plus the weights of the incorrect distinct pairs. -/
theorem sum_badN_eq (k : ℕ) :
    (∑ l : V, badN G k l) = vol G +
      ∑ x : V, ∑ y ∈ univ.erase x with w G x y ≠ k, w G x y := by
  unfold badN
  rw [sum_neighbor_pairs_eq_sum_w_mul, sum_pairs_eq_diag_add]
  simp only [true_or, eq_self, if_true, mul_one, w_self, vol, sum_filter]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
  have hxy : x ≠ y := (ne_of_mem_erase hy).symm
  simp [hxy, mul_ite]

private theorem wrong_weight_le (u k : ℕ) :
    (if u ≠ k then u else 0) ≤ k * (k - u) + (k + 1) * (u - k) := by
  rcases lt_trichotomy u k with h | rfl | h
  · have hm := Nat.mul_le_mul_left k (show 1 ≤ k - u by omega)
    simp only [if_pos h.ne, Nat.sub_eq_zero_of_le h.le, mul_zero, add_zero]
    omega
  · simp
  · have hm := Nat.mul_le_mul_left k (show 1 ≤ u - k by omega)
    simp only [if_pos h.ne', Nat.sub_eq_zero_of_le h.le, mul_zero, zero_add, add_mul, one_mul]
    omega

/-- An incorrect low pair is charged to its deficit, a high pair to its excess. -/
theorem sum_badN_le_deficit_excess (k : ℕ) :
    (∑ l : V, badN G k l) ≤ vol G + k * codegDeficit G k + (k + 1) * excess k G := by
  rw [sum_badN_eq, Nat.add_assoc]
  apply Nat.add_le_add_left
  rw [codegDeficit, excess_eq_sum_erase]
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => wrong_weight_le (w G x y) k

/-- The balance identity in additive form, without truncated subtraction of volume. -/
theorem degreeSqSum_add_deficit (k : ℕ) :
    degreeSqSum G + codegDeficit G k =
      vol G + k * Fintype.card V * (Fintype.card V - 1) + excess k G := by
  have hss := degreeSqSum_eq_vol_add_offdiag G
  have hb := degreeSqSum_sub_vol_add_deficit G k
  omega

/-- Linear bad-mass estimate retaining the exact number of ordered distinct pairs. -/
theorem sum_badN_linear_offdiag (k : ℕ) :
    (∑ l : V, badN G k l) + k * degreeSqSum G ≤
      (k + 1) * vol G + k ^ 2 * Fintype.card V * (Fintype.card V - 1) +
        (2 * k + 1) * excess k G := by
  calc
    _ ≤ (vol G + k * codegDeficit G k + (k + 1) * excess k G) + k * degreeSqSum G :=
      Nat.add_le_add_right (sum_badN_le_deficit_excess G k) _
    _ = vol G + k * (degreeSqSum G + codegDeficit G k) + (k + 1) * excess k G := by ring
    _ = _ := by rw [degreeSqSum_add_deficit]; ring

/-- Ambient-square version of the linear estimate. -/
theorem sum_badN_linear (k : ℕ) :
    (∑ l : V, badN G k l) + k * degreeSqSum G ≤
      (k + 1) * vol G + k ^ 2 * (Fintype.card V) ^ 2 + (2 * k + 1) * excess k G := by
  rw [pow_two (Fintype.card V), ← Nat.mul_assoc (k ^ 2)]
  exact (sum_badN_linear_offdiag G k).trans <| Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _) _

/-- Use a given additive error `δ` in the degree-square lower bound. -/
theorem sum_badN_le_of_degreeSqSum (k : ℕ) {δ : ℕ}
    (hss : k * (Fintype.card V) ^ 2 ≤ degreeSqSum G + δ) :
    (∑ l : V, badN G k l) ≤ (k + 1) * vol G + k * δ + (2 * k + 1) * excess k G := by
  have hb := sum_badN_linear G k
  have hm : k ^ 2 * (Fintype.card V) ^ 2 ≤ k * degreeSqSum G + k * δ := by
    simpa only [pow_two k, mul_assoc, mul_add] using Nat.mul_le_mul_left k hss
  omega

open scoped Classical in
/-- With a degree cap, the vertexwise truncated deficits account exactly for missing volume. -/
theorem sum_degree_deficit_add_vol {D : ℕ} (hd : ∀ l : V, G.degree l ≤ D) :
    (∑ l : V, (D - G.degree l)) + vol G = D * Fintype.card V := by
  rw [vol, ← sum_add_distrib]
  simp_rw [Nat.sub_add_cancel (hd _)]
  simp [mul_comm]

open scoped Classical in
theorem sum_degree_deficit_le {D δ : ℕ} (hd : ∀ l : V, G.degree l ≤ D)
    (hv : D * Fintype.card V ≤ vol G + δ) : (∑ l : V, (D - G.degree l)) ≤ δ := by
  have h := sum_degree_deficit_add_vol G hd
  omega

end Trident.Descent
