import FormalConjecturesUtil

/-!
# The stationary walk on a finite graph without isolated vertices

All weights are real, nonnegative finite sums. `volume G = 2 * |E(G)|`,
`pi G v = deg(v) / volume G`, and `transition G v w` is the simple random
walk kernel. No connectedness or regularity of the host is required.
-/

noncomputable section

namespace Erdos571.StationaryTree

open Finset SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The total oriented-edge mass of the host. -/
def volume : ℝ := ∑ v : V, (G.degree v : ℝ)

/-- Degree-biased stationary distribution. -/
def pi (v : V) : ℝ := (G.degree v : ℝ) / volume G

/-- The simple random walk transition. -/
def transition (v w : V) : ℝ := if G.Adj v w then (G.degree v : ℝ)⁻¹ else 0

lemma volume_eq_twice_edges : volume G = 2 * (G.edgeFinset.card : ℝ) := by
  unfold volume
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

lemma pi_eq_degree_div_twice_edges (v : V) :
    pi G v = (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
  rw [pi, volume_eq_twice_edges]

lemma volume_nonneg : 0 ≤ volume G := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma volume_pos [Nonempty V] (hG : ∀ v, 0 < G.degree v) : 0 < volume G := by
  exact Finset.sum_pos (fun v _ => by exact_mod_cast hG v) Finset.univ_nonempty

lemma pi_nonneg (v : V) : 0 ≤ pi G v := div_nonneg (Nat.cast_nonneg _) (volume_nonneg G)

lemma pi_pos [Nonempty V] (hG : ∀ v, 0 < G.degree v) (v : V) : 0 < pi G v :=
  div_pos (by exact_mod_cast hG v) (volume_pos G hG)

lemma sum_pi [Nonempty V] (hG : ∀ v, 0 < G.degree v) : ∑ v, pi G v = 1 := by
  simp only [pi, ← Finset.sum_div]
  exact div_self (ne_of_gt (volume_pos G hG))

lemma transition_nonneg (v w : V) : 0 ≤ transition G v w := by
  unfold transition
  split_ifs <;> positivity

lemma transition_of_adj {v w : V} (h : G.Adj v w) :
    transition G v w = (G.degree v : ℝ)⁻¹ := if_pos h

lemma transition_of_not_adj {v w : V} (h : ¬ G.Adj v w) :
    transition G v w = 0 := if_neg h

lemma transition_pos_iff (hG : ∀ v, 0 < G.degree v) (v w : V) :
    0 < transition G v w ↔ G.Adj v w := by
  by_cases h : G.Adj v w
  · simp [transition, h, hG v]
  · simp [transition, h]

/-- Every transition row has total mass one. -/
lemma sum_transition (hG : ∀ v, 0 < G.degree v) (v : V) :
    ∑ w, transition G v w = 1 := by
  classical
  have hdeg : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hG v))
  simp only [transition, ← Finset.sum_filter]
  rw [← G.neighborFinset_eq_filter (v := v), Finset.sum_const, G.card_neighborFinset_eq_degree]
  simpa using mul_inv_cancel₀ hdeg

/-- Every oriented host edge has the same stationary probability. -/
lemma pi_mul_transition_of_adj (hG : ∀ v, 0 < G.degree v) {v w : V}
    (h : G.Adj v w) : pi G v * transition G v w = (volume G)⁻¹ := by
  have hdeg : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hG v))
  rw [pi, transition_of_adj G h, div_eq_mul_inv]
  rw [mul_right_comm, mul_inv_cancel₀ hdeg, one_mul]

lemma pi_mul_transition (hG : ∀ v, 0 < G.degree v) (v w : V) :
    pi G v * transition G v w = if G.Adj v w then (volume G)⁻¹ else 0 := by
  by_cases h : G.Adj v w
  · simpa [h] using pi_mul_transition_of_adj G hG h
  · simp [transition, h]

/-- Detailed balance, without any regularity assumption. -/
lemma reversible (hG : ∀ v, 0 < G.degree v) (v w : V) :
    pi G v * transition G v w = pi G w * transition G w v := by
  simp only [pi_mul_transition G hG, G.adj_comm]

/-- Degree bias is stationary. -/
lemma stationary (hG : ∀ v, 0 < G.degree v) (w : V) :
    ∑ v, pi G v * transition G v w = pi G w := by
  simp_rw [reversible G hG]
  rw [← Finset.mul_sum, sum_transition G hG, mul_one]

lemma uniform_oriented_edge (hG : ∀ v, 0 < G.degree v) {v w : V}
    (h : G.Adj v w) :
    pi G v * transition G v w = (2 * (G.edgeFinset.card : ℝ))⁻¹ := by
  rw [pi_mul_transition_of_adj G hG h, volume_eq_twice_edges]

lemma transition_le_inv {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) (v w : V) : transition G v w ≤ d⁻¹ := by
  by_cases h : G.Adj v w
  · rw [transition_of_adj G h]
    exact inv_anti₀ hd (hmin v)
  · rw [transition_of_not_adj G h]
    positivity

variable [DecidableEq V]

/-- The iterated transition kernel, with the identity kernel at length zero. -/
def walkKernel : ℕ → V → V → ℝ
  | 0, v, w => if v = w then 1 else 0
  | k + 1, v, w => ∑ z, walkKernel k v z * transition G z w

@[simp] lemma walkKernel_zero (v w : V) :
    walkKernel G 0 v w = if v = w then 1 else 0 := rfl

lemma walkKernel_succ (k : ℕ) (v w : V) :
    walkKernel G (k + 1) v w = ∑ z, walkKernel G k v z * transition G z w := rfl

lemma walkKernel_nonneg (k : ℕ) (v w : V) : 0 ≤ walkKernel G k v w := by
  induction k generalizing v w with
  | zero => simp only [walkKernel_zero]; split_ifs <;> positivity
  | succ k ih => exact Finset.sum_nonneg fun z _ => mul_nonneg (ih v z) (transition_nonneg G z w)

lemma sum_walkKernel (hG : ∀ v, 0 < G.degree v) (k : ℕ) (v : V) :
    ∑ w, walkKernel G k v w = 1 := by
  classical
  induction k with
  | zero => simp [walkKernel]
  | succ k ih =>
    simp only [walkKernel_succ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_transition G hG, mul_one]
    exact ih

@[simp] lemma walkKernel_one (v w : V) : walkKernel G 1 v w = transition G v w := by
  classical
  simp [walkKernel]

/-- Positive-length walk atoms are bounded by inverse minimum degree.
There is deliberately no such assertion at length zero. -/
lemma walkKernel_le_inv (hG : ∀ v, 0 < G.degree v) {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) {k : ℕ} (hk : 1 ≤ k) (v w : V) :
    walkKernel G k v w ≤ d⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  calc
    walkKernel G (k + 1) v w
        ≤ ∑ z, walkKernel G k v z * d⁻¹ :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (transition_le_inv G hd hmin z w) (walkKernel_nonneg G k v z)
    _ = d⁻¹ := by rw [← Finset.sum_mul, sum_walkKernel G hG, one_mul]

lemma walkKernel_stationary (hG : ∀ v, 0 < G.degree v) (k : ℕ) (w : V) :
    ∑ v, pi G v * walkKernel G k v w = pi G w := by
  classical
  induction k generalizing w with
  | zero => simp [walkKernel]
  | succ k ih =>
    simp only [walkKernel_succ, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ih]
    exact stationary G hG w

omit [DecidableEq V] in
/-- The oriented-edge denominator dominates `n * d`. -/
lemma card_mul_le_volume {d : ℝ} (hmin : ∀ v, d ≤ (G.degree v : ℝ)) :
    (Fintype.card V : ℝ) * d ≤ volume G := by
  simpa [volume] using Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (f := fun _ => d) (g := fun v => (G.degree v : ℝ)) (fun v _ => hmin v)

end Erdos571.StationaryTree
