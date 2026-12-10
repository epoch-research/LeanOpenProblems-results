import FormalConjecturesUtil

/-! # Numerical budgets for deleting long cycles and clustering the residual graph

This step concerns a graph on `n` vertices with `m` edges, `m * ((n.log2 + 1)^4) ≤ n²`.
Delete cycles of length `> t = floor(n/(n.log2+1)^2)`. Then use the bounded-circumference
clustering theorem with `L = floor(n/8)`. Both the number of cycles paid for and the
surplus total bag order are `O(n/(n.log2+1)^2)`, while each bag has order at most `n/2`.
The explicit constant 144 below is harmless and there are no asymptotic parameter side conditions.
-/

namespace Erdos184.SparseScale

def d (n : ℕ) := Nat.log 2 n + 1
def t (n : ℕ) := n / (d n)^2
def L (n : ℕ) := n / 8

private theorem sq_le_four_two_pow : ∀ k : ℕ, (k+1)^2 ≤ 4 * 2^k
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k+3 => by
    have ih := sq_le_four_two_pow (k+2)
    rw [pow_succ (2:ℕ) (k+2)]
    have h : (k + 3 + 1)^2 ≤ 2 * ((k + 2 + 1)^2) := by ring_nf; omega
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h.trans (Nat.mul_le_mul_left 2 ih)

private theorem d_sq_le {n : ℕ} (hn : 0 < n) : (d n)^2 ≤ 4*n :=
  (sq_le_four_two_pow _).trans <| Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hn.ne')

private theorem d_four {n : ℕ} (hn : 32 ≤ n) : 4 ≤ d n := by
  have : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
  simp [d]; omega

/-- The cluster-size parameter is positive in the recursive case. -/
theorem L_pos {n : ℕ} (hn : 32 ≤ n) : 0 < L n := by unfold L; omega

/-- The cap `2L+t+2` from the DFS clustering certificate gives a half-size subproblem. -/
theorem cap_half {n : ℕ} (hn : 32 ≤ n) : 2 * (2 * L n + t n + 2) ≤ n := by
  have hd := d_four hn
  have ha : n / ((d n)^2) ≤ n / 16 :=
    Nat.div_le_div_left (by nlinarith : 16 ≤ (d n)^2) (by decide)
  unfold L t
  omega

/-- Number of long cycles removed in the greedy step. This version is integer-exact. -/
theorem cycles_le {n m p : ℕ} (hn : 32 ≤ n) (hm : m * (d n)^4 ≤ n^2)
    (hp : p ≤ m / (t n + 1)) : p * (d n)^2 ≤ n := by
  have hD : 0 < (d n)^2 := by unfold d; positivity
  have hcut : n < (t n+1) * (d n)^2 := by
    unfold t
    exact (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  have hPay : p * (t n+1) ≤ m := (Nat.le_div_iff_mul_le (by omega)).mp hp
  have H : p * n * (d n)^2 ≤ n^2 := calc
    _ ≤ p * ((t n+1)*(d n)^2) * (d n)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcut.le)
    _ = (p*(t n+1))*(d n)^4 := by ring
    _ ≤ m*(d n)^4 := Nat.mul_le_mul_right _ hPay
    _ ≤ n^2 := hm
  have : n*(p*(d n)^2) ≤ n*n := by simpa [pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using H
  exact (Nat.le_of_mul_le_mul_left this (by omega))

/-- Total bag orders assigned by the DFS cover. -/
theorem mass_le {n S : ℕ} (hn : 32 ≤ n) (hS : S * L n ≤ n * L n + n*(t n+2)) :
    S*(d n)^2 ≤ n*(d n)^2 + 144*n := by
  have hL := L_pos hn
  have hnL : n ≤ 16*(L n) := by unfold L; omega
  have hS' : S * L n ≤ (n + 16*(t n+2))* L n := calc
    _ ≤ n * L n + n*(t n+2) := hS
    _ ≤ n * L n + (16*L n)*(t n+2) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hnL) _
    _ = _ := by ring
  have hS'' : S ≤ n + 16*(t n+2) := Nat.le_of_mul_le_mul_right hS' hL
  have ht : t n * (d n)^2 ≤ n := Nat.div_mul_le_self n _
  have hd := d_sq_le (show 0 < n by omega)
  calc
    _ ≤ (n + 16*(t n+2))*(d n)^2 := Nat.mul_le_mul_right _ hS''
    _ ≤ _ := by nlinarith

/-- Combined arithmetical contract, convenient for the graph recurrence. -/
theorem sparse_budgets {n m p S : ℕ} (hn : 32 ≤ n) (hm : m * (d n)^4 ≤ n^2)
    (hp : p ≤ m / (t n + 1)) (hs : S * L n ≤ n * L n + n*(t n+2)) :
    2*(2*L n+t n+2) ≤ n ∧ p*(d n)^2 ≤ n ∧ S*(d n)^2 ≤ n*(d n)^2+144*n :=
  ⟨cap_half hn, cycles_le hn hm hp, mass_le hn hs⟩

/-- Real-valued version matching the scaling used in `SizeRecursion.linear_bound`. -/
theorem sparse_budgets_real {n m p S : ℕ} (c : ℝ) (hc : 144 ≤ c)
    (hn : 32 ≤ n) (hm : m * (d n)^4 ≤ n^2) (hp : p ≤ m / (t n+1))
    (hs : S * L n ≤ n*L n+n*(t n+2)) :
    (p:ℝ) ≤ c*n/((Nat.log 2 n : ℝ) + 1)^2 ∧
    (S:ℝ) ≤ n*(1 + c/((Nat.log 2 n : ℝ)+1)^2) := by
  have H : 0 < ((Nat.log 2 n : ℝ)+1)^2 := by positivity
  have hc1 : (1:ℝ) ≤ c := by linarith
  have P : (p:ℝ)*((Nat.log 2 n:ℝ)+1)^2 ≤ (n:ℝ) := by exact_mod_cast cycles_le hn hm hp
  have T : (S:ℝ)*((Nat.log 2 n:ℝ)+1)^2 ≤ (n:ℝ)*((Nat.log 2 n:ℝ)+1)^2+144*n := by
    exact_mod_cast mass_le hn hs
  constructor
  · apply (le_div_iff₀ H).2
    exact P.trans (le_mul_of_one_le_left (by positivity) hc1)
  · rw [mul_add, mul_one, ← mul_div_assoc]
    apply le_add_of_sub_left_le
    apply (le_div_iff₀ H).2
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)]

end Erdos184.SparseScale
