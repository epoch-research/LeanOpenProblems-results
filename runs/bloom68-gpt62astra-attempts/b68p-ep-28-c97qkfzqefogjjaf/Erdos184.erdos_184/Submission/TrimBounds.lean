import Submission.Stages

/-! # The uniform cutoff for trimming

The total number of ends is twice the number of rods, so marking vertices
of load greater than `n^0.55` leaves at most `n^0.47` marked vertices. All
asymptotic estimates here are scalar: none involve the vertex type.
-/

namespace EG.Route.Trimming

open Filter

/-- A logarithmic factor, with its ceiling and all fixed path-count
constants included, fits in the spare `0.02` of exponent. -/
theorem eventually_clog : ∀ᶠ n : ℕ in atTop,
    8 * (Nat.clog 2 (2*n) : ℝ) ≤ (n : ℝ)^(0.02 : ℝ) := by
  let k : ℝ := 100 / Real.log 2
  filter_upwards [eventually_ge_atTop 1, Classes.eventually_mul_rpow_le (8*(2+k))
    (show (0.01 : ℝ) < 0.02 by norm_num)] with n hn hgap
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hceil : (Nat.clog 2 (2*n) : ℝ) ≤ 2 + Real.logb 2 n := by
    rw [← Real.natCeil_logb_natCast]
    push_cast
    calc
      _ ≤ Real.logb 2 (2*(n : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (Real.logb_nonneg hbase (by linarith))).le
      _ = _ := by rw [Real.logb_mul (by norm_num) hp.ne', Real.logb_self_eq_one hbase]; ring
  have hl : Real.logb 2 (n : ℝ) ≤ k * (n : ℝ)^(0.01 : ℝ) := by
    calc
      _ ≤ ((n : ℝ)^(0.01 : ℝ)/0.01) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_rpow_div hp.le (by norm_num)) (Real.log_pos hbase).le
      _ = _ := by dsimp [k]; ring
  have hone := Real.one_le_rpow hn1 (show (0 : ℝ) ≤ 0.01 by norm_num)
  exact le_trans (by linarith only [hceil, hl, hone] :
    8 * (Nat.clog 2 (2*n) : ℝ) ≤ 8*(2+k)*(n : ℝ)^(0.01 : ℝ)) hgap

variable {V : Type*}

theorem terminals_length (bs : Jobs V) : (terminals bs).length = 2 * bs.flatten.length := by
  have batch (b : Batch V) : (b.flatMap Rod.ends).length = 2*b.length := by
    induction b with
    | nil => simp
    | cons p b ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_add]
      simp [Rod.ends, Nat.add_comm]
  induction bs with
  | nil => simp [terminals]
  | cons b bs ih =>
    change ((b.flatMap Rod.ends) ++ terminals bs).length = 2 * (b ++ bs.flatten).length
    rw [List.length_append, List.length_append, batch, ih, Nat.mul_add]

variable [DecidableEq V]

noncomputable def heavy (U : Finset V) (ts : List V) (n : ℕ) : Finset V :=
  U.filter (fun v => (n : ℝ)^(0.55 : ℝ) < (ts.count v : ℝ))

theorem heavy_card (U : Finset V) (ts : List V) {n : ℕ} (hn : 1 ≤ n)
    (hlen : ts.length ≤ 8*n*Nat.clog 2 (2*n))
    (hlog : 8 * (Nat.clog 2 (2*n) : ℝ) ≤ (n : ℝ)^(0.02 : ℝ)) :
    ((heavy U ts n).card : ℝ) ≤ (n : ℝ)^(0.47 : ℝ) := by
  let B := heavy U ts n
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hpos := Real.rpow_pos_of_pos hp (0.55 : ℝ)
  have high (v) (hv : v ∈ B) : (n : ℝ)^(0.55 : ℝ) < (ts.count v : ℝ) :=
    (Finset.mem_filter.mp hv).2
  have sub : B ⊆ ts.toFinset := by
    intro v hv
    apply List.mem_toFinset.mpr (List.count_pos_iff.mp ?_)
    exact_mod_cast hpos.trans (high v hv)
  have hsum : ∑ v ∈ B, ts.count v ≤ ts.length :=
    (Finset.sum_le_sum_of_subset sub).trans_eq ts.sum_toFinset_count_eq_length
  apply le_of_mul_le_mul_right (a := (n : ℝ)^(0.55 : ℝ)) _ hpos
  calc
    (B.card : ℝ) * (n : ℝ)^(0.55 : ℝ) = ∑ _v ∈ B, (n : ℝ)^(0.55 : ℝ) := by simp
    _ ≤ ∑ v ∈ B, (ts.count v : ℝ) := Finset.sum_le_sum fun v hv => (high v hv).le
    _ ≤ (ts.length : ℝ) := by exact_mod_cast hsum
    _ ≤ ((8*n*Nat.clog 2 (2*n) : ℕ) : ℝ) := by exact_mod_cast hlen
    _ = 8 * (Nat.clog 2 (2*n) : ℝ) * n := by push_cast; ring
    _ ≤ (n : ℝ)^(0.02 : ℝ) * n := mul_le_mul_of_nonneg_right hlog hp.le
    _ = (n : ℝ)^(0.47 : ℝ) * (n : ℝ)^(0.55 : ℝ) := by
      rw [← Real.rpow_add_one hp.ne', ← Real.rpow_add hp]
      norm_num

end EG.Route.Trimming
