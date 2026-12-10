import Submission.EarsFamily

/-! # The diagonal bin budget and power estimates for weak edges -/

open Finset SimpleGraph

noncomputable section
namespace EG184.Ears.Weak

variable {V : Type*} {W : Finset V} (P : SchedulePart W)

open Classical in
/-- Every bin pays a low-degree budget. Only a diagonal bin `(C,C)` pays `|C|`. -/
def budget (d : ℕ) (a : Bin P) : ℕ := d + if a.1 = a.2 then a.1.val.card else 0

open Classical in
/-- The large middle-vertex allowances sum to `|W|`, not `t * |W|`. -/
theorem sum_budget (d : ℕ) : (∑ a, budget P d a) = P.parts.card ^ 2 * d + W.card := by
  simp only [budget]
  rw [sum_add_distrib, sum_const, card_univ, card_bin, nsmul_eq_mul]
  congr 1
  rw [Fintype.sum_prod_type]
  simpa [Finset.sum_attach P.parts Finset.card] using P.sum_card_parts

variable [Fintype V] (F : SimpleGraph V)

open Classical in
/-- Use a strict cutoff: equality is low. -/
def high (q : ℝ) : Finset V := univ.filter fun v => q < (F.degree v : ℝ)

open Classical in
@[simp] theorem mem_high {q : ℝ} {v : V} : v ∈ high F q ↔ q < (F.degree v : ℝ) := by
  simp [high]

open Classical in
theorem low_degree {q : ℝ} {v : V} (hv : v ∉ high F q) : F.degree v ≤ ⌊q⌋₊ :=
  Nat.le_floor (le_of_not_gt (mt (mem_high F).mpr hv))

open Classical in
theorem card_high_mul (q : ℝ) : ((high F q).card : ℝ) * q ≤ 2 * F.edgeFinset.card := calc
  _ = ∑ _ ∈ high F q, q := by simp
  _ ≤ ∑ v ∈ high F q, (F.degree v : ℝ) := sum_le_sum fun _ hv => ((mem_high F).mp hv).le
  _ ≤ ∑ v, (F.degree v : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  _ = _ := by exact_mod_cast F.sum_degrees_eq_twice_card_edges

open Classical in
theorem card_high_power {n : ℝ} (hn : 0 < n) (hE : (F.edgeFinset.card : ℝ) ≤ n ^ (1.26 : ℝ)) :
    ((high F (n ^ (0.9 : ℝ))).card : ℝ) ≤ 2 * n ^ (0.36 : ℝ) := by
  have hq := Real.rpow_pos_of_pos hn (0.9 : ℝ)
  calc
    _ ≤ 2 * F.edgeFinset.card / n ^ (0.9 : ℝ) := (le_div_iff₀ hq).mpr (card_high_mul F _)
    _ ≤ 2 * n ^ (1.26 : ℝ) / n ^ (0.9 : ℝ) := by gcongr
    _ = _ := (div_eq_iff hq.ne').mpr (by rw [mul_assoc, ← Real.rpow_add hn]; norm_num)

/-- Algebraic estimates, valid already from scale one (no hidden asymptotic constants). -/
theorem high_square_bound {h n : ℝ} (hn : 0 < n) (hh₀ : 0 ≤ h) (hh : h ≤ 2 * n ^ (0.36 : ℝ)) :
    h ^ 2 ≤ 4 * n ^ (0.72 : ℝ) := calc
  _ ≤ (2 * n ^ (0.36 : ℝ)) ^ 2 := by gcongr
  _ = 4 * (n ^ (0.36 : ℝ) * n ^ (0.36 : ℝ)) := by ring
  _ = _ := by rw [← Real.rpow_add hn]; norm_num

theorem high_rows_bound {h t n : ℝ} (hn : 0 < n) (ht₀ : 0 ≤ t)
    (hh : h ≤ 2 * n ^ (0.36 : ℝ)) (ht : t ≤ 2 * n ^ (0.0001 : ℝ)) :
    h * t ≤ 4 * n ^ (0.3601 : ℝ) := calc
  _ ≤ (2 * n ^ (0.36 : ℝ)) * (2 * n ^ (0.0001 : ℝ)) := by gcongr
  _ = 4 * (n ^ (0.36 : ℝ) * n ^ (0.0001 : ℝ)) := by ring
  _ = _ := by rw [← Real.rpow_add hn]; norm_num

open Classical in
omit [Fintype V] in
theorem sum_budget_power {n : ℝ} (hn : 1 ≤ n) (hW : (W.card : ℝ) ≤ n)
    (ht : (P.parts.card : ℝ) ≤ 2 * n ^ (0.0001 : ℝ)) :
    ((∑ a, budget P ⌊n ^ (0.9 : ℝ)⌋₊ a : ℕ) : ℝ) ≤ 5 * n := by
  have hn' := zero_lt_one.trans_le hn
  have hd := Nat.floor_le (Real.rpow_nonneg hn'.le (0.9 : ℝ))
  rw [sum_budget, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ (2 * n ^ (0.0001 : ℝ)) ^ 2 * n ^ (0.9 : ℝ) + n := by gcongr
    _ = 4 * ((n ^ (0.0001 : ℝ) * n ^ (0.0001 : ℝ)) * n ^ (0.9 : ℝ)) + n := by ring
    _ = 4 * n ^ (0.9002 : ℝ) + n := by rw [← Real.rpow_add hn', ← Real.rpow_add hn']; norm_num
    _ ≤ 4 * n ^ (1 : ℝ) + n := by gcongr; norm_num
    _ = _ := by rw [Real.rpow_one]; ring

/-- The uniform power envelope for the paid singleton edges is genuinely `o(n)`. -/
theorem singles_envelope_sublinear :
    Asymptotics.IsLittleO Filter.atTop (fun n : ℝ => 8 * n ^ (0.72 : ℝ)) (fun n => n) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.28)).eventually_ge_atTop (8 / c)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with n hpow hn
  have hn' := zero_lt_one.trans_le hn
  have hc' : (8 : ℝ) ≤ c * n ^ (0.28 : ℝ) := by simpa [mul_comm] using (div_le_iff₀ hc).mp hpow
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
    (Real.rpow_nonneg hn'.le _)), abs_of_nonneg hn'.le]
  calc
    _ ≤ (c * n ^ (0.28 : ℝ)) * n ^ (0.72 : ℝ) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hn']; norm_num

end EG184.Ears.Weak
