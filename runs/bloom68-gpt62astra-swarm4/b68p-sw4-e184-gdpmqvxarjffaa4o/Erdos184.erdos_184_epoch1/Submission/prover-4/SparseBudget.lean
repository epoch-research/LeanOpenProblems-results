import Submission.OrderScale

/-! # Arithmetic for the sparse case of the order induction -/
namespace EG184

private theorem scale_large (n : ℕ) : 1024 ≤ orderScale n := Nat.le_add_right ..

private theorem scale_pos (n : ℕ) : 0 < orderScale n :=
  lt_of_lt_of_le (by decide : 0 < 1024) (scale_large n)

private theorem log2_mono : Monotone Nat.log2 := by
  intro a b hab
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hab

theorem orderPhi_mono : Monotone orderPhi := by
  intro a b hab
  unfold orderPhi
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le
  · exact_mod_cast scale_pos a
  · exact_mod_cast Nat.add_le_add_left (log2_mono hab) 1024

theorem orderPhi_bounds (n : ℕ) : 1 ≤ orderPhi n ∧ orderPhi n ≤ 2 := by
  have h : (1 : ℝ) ≤ orderScale n := by exact_mod_cast scale_pos n
  have hi : 1 / (orderScale n : ℝ) ≤ 1 := (div_le_one (by linarith)).2 h
  unfold orderPhi
  exact ⟨by linarith, sub_le_self _ (by positivity)⟩

private theorem order_large {n : ℕ} (hn : orderScale n ^ 8 ≤ n) : 1024 ≤ n :=
  (scale_large n).trans ((Nat.le_pow (by decide : 0 < 8)).trans hn)

private theorem bag_le_half (n : ℕ) (hn : orderScale n ^ 8 ≤ n) :
    2 * (n / 8) + n / orderScale n ^ 4 + 2 ≤ n / 2 := by
  have hp : 8 ≤ orderScale n ^ 4 :=
    (le_trans (by decide : 8 ≤ 1024) (scale_large n)).trans (Nat.le_pow (by decide))
  have hd : n / orderScale n ^ 4 ≤ n / 8 := Nat.div_le_div_left hp (by decide)
  have := order_large hn
  omega

theorem bag_lt_order (n : ℕ) (hn : orderScale n ^ 8 ≤ n) :
    2 * (n / 8) + n / orderScale n ^ 4 + 2 < n := by
  have := order_large hn
  have := bag_le_half n hn
  omega

/-- Halving drops at least one dyadic scale, saving at least `1 / P²` per vertex. -/
private theorem phi_le_discount {a n : ℕ} (hn : 2 ≤ n) (ha : a ≤ n / 2) :
    orderPhi a ≤ orderPhi n - 1 / (orderScale n : ℝ) ^ 2 := by
  have hg : orderScale a + 1 ≤ orderScale n := by
    have hlog : n.log2 = (n / 2).log2 + 1 := (Nat.log2_def n).trans (if_pos hn)
    have := log2_mono ha
    unfold orderScale
    omega
  have h : (orderScale a : ℝ) + 1 ≤ orderScale n := by exact_mod_cast hg
  have ha' : (0 : ℝ) < orderScale a := by exact_mod_cast scale_pos a
  have hn' : (0 : ℝ) < orderScale n := by exact_mod_cast scale_pos n
  unfold orderPhi
  field_simp
  nlinarith only [h, mul_le_mul_of_nonneg_right h hn'.le]

/-- Each counted piece pays for at least `n / P⁴ + 1` edges. -/
private theorem count_mul_le {n m q P : ℕ} (hP : 0 < P) (hn : 0 < n)
    (hm : m * P ^ 8 ≤ n ^ 2) (hq : q * (n / P ^ 4 + 1) ≤ m) : q * P ^ 4 ≤ n := by
  have hcover := (Nat.lt_mul_div_succ n (pow_pos hP 4)).le
  refine Nat.le_of_mul_le_mul_right (c := n) ?_ hn
  calc
    q * P ^ 4 * n ≤ q * P ^ 4 * (P ^ 4 * (n / P ^ 4 + 1)) := Nat.mul_le_mul_left _ hcover
    _ = (q * (n / P ^ 4 + 1)) * P ^ 8 := by ring
    _ ≤ m * P ^ 8 := Nat.mul_le_mul_right _ hq
    _ ≤ n ^ 2 := hm
    _ = n * n := pow_two _

private def overhead (n P : ℕ) : ℕ := (n / P ^ 4 + 2) * (n / (n / 8))

/-- The dyadic saving can pay both the count and two units per excess vertex. -/
private theorem charges_mul_le {n q P : ℕ} (hP : 1024 ≤ P) (hn : P ^ 8 ≤ n)
    (hq : q * P ^ 4 ≤ n) : (q + 2 * overhead n P) * P ^ 2 ≤ n := by
  have hpos : 0 < P := by omega
  have h4 : P ^ 4 ≤ n := (Nat.pow_le_pow_right hpos (by decide : 4 ≤ 8)).trans hn
  have hp4 : P ≤ P ^ 4 := Nat.le_pow (by decide)
  have hratio : n / (n / 8) ≤ 16 := Nat.div_le_of_le_mul (by omega)
  have hblock : (n / P ^ 4 + 2) * P ^ 4 ≤ 3 * n := by
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self n (P ^ 4)
    omega
  have hE : overhead n P * P ^ 4 ≤ 48 * n := calc
    overhead n P * P ^ 4 = (n / P ^ 4 + 2) * P ^ 4 * (n / (n / 8)) := by
      unfold overhead; ac_rfl
    _ ≤ (3 * n) * 16 := Nat.mul_le_mul hblock hratio
    _ = 48 * n := by omega
  have hscaled : (q + 2 * overhead n P) * P ^ 4 ≤ 97 * n := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  have h97 : 97 ≤ P ^ 2 := (by omega : 97 ≤ P).trans (Nat.le_pow (by decide))
  refine Nat.le_of_mul_le_mul_right (c := P ^ 2) ?_ (pow_pos hpos _)
  calc
    (q + 2 * overhead n P) * P ^ 2 * P ^ 2 = (q + 2 * overhead n P) * P ^ 4 := by ring
    _ ≤ 97 * n := hscaled
    _ ≤ P ^ 2 * n := Nat.mul_le_mul_right n h97
    _ = n * P ^ 2 := Nat.mul_comm ..

private theorem sum_discount (b : List ℕ) {C r : ℝ} (hC : 0 ≤ C)
    (hb : ∀ a ∈ b, orderPhi a ≤ r) :
    (b.map (fun a => C * a * orderPhi a)).sum ≤ C * (b.sum : ℝ) * r := by
  induction b with
  | nil => simp
  | cons a b ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add, add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hb a (by simp)) (mul_nonneg hC (Nat.cast_nonneg a)))
      (ih fun x hx => hb x (List.mem_cons_of_mem _ hx))

theorem sparse_budget (n m : ℕ) (C : ℝ) (hC : 1 ≤ C) (hn : orderScale n ^ 8 ≤ n)
    (hm : m * orderScale n ^ 8 ≤ n ^ 2) (q : ℕ) (hq : q * (n / orderScale n ^ 4 + 1) ≤ m)
    (b : List ℕ) (hb : ∀ a ∈ b, a ≤ 2 * (n / 8) + n / orderScale n ^ 4 + 2)
    (hs : b.sum ≤ n + (n / orderScale n ^ 4 + 2) * (n / (n / 8))) :
    (q : ℝ) + (b.map (fun a => C * a * orderPhi a)).sum ≤ C * n * orderPhi n := by
  let P := orderScale n
  let E := overhead n P
  let r := orderPhi n - 1 / (P : ℝ) ^ 2
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 1024).trans (order_large hn)
  have hqP : q * P ^ 4 ≤ n := count_mul_le (scale_pos n) (by omega) hm hq
  have hcharges := charges_mul_le (scale_large n) hn hqP
  have hPs : (0 : ℝ) < (P : ℝ) ^ 2 := by exact_mod_cast pow_pos (scale_pos n) 2
  have hfee : (q : ℝ) + 2 * E ≤ (n : ℝ) / (P : ℝ) ^ 2 :=
    (le_div_iff₀ hPs).2 (by exact_mod_cast hcharges)
  have hphi := orderPhi_bounds n
  have hr0 : 0 ≤ r := by
    have h1 : (1 : ℝ) ≤ (P : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 _ (scale_pos n)
    exact sub_nonneg.mpr (((div_le_one hPs).2 h1).trans hphi.1)
  have hr2 : r ≤ 2 := (sub_le_self _ (div_nonneg zero_le_one hPs.le)).trans hphi.2
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hsum := sum_discount b (C := C) (r := r) hC0 fun a ha =>
    phi_le_discount hn2 ((hb a ha).trans (bag_le_half n hn))
  have hs' : (b.sum : ℝ) ≤ (n : ℝ) + E := by exact_mod_cast hs
  have hsave : (q : ℝ) + ((n : ℝ) + E) * r ≤ n * orderPhi n := calc
    _ ≤ (n : ℝ) * r + (n : ℝ) / (P : ℝ) ^ 2 := by
      linarith only [hfee, mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg (α := ℝ) E)]
    _ = _ := by dsimp [r]; ring
  calc
    (q : ℝ) + _ ≤ C * q + C * (b.sum : ℝ) * r :=
      add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg q) hC) hsum
    _ = C * ((q : ℝ) + (b.sum : ℝ) * r) := by ring
    _ ≤ C * ((q : ℝ) + ((n : ℝ) + E) * r) := by gcongr
    _ ≤ C * ((n : ℝ) * orderPhi n) := mul_le_mul_of_nonneg_left hsave hC0
    _ = _ := (mul_assoc ..).symm

end EG184
