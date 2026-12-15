import FormalConjecturesUtil

/-!
# Buffered Telescope Lower Bound (`W_buf`)

This file defines `W_buf` and proves the exponential bound `3 * 2 ^ k ≤ 8 * W_buf k 0` for `k ≥ 1`.
-/

namespace Erdos1

open scoped BigOperators

/--
Closed-form diagonal-sum recurrence for the buffered telescope lower bound `W_buf k q`.
-/
def W_buf (k q : ℕ) : ℕ :=
  if h : k = 0 ∨ k < q then 1
  else
    2 + ∑ d ∈ (Finset.Icc 1 (k - q)).attach,
      ∑ qp ∈ (Finset.Ico (if d.1 = 1 then 1 else 0) (max ((k - d.1 + 1) / 2) q)).attach,
        have : qp.1 + d.1 - 1 < k := by
          have hd := Finset.mem_Icc.mp d.2
          have hqp := Finset.mem_Ico.mp qp.2
          omega
        W_buf (qp.1 + d.1 - 1) qp.1
termination_by k

lemma W_buf_eq_one_of_zero_or_lt {k q : ℕ} (h : k = 0 ∨ k < q) : W_buf k q = 1 := by
  rw [W_buf, dif_pos h]

lemma W_buf_eq_of_le {k q : ℕ} (hk : k ≠ 0) (hq : q ≤ k) :
    W_buf k q = 2 + ∑ d ∈ Finset.Icc 1 (k - q),
      ∑ qp ∈ Finset.Ico (if d = 1 then 1 else 0) (max ((k - d + 1) / 2) q),
        W_buf (qp + d - 1) qp := by
  have h : ¬ (k = 0 ∨ k < q) := by omega
  conv_lhs => rw [W_buf, dif_neg h]
  congr 1
  rw [← Finset.sum_attach (Finset.Icc 1 (k - q)) (fun d =>
    ∑ qp ∈ Finset.Ico (if d = 1 then 1 else 0) (max ((k - d + 1) / 2) q),
      W_buf (qp + d - 1) qp)]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  exact Finset.sum_attach _ (fun qp => W_buf (qp + d.1 - 1) qp)

@[simp] lemma W_buf_zero (q : ℕ) : W_buf 0 q = 1 :=
  W_buf_eq_one_of_zero_or_lt (Or.inl rfl)

lemma W_buf_self (k : ℕ) (hk : k ≠ 0) : W_buf k k = 2 := by
  rw [W_buf_eq_of_le hk le_rfl]
  simp

def W_Z (k q : ℕ) : ℤ := (W_buf k q : ℤ)

def D (k q : ℕ) : ℤ := W_Z k q - W_Z k (q + 1)

def defic (k : ℕ) : ℤ := 2 * W_Z k 0 - W_Z (k + 1) 0

def S_seq (k : ℕ) : ℤ := W_Z k 0 - 3 * defic (k - 1) - 2 * defic (k - 2)

lemma W_Z_eq_one_of_zero_or_lt {k q : ℕ} (h : k = 0 ∨ k < q) : W_Z k q = 1 := by
  simp [W_Z, W_buf_eq_one_of_zero_or_lt h]

@[simp] lemma W_Z_zero (q : ℕ) : W_Z 0 q = 1 := by
  simp [W_Z]

lemma W_Z_self (k : ℕ) (hk : k ≠ 0) : W_Z k k = 2 := by
  simp [W_Z, W_buf_self k hk]

lemma W_Z_eq_of_le {k q : ℕ} (hk : k ≠ 0) (hq : q ≤ k) :
    W_Z k q = 2 + ∑ d ∈ Finset.Icc 1 (k - q),
      ∑ qp ∈ Finset.Ico (if d = 1 then 1 else 0) (max ((k - d + 1) / 2) q),
        W_Z (qp + d - 1) qp := by
  simp [W_Z, W_buf_eq_of_le hk hq]

lemma sum_Ico_succ_top {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℤ) :
    (∑ x ∈ Finset.Ico a (b + 1), f x) = (∑ x ∈ Finset.Ico a b, f x) + f b := by
  have h : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x; simp; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

lemma sum_Ico_succ_bot {a b : ℕ} (hab : a < b) (f : ℕ → ℤ) :
    (∑ x ∈ Finset.Ico a b, f x) = f a + ∑ x ∈ Finset.Ico (a + 1) b, f x := by
  have h : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
    ext x; simp; omega
  rw [h, Finset.sum_insert (by simp)]

lemma sum_Icc_succ_top {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℤ) :
    (∑ x ∈ Finset.Icc a (b + 1), f x) = (∑ x ∈ Finset.Icc a b, f x) + f (b + 1) := by
  have h : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

lemma sum_Iic_succ_top (b : ℕ) (f : ℕ → ℤ) :
    (∑ x ∈ Finset.Iic (b + 1), f x) = (∑ x ∈ Finset.Iic b, f x) + f (b + 1) := by
  have h : Finset.Iic (b + 1) = insert (b + 1) (Finset.Iic b) := by
    ext x; simp; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

lemma sum_Iic_zero_bot (b : ℕ) (f : ℕ → ℤ) :
    (∑ x ∈ Finset.Iic (b + 1), f x) = f 0 + ∑ x ∈ Finset.Iic b, f (x + 1) := by
  induction b with
  | zero =>
    rw [sum_Iic_succ_top]
    have h0 : Finset.Iic 0 = {0} := by ext x; simp
    rw [h0]
    simp
  | succ b ih =>
    rw [sum_Iic_succ_top (b + 1), ih, sum_Iic_succ_top b (fun x => f (x + 1)), add_assoc]

lemma W_Z_zero_eq {k : ℕ} (hk : 1 ≤ k) :
    W_Z k 0 = 2 + ∑ d ∈ Finset.Icc 1 k,
      ∑ qp ∈ Finset.Ico (if d = 1 then 1 else 0) ((k - d + 1) / 2),
        W_Z (qp + d - 1) qp := by
  rw [W_Z_eq_of_le (by omega) (by omega)]
  simp

lemma W_Z_succ_zero_sub {k : ℕ} (hk : 2 ≤ k) :
    W_Z (k + 1) 0 - W_Z k 0 = ∑ j ∈ Finset.Iic ((k - 1) / 2), W_Z (k - 1 - j) j := by
  rw [W_Z_zero_eq (by omega : 1 ≤ k + 1), W_Z_zero_eq (by omega : 1 ≤ k)]
  rw [sum_Icc_succ_top (by omega)]
  have htop : (∑ qp ∈ Finset.Ico (if k + 1 = 1 then 1 else 0) ((k + 1 - (k + 1) + 1) / 2),
      W_Z (qp + (k + 1) - 1) qp) = 0 := by
    simp
  rw [htop, add_zero, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hterm : ∀ d ∈ Finset.Icc 1 k,
      (∑ qp ∈ Finset.Ico (if d = 1 then 1 else 0) ((k + 1 - d + 1) / 2), W_Z (qp + d - 1) qp) -
      (∑ qp ∈ Finset.Ico (if d = 1 then 1 else 0) ((k - d + 1) / 2), W_Z (qp + d - 1) qp) =
      if (k - d) % 2 = 0 then W_Z (k - 1 - (k - d) / 2) ((k - d) / 2) else 0 := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    by_cases hpar : (k - d) % 2 = 0
    · rw [if_pos hpar]
      set j := (k - d) / 2
      have hj1 : (k - d + 1) / 2 = j := by omega
      have hj2 : (k + 1 - d + 1) / 2 = j + 1 := by omega
      have hle : (if d = 1 then 1 else 0) ≤ j := by split_ifs <;> omega
      rw [hj1, hj2, sum_Ico_succ_top hle, add_sub_cancel_left]
      have harg : j + d - 1 = k - 1 - j := by omega
      rw [harg]
    · rw [if_neg hpar]
      have heq : (k + 1 - d + 1) / 2 = (k - d + 1) / 2 := by omega
      rw [heq, sub_self]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => k - 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_Iic.mp hj
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    have hj₁' := Finset.mem_Iic.mp hj₁
    have hj₂' := Finset.mem_Iic.mp hj₂
    omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    refine ⟨(k - d) / 2, ?_, ?_⟩
    · simp only [Finset.mem_Iic]; omega
    · omega
  · intro j hj
    have hj' := Finset.mem_Iic.mp hj
    have hdiv : (k - (k - 2 * j)) / 2 = j := by omega
    rw [hdiv]

lemma defic_eq {k : ℕ} (hk : 3 ≤ k) :
    defic k = (∑ i ∈ Finset.Iic ((k - 3) / 2), D (k - 2 - i) i) + (if k % 2 = 0 then 2 else 0) := by
  have h1 : W_Z (k + 1) 0 - W_Z k 0 =
      W_Z (k - 1) 0 + ∑ i ∈ Finset.Iic ((k - 3) / 2), W_Z (k - 2 - i) (i + 1) := by
    rw [W_Z_succ_zero_sub (by omega : 2 ≤ k)]
    have hdiv : (k - 1) / 2 = (k - 3) / 2 + 1 := by omega
    rw [hdiv, sum_Iic_zero_bot ((k - 3) / 2) (fun j => W_Z (k - 1 - j) j)]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsub : k - 1 - (i + 1) = k - 2 - i := by omega
    rw [hsub]
  have h2_raw := W_Z_succ_zero_sub (by omega : 2 ≤ k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  have hk2 : k - 1 - 1 = k - 2 := by omega
  rw [hk1, hk2] at h2_raw
  have h2 : W_Z k 0 - W_Z (k - 1) 0 =
      (∑ i ∈ Finset.Iic ((k - 3) / 2), W_Z (k - 2 - i) i) + (if k % 2 = 0 then 2 else 0) := by
    rw [h2_raw]
    by_cases hpar : k % 2 = 0
    · rw [if_pos hpar]
      have hdiv : (k - 2) / 2 = (k - 3) / 2 + 1 := by omega
      rw [hdiv, sum_Iic_succ_top]
      congr 1
      have hself : k - 2 - ((k - 3) / 2 + 1) = (k - 3) / 2 + 1 := by omega
      rw [hself, W_Z_self _ (by omega)]
    · rw [if_neg hpar, add_zero]
      have hdiv : (k - 2) / 2 = (k - 3) / 2 := by omega
      rw [hdiv]
  have hdef : defic k = (W_Z k 0 - W_Z (k - 1) 0) - ((W_Z (k + 1) 0 - W_Z k 0) - W_Z (k - 1) 0) := by
    unfold defic
    ring
  rw [hdef, h1, h2]
  have hsub : (∑ i ∈ Finset.Iic ((k - 3) / 2), W_Z (k - 2 - i) i + (if k % 2 = 0 then 2 else 0)) -
      (W_Z (k - 1) 0 + ∑ i ∈ Finset.Iic ((k - 3) / 2), W_Z (k - 2 - i) (i + 1) - W_Z (k - 1) 0) =
      ((∑ i ∈ Finset.Iic ((k - 3) / 2), W_Z (k - 2 - i) i) -
       (∑ i ∈ Finset.Iic ((k - 3) / 2), W_Z (k - 2 - i) (i + 1))) + (if k % 2 = 0 then 2 else 0) := by
    ring
  rw [hsub, ← Finset.sum_sub_distrib]
  rfl

lemma D_formula {k q : ℕ} (hk : 1 ≤ k) (hq : q < k) :
    D k q = (∑ j ∈ Finset.Ico (if k - q = 1 then 1 else 0) q, W_Z (k - q - 1 + j) j) -
            (∑ m ∈ Finset.Ico (max (k - q - 1) q) (k - 1), W_Z m q) := by
  unfold D
  rw [W_Z_eq_of_le (by omega) (by omega : q ≤ k),
      W_Z_eq_of_le (by omega) (by omega : q + 1 ≤ k)]
  have hsub_q : k - q = (k - q - 1) + 1 := by omega
  have hsub_qp1 : k - (q + 1) = k - q - 1 := by omega
  rw [hsub_qp1]
  conv_lhs =>
    arg 1
    rw [hsub_q, sum_Icc_succ_top (by omega)]
  rw [← hsub_q]
  have htop : (∑ qp ∈ Finset.Ico (if k - q = 1 then 1 else 0) (max ((k - (k - q) + 1) / 2) q),
      W_Z (qp + (k - q) - 1) qp) =
      ∑ j ∈ Finset.Ico (if k - q = 1 then 1 else 0) q, W_Z (k - q - 1 + j) j := by
    have hmax : max ((k - (k - q) + 1) / 2) q = q := by omega
    rw [hmax]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have harg : j + (k - q) - 1 = k - q - 1 + j := by omega
    rw [harg]
  rw [htop]
  suffices hrest :
      (∑ d ∈ Finset.Icc 1 (k - q - 1),
        ∑ qp ∈ Finset.Ico (if d = 1 then 1 else 0) (max ((k - d + 1) / 2) (q + 1)),
          W_Z (qp + d - 1) qp) -
      (∑ d ∈ Finset.Icc 1 (k - q - 1),
        ∑ qp ∈ Finset.Ico (if d = 1 then 1 else 0) (max ((k - d + 1) / 2) q),
          W_Z (qp + d - 1) qp) =
      ∑ m ∈ Finset.Ico (max (k - q - 1) q) (k - 1), W_Z m q by
    linarith
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ d ∈ Finset.Icc 1 (k - q - 1),
      (∑ qp ∈ Finset.Ico (if d = 1 then 1 else 0) (max ((k - d + 1) / 2) (q + 1)),
        W_Z (qp + d - 1) qp) -
      (∑ qp ∈ Finset.Ico (if d = 1 then 1 else 0) (max ((k - d + 1) / 2) q),
        W_Z (qp + d - 1) qp) =
      if k - 2 * q ≤ d then W_Z (q + d - 1) q else 0 := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    by_cases hle : k - 2 * q ≤ d
    · rw [if_pos hle]
      have hmax1 : max ((k - d + 1) / 2) (q + 1) = q + 1 := by omega
      have hmax2 : max ((k - d + 1) / 2) q = q := by omega
      have hbot : (if d = 1 then 1 else 0) ≤ q := by split_ifs <;> omega
      rw [hmax1, hmax2, sum_Ico_succ_top hbot, add_sub_cancel_left]
    · rw [if_neg hle]
      have hmax : max ((k - d + 1) / 2) (q + 1) = max ((k - d + 1) / 2) q := by omega
      rw [hmax, sub_self]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun m _ => m + 1 - q) ?_ ?_ ?_ ?_
  · intro m hm
    have hm' := Finset.mem_Ico.mp hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro m₁ hm₁ m₂ hm₂ heq
    have hm₁' := Finset.mem_Ico.mp hm₁
    have hm₂' := Finset.mem_Ico.mp hm₂
    omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    refine ⟨q + d - 1, ?_, ?_⟩
    · simp only [Finset.mem_Ico]; omega
    · omega
  · intro m hm
    have hm' := Finset.mem_Ico.mp hm
    have harg : q + (m + 1 - q) - 1 = m := by omega
    rw [harg]

lemma D_zero_right {k : ℕ} (hk : 1 ≤ k) : D k 0 = 0 := by
  rw [D_formula hk (by omega)]
  simp

lemma D_pred_self {q : ℕ} (hq : 1 ≤ q) : D (q + 1) q = 2 * ((q : ℤ) - 1) := by
  rw [D_formula (by omega : 1 ≤ q + 1) (by omega : q < q + 1)]
  have hsub1 : q + 1 - q = 1 := by omega
  have hsub3 : q + 1 - 1 = q := by omega
  rw [hsub1, hsub3]
  simp only [ ↓reduceIte, Nat.sub_self, zero_add, max_eq_right ( Nat.zero_le q ), Finset.Ico_self,
    Finset.sum_empty, sub_zero ]
  have hself : ∀ j ∈ Finset.Ico 1 q, W_Z j j = 2 := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    exact W_Z_self j (by omega)
  rw [Finset.sum_congr rfl hself, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  omega

lemma D_sub_diag {k q : ℕ} (hk : 3 ≤ k) (hq1 : 1 ≤ q) (hq2 : q ≤ k - 2) :
    D k q - D (k - 1) (q - 1) =
      (∑ m ∈ Finset.Ico (max (k - q - 1) q) (k - 1), D m (q - 1)) +
      (if k ≤ 2 * q then 2 else 0) := by
  rw [D_formula (by omega : 1 ≤ k) (by omega : q < k),
      D_formula (by omega : 1 ≤ k - 1) (by omega : q - 1 < k - 1)]
  have hif1 : (if k - q = 1 then 1 else 0) = 0 := by split_ifs <;> omega
  have hif2 : (if k - 1 - (q - 1) = 1 then 1 else 0) = 0 := by split_ifs <;> omega
  have hsub1 : k - 1 - (q - 1) - 1 = k - q - 1 := by omega
  have hsub2 : k - 1 - 1 = k - 2 := by omega
  rw [hif1, hif2, hsub1, hsub2]
  have hq_succ : q = (q - 1) + 1 := by omega
  have hfirst : (∑ j ∈ Finset.Ico 0 q, W_Z (k - q - 1 + j) j) =
      (∑ j ∈ Finset.Ico 0 (q - 1), W_Z (k - q - 1 + j) j) + W_Z (k - 2) (q - 1) := by
    have h := sum_Ico_succ_top (by omega : 0 ≤ q - 1) (fun j => W_Z (k - q - 1 + j) j)
    have harg : k - q - 1 + (q - 1) = k - 2 := by omega
    rw [← hq_succ, harg] at h
    exact h
  have hsecond : (∑ m ∈ Finset.Ico (max (k - q - 1) (q - 1)) (k - 2), W_Z m (q - 1)) +
      W_Z (k - 2) (q - 1) =
      (∑ m ∈ Finset.Ico (max (k - q - 1) q) (k - 1), W_Z m (q - 1)) +
      (if k ≤ 2 * q then 2 else 0) := by
    have hk_succ : k - 1 = (k - 2) + 1 := by omega
    rw [← sum_Ico_succ_top (by omega : max (k - q - 1) (q - 1) ≤ k - 2), ← hk_succ]
    by_cases hle : k ≤ 2 * q
    · rw [if_pos hle]
      have hmax1 : max (k - q - 1) (q - 1) = q - 1 := by omega
      have hmax2 : max (k - q - 1) q = q := by omega
      rw [hmax1, hmax2, sum_Ico_succ_bot (by omega : q - 1 < k - 1), ← hq_succ]
      rw [W_Z_self (q - 1) (by omega), add_comm 2]
    · rw [if_neg hle, add_zero]
      have hmax : max (k - q - 1) (q - 1) = max (k - q - 1) q := by omega
      rw [hmax]
  have hD : (∑ m ∈ Finset.Ico (max (k - q - 1) q) (k - 1), D m (q - 1)) =
      (∑ m ∈ Finset.Ico (max (k - q - 1) q) (k - 1), W_Z m (q - 1)) -
      (∑ m ∈ Finset.Ico (max (k - q - 1) q) (k - 1), W_Z m q) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    unfold D
    rw [← hq_succ]
  linarith

lemma D_nonneg {k q : ℕ} (hq : q < k) : 0 ≤ D k q := by
  induction q generalizing k with
  | zero =>
    rw [D_zero_right (by omega)]
  | succ q ih =>
    by_cases hk : k = q + 2
    · subst hk
      rw [D_pred_self (by omega)]
      omega
    · have hdiag := D_sub_diag (by omega : 3 ≤ k) (by omega : 1 ≤ q + 1) (by omega : q + 1 ≤ k - 2)
      simp only [Nat.add_sub_cancel] at hdiag
      have h1 : 0 ≤ D (k - 1) q := ih (by omega)
      have h2 : 0 ≤ ∑ m ∈ Finset.Ico (max (k - (q + 1) - 1) (q + 1)) (k - 1), D m q := by
        refine Finset.sum_nonneg (fun m hm => ?_)
        have hm' := Finset.mem_Ico.mp hm
        exact ih (by omega)
      have h3 : (0 : ℤ) ≤ if k ≤ 2 * (q + 1) then 2 else 0 := by split_ifs <;> omega
      linarith

lemma D_three_term {k q : ℕ} (hq1 : 1 ≤ q) (hq2 : 2 * q + 2 ≤ k) :
    D k q = D (k - 1) (q - 1) + D (k - 1) q - D (k - q - 2) (q - 1) := by
  have hdiag1 := D_sub_diag (by omega : 3 ≤ k) hq1 (by omega : q ≤ k - 2)
  have hdiag2 := D_sub_diag (by omega : 3 ≤ k - 1) hq1 (by omega : q ≤ k - 1 - 2)
  have hk_sub : k - 1 - 1 = k - 2 := by omega
  rw [hk_sub] at hdiag2
  have htop : (∑ m ∈ Finset.Ico (max (k - q - 1) q) (k - 1), D m (q - 1)) =
      (∑ m ∈ Finset.Ico (max (k - q - 1) q) (k - 2), D m (q - 1)) + D (k - 2) (q - 1) := by
    have hk_succ : k - 1 = (k - 2) + 1 := by omega
    rw [hk_succ, sum_Ico_succ_top (by omega)]
  rw [htop] at hdiag1
  have hmax1 : max (k - q - 1) q = k - q - 1 := by omega
  have hmax2 : max (k - 1 - q - 1) q = k - q - 2 := by omega
  have hif1 : (if k ≤ 2 * q then (2 : ℤ) else 0) = 0 := by split_ifs <;> omega
  have hif2 : (if k - 1 ≤ 2 * q then (2 : ℤ) else 0) = 0 := by split_ifs <;> omega
  rw [hmax1, hif1] at hdiag1
  rw [hmax2, hif2] at hdiag2
  have hbot : (∑ m ∈ Finset.Ico (k - q - 2) (k - 2), D m (q - 1)) =
      D (k - q - 2) (q - 1) + ∑ m ∈ Finset.Ico (k - q - 1) (k - 2), D m (q - 1) := by
    have hsucc : k - q - 1 = (k - q - 2) + 1 := by omega
    rw [hsucc, sum_Ico_succ_bot (by omega)]
  rw [hbot] at hdiag2
  linarith

lemma D_three_term_le {k q : ℕ} (hq1 : 1 ≤ q) (hq2 : q + 2 ≤ k) :
    D k q ≤ D (k - 1) (q - 1) + D (k - 1) q := by
  by_cases hk : k = q + 2
  · subst hk
    have hdiag := D_sub_diag (by omega : 3 ≤ q + 2) hq1 (by omega : q ≤ q + 2 - 2)
    have hsub1 : q + 2 - 1 = q + 1 := by omega
    have hmax : max (q + 2 - q - 1) q = q := by omega
    rw [hsub1, hmax] at hdiag
    rw [hsub1]
    have hIco : Finset.Ico q (q + 1) = {q} := by ext x; simp
    rw [hIco, Finset.sum_singleton] at hdiag
    by_cases hq_eq : q = 1
    · subst hq_eq
      have hif : (if 1 + 2 ≤ 2 * 1 then (2 : ℤ) else 0) = 0 := by decide
      rw [hif] at hdiag
      rw [D_zero_right (by omega)] at hdiag ⊢
      rw [D_zero_right (by omega)] at hdiag
      rw [D_pred_self (by omega)]
      omega
    · have hif : (if q + 2 ≤ 2 * q then (2 : ℤ) else 0) = 2 := by split_ifs <;> omega
      have hDq : D q (q - 1) = 2 * (((q - 1 : ℕ) : ℤ) - 1) := by
        have hq_succ : q = (q - 1) + 1 := by omega
        conv_lhs => arg 1; rw [hq_succ]
        exact D_pred_self (by omega)
      rw [hif, hDq] at hdiag
      rw [D_pred_self hq1]
      omega
  · have hdiag1 := D_sub_diag (by omega : 3 ≤ k) hq1 (by omega : q ≤ k - 2)
    have hdiag2 := D_sub_diag (by omega : 3 ≤ k - 1) hq1 (by omega : q ≤ k - 1 - 2)
    have hk_sub : k - 1 - 1 = k - 2 := by omega
    rw [hk_sub] at hdiag2
    have htop : (∑ m ∈ Finset.Ico (max (k - q - 1) q) (k - 1), D m (q - 1)) =
        (∑ m ∈ Finset.Ico (max (k - q - 1) q) (k - 2), D m (q - 1)) + D (k - 2) (q - 1) := by
      have hk_succ : k - 1 = (k - 2) + 1 := by omega
      rw [hk_succ, sum_Ico_succ_top (by omega)]
    rw [htop] at hdiag1
    by_cases hle : k ≤ 2 * q + 1
    · have hmax1 : max (k - q - 1) q = q := by omega
      have hmax2 : max (k - 1 - q - 1) q = q := by omega
      rw [hmax1] at hdiag1
      rw [hmax2] at hdiag2
      have hif : (if k ≤ 2 * q then (2 : ℤ) else 0) ≤ (if k - 1 ≤ 2 * q then 2 else 0) := by
        split_ifs <;> omega
      linarith
    · have hmax1 : max (k - q - 1) q = k - q - 1 := by omega
      have hmax2 : max (k - 1 - q - 1) q = k - q - 2 := by omega
      have hif1 : (if k ≤ 2 * q then (2 : ℤ) else 0) = 0 := by split_ifs <;> omega
      have hif2 : (if k - 1 ≤ 2 * q then (2 : ℤ) else 0) = 0 := by split_ifs <;> omega
      rw [hmax1, hif1] at hdiag1
      rw [hmax2, hif2] at hdiag2
      have hbot : (∑ m ∈ Finset.Ico (k - q - 2) (k - 2), D m (q - 1)) =
          D (k - q - 2) (q - 1) + ∑ m ∈ Finset.Ico (k - q - 1) (k - 2), D m (q - 1) := by
        have hsucc : k - q - 1 = (k - q - 2) + 1 := by omega
        rw [hsucc, sum_Ico_succ_bot (by omega)]
      rw [hbot] at hdiag2
      have hnonneg : 0 ≤ D (k - q - 2) (q - 1) := D_nonneg (by omega)
      linarith

lemma defic_nonneg {k : ℕ} (hk : 3 ≤ k) : 0 ≤ defic k := by
  rw [defic_eq hk]
  have h1 : 0 ≤ ∑ i ∈ Finset.Iic ((k - 3) / 2), D (k - 2 - i) i := by
    refine Finset.sum_nonneg (fun i hi => ?_)
    have hi' := Finset.mem_Iic.mp hi
    exact D_nonneg (by omega)
  have h2 : (0 : ℤ) ≤ if k % 2 = 0 then 2 else 0 := by split_ifs <;> omega
  linarith

lemma defic_fib {k : ℕ} (hk : 5 ≤ k) : defic k ≤ defic (k - 1) + defic (k - 2) := by
  have h0 := defic_eq (by omega : 3 ≤ k)
  have h1 := defic_eq (by omega : 3 ≤ k - 1)
  have h2 := defic_eq (by omega : 3 ≤ k - 2)
  have hk_sub1 : k - 1 - 3 = k - 4 := by omega
  have hk_sub2 : k - 1 - 2 = k - 3 := by omega
  have hk_sub3 : k - 2 - 3 = k - 5 := by omega
  have hk_sub4 : k - 2 - 2 = k - 4 := by omega
  rw [hk_sub1, hk_sub2] at h1
  rw [hk_sub3, hk_sub4] at h2
  have hdiv0 : (k - 3) / 2 = (k - 5) / 2 + 1 := by omega
  have hsum0 : (∑ i ∈ Finset.Iic ((k - 3) / 2), D (k - 2 - i) i) =
      ∑ j ∈ Finset.Iic ((k - 5) / 2), D (k - 3 - j) (j + 1) := by
    rw [hdiv0, sum_Iic_zero_bot ((k - 5) / 2) (fun i => D (k - 2 - i) i)]
    have hzero : D (k - 2 - 0) 0 = 0 := D_zero_right (by omega)
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have harg : k - 2 - (j + 1) = k - 3 - j := by omega
    rw [harg]
  have hpar02 : (if (k - 2) % 2 = 0 then (2 : ℤ) else 0) = (if k % 2 = 0 then 2 else 0) := by
    have hmod : (k - 2) % 2 = k % 2 := by omega
    rw [hmod]
  rw [hsum0] at h0
  rw [hpar02] at h2
  have hdiff : defic k - defic (k - 2) =
      ∑ j ∈ Finset.Iic ((k - 5) / 2), (D (k - 3 - j) (j + 1) - D (k - 4 - j) j) := by
    rw [Finset.sum_sub_distrib]
    linarith
  suffices hle : ∑ j ∈ Finset.Iic ((k - 5) / 2), (D (k - 3 - j) (j + 1) - D (k - 4 - j) j) ≤ defic (k - 1) by
    linarith
  by_cases hpar : k % 2 = 0
  · have hpar1 : (if (k - 1) % 2 = 0 then (2 : ℤ) else 0) = 0 := by split_ifs <;> omega
    have hdiv1 : (k - 4) / 2 = (k - 5) / 2 + 1 := by omega
    rw [hpar1, add_zero, hdiv1, sum_Iic_zero_bot ((k - 5) / 2) (fun i => D (k - 3 - i) i)] at h1
    have hzero : D (k - 3 - 0) 0 = 0 := D_zero_right (by omega)
    rw [hzero, zero_add] at h1
    rw [h1]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hj' := Finset.mem_Iic.mp hj
    have h3 := D_three_term_le (by omega : 1 ≤ j + 1) (by omega : (j + 1) + 2 ≤ k - 3 - j)
    have harg1 : k - 3 - j - 1 = k - 4 - j := by omega
    have harg2 : j + 1 - 1 = j := by omega
    have harg3 : k - 3 - (j + 1) = k - 4 - j := by omega
    rw [harg1, harg2] at h3
    rw [harg3]
    linarith
  · set m := (k - 5) / 2
    have hpar1 : (if (k - 1) % 2 = 0 then (2 : ℤ) else 0) = 2 := by split_ifs <;> omega
    have hdiv1 : (k - 4) / 2 = m := by omega
    rw [hpar1, hdiv1] at h1
    by_cases hm : m = 0
    · have hk5 : k = 5 := by omega
      subst hk5
      have hIic0 : Finset.Iic 0 = {0} := by ext x; simp
      change ∑ j ∈ Finset.Iic 0, (D (5 - 3 - j) (j + 1) - D (5 - 4 - j) j) ≤ defic (5 - 1)
      rw [h1, hIic0, Finset.sum_singleton, Finset.sum_singleton]
      have hD21 : D 2 1 = 0 := by rw [D_pred_self (by omega)]; omega
      have hD10 : D 1 0 = 0 := D_zero_right (by omega)
      have hD20 : D 2 0 = 0 := D_zero_right (by omega)
      change D 2 1 - D 1 0 ≤ D 2 0 + 2
      linarith
    · have hm_succ : m = (m - 1) + 1 := by omega
      have htop_lhs : (∑ j ∈ Finset.Iic m, (D (k - 3 - j) (j + 1) - D (k - 4 - j) j)) =
          (∑ j ∈ Finset.Iic (m - 1), (D (k - 3 - j) (j + 1) - D (k - 4 - j) j)) +
          (D (k - 3 - m) (m + 1) - D (k - 4 - m) m) := by
        conv_lhs => rw [hm_succ, sum_Iic_succ_top (m - 1)]
        rw [← hm_succ]
      have hbot_rhs : (∑ i ∈ Finset.Iic m, D (k - 3 - i) i) =
          ∑ j ∈ Finset.Iic (m - 1), D (k - 4 - j) (j + 1) := by
        rw [hm_succ, sum_Iic_zero_bot (m - 1) (fun i => D (k - 3 - i) i)]
        have hzero : D (k - 3 - 0) 0 = 0 := D_zero_right (by omega)
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have harg : k - 3 - (j + 1) = k - 4 - j := by omega
        rw [harg]
      rw [htop_lhs, h1, hbot_rhs]
      have hsum_le : (∑ j ∈ Finset.Iic (m - 1), (D (k - 3 - j) (j + 1) - D (k - 4 - j) j)) ≤
          ∑ j ∈ Finset.Iic (m - 1), D (k - 4 - j) (j + 1) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hj' := Finset.mem_Iic.mp hj
        have h3 := D_three_term_le (by omega : 1 ≤ j + 1) (by omega : (j + 1) + 2 ≤ k - 3 - j)
        have harg1 : k - 3 - j - 1 = k - 4 - j := by omega
        have harg2 : j + 1 - 1 = j := by omega
        rw [harg1, harg2] at h3
        linarith
      have htop_le : D (k - 3 - m) (m + 1) - D (k - 4 - m) m ≤ 2 := by
        have hk_m1 : k - 3 - m = m + 2 := by omega
        have hk_m2 : k - 4 - m = m + 1 := by omega
        rw [hk_m1, hk_m2, D_pred_self (by omega : 1 ≤ m + 1), D_pred_self (by omega : 1 ≤ m)]
        omega
      linarith

lemma S_seq_step {k : ℕ} (hk : 5 ≤ k) : 2 * S_seq k ≤ S_seq (k + 1) := by
  have hfib := defic_fib hk
  unfold S_seq defic
  have hk1 : k + 1 - 1 = k := by omega
  have hk2 : k + 1 - 2 = k - 1 := by omega
  have hk3 : k - 1 + 1 = k := by omega
  have hk4 : k - 2 + 1 = k - 1 := by omega
  rw [hk1, hk2, hk3, hk4]
  unfold defic at hfib
  rw [hk3, hk4] at hfib
  linarith

lemma W_Z_one_zero : W_Z 1 0 = 2 := by
  rw [W_Z_zero_eq (by decide)]
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc, Finset.sum_singleton]
  simp

lemma W_Z_two_zero : W_Z 2 0 = 2 := by
  rw [W_Z_zero_eq (by decide)]
  rw [sum_Icc_succ_top (by decide : 1 ≤ 1 + 1)]
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc, Finset.sum_singleton]
  simp

lemma W_Z_three_zero : W_Z 3 0 = 4 := by
  have h := W_Z_succ_zero_sub (by decide : 2 ≤ 2)
  have hIic : Finset.Iic ((2 - 1) / 2) = {0} := by decide
  rw [hIic, Finset.sum_singleton] at h
  have h1 := W_Z_one_zero
  have h2 := W_Z_two_zero
  linarith

lemma defic_three : defic 3 = 0 := by
  rw [defic_eq (by decide)]
  have hIic : Finset.Iic ((3 - 3) / 2) = {0} := by decide
  rw [hIic, Finset.sum_singleton]
  have hD : D 1 0 = 0 := D_zero_right (by decide)
  change D 1 0 + (if 3 % 2 = 0 then 2 else 0) = 0
  rw [hD]
  decide

lemma defic_four : defic 4 = 2 := by
  rw [defic_eq (by decide)]
  have hIic : Finset.Iic ((4 - 3) / 2) = {0} := by decide
  rw [hIic, Finset.sum_singleton]
  have hD : D 2 0 = 0 := D_zero_right (by decide)
  change D 2 0 + (if 4 % 2 = 0 then 2 else 0) = 2
  rw [hD]
  decide

lemma defic_five : defic 5 = 0 := by
  rw [defic_eq (by decide)]
  change (∑ i ∈ Finset.Iic 1, D (3 - i) i) + (if 5 % 2 = 0 then 2 else 0) = 0
  rw [sum_Iic_succ_top 0]
  have hIic : Finset.Iic 0 = {0} := by decide
  rw [hIic, Finset.sum_singleton]
  have hD30 : D 3 0 = 0 := D_zero_right (by decide)
  have hD21 : D 2 1 = 0 := by rw [D_pred_self (by decide)]; decide
  change (D 3 0 + D 2 1) + (if 5 % 2 = 0 then 2 else 0) = 0
  rw [hD30, hD21]
  decide

lemma W_Z_four_zero : W_Z 4 0 = 8 := by
  have h3 := W_Z_three_zero
  have hd3 := defic_three
  unfold defic at hd3
  linarith

lemma W_Z_five_zero : W_Z 5 0 = 14 := by
  have h4 := W_Z_four_zero
  have hd4 := defic_four
  unfold defic at hd4
  linarith

lemma W_Z_six_zero : W_Z 6 0 = 28 := by
  have h5 := W_Z_five_zero
  have hd5 := defic_five
  unfold defic at hd5
  linarith

lemma S_seq_six : S_seq 6 = 24 := by
  unfold S_seq
  have h6 := W_Z_six_zero
  have hd5 := defic_five
  have hd4 := defic_four
  change W_Z 6 0 - 3 * defic 5 - 2 * defic 4 = 24
  linarith

lemma S_seq_exp_bound {k : ℕ} (hk : 6 ≤ k) : 3 * (2 : ℤ) ^ (k - 3) ≤ S_seq k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [S_seq_six]
    decide
  | succ k hk ih =>
    have hstep := S_seq_step (by omega : 5 ≤ k)
    have hpow : k + 1 - 3 = (k - 3) + 1 := by omega
    rw [hpow, pow_succ']
    linarith

lemma S_seq_le_W_Z {k : ℕ} (hk : 5 ≤ k) : S_seq k ≤ W_Z k 0 := by
  have h1 : 0 ≤ defic (k - 1) := defic_nonneg (by omega)
  have h2 : 0 ≤ defic (k - 2) := defic_nonneg (by omega)
  unfold S_seq
  linarith

theorem W_buf_exp_bound (k : ℕ) (hk : 1 ≤ k) : 3 * 2 ^ k ≤ 8 * W_buf k 0 := by
  suffices hZ : 3 * (2 : ℤ) ^ k ≤ 8 * W_Z k 0 by
    unfold W_Z at hZ
    exact_mod_cast hZ
  by_cases hk6 : k < 6
  · interval_cases k
    · rw [W_Z_one_zero]; decide
    · rw [W_Z_two_zero]; decide
    · rw [W_Z_three_zero]; decide
    · rw [W_Z_four_zero]; decide
    · rw [W_Z_five_zero]; decide
  · have hS := S_seq_exp_bound (by omega : 6 ≤ k)
    have hle := S_seq_le_W_Z (by omega : 5 ≤ k)
    have hpow : k = (k - 3) + 3 := by omega
    conv_lhs => rw [hpow, pow_add]
    norm_num
    linarith

end Erdos1
