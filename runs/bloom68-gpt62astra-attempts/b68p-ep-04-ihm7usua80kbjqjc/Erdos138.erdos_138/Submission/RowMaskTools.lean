import Mathlib

/-!
# Counting good Bernoulli tables in a single row

A table takes values in `Fin m`; only zero is marked, so the marking probability
is `1/m`. The lower tail uses the exponential moment at `-1`. For the upper
moment of marks we use base `m`, which costs at most a factor of two per key.
All expectations below are written as unnormalized finite sums.
-/

namespace E138.RowMaskTools
open Finset

/-- Mark zero in a uniform `Fin m` coordinate. -/
def mark {m : ℕ} [NeZero m] (a : Fin m) : Bool := decide (a = 0)

/-- Number of keys in `s` carrying the specified bit. -/
def hits {m : ℕ} [NeZero m] {U : Type*} (s : Finset U) (t : U → Fin m) (b : Bool) : ℕ :=
  (s.filter fun u => mark (t u) = b).card

/-- The tables satisfying every test in one row. -/
noncomputable def goodTables {m : ℕ} [NeZero m] {U : Type*} [Fintype U] [DecidableEq U]
    (L : ℕ) (H : Finset (Finset U)) : Finset (U → Fin m) := by
  classical exact univ.filter fun t => ∀ h ∈ H, ∀ b : Bool, L ≤ 32 * m * hits h t b

@[simp] theorem mem_goodTables {m : ℕ} [NeZero m] {U : Type*} [Fintype U] [DecidableEq U]
    {L : ℕ} {H : Finset (Finset U)} {t : U → Fin m} :
    t ∈ goodTables L H ↔ ∀ h ∈ H, ∀ b : Bool, L ≤ 32 * m * hits h t b := by
  classical simp [goodTables]

private theorem sum_single_factor {m : ℕ} (x : Fin m) (v : ℝ) :
    (∑ a : Fin m, if a = x then v else 1) = (m : ℝ) - 1 + v := by
  have h (a : Fin m) : (if a = x then v else 1) = 1 + (if a = x then v - 1 else 0) := by
    by_cases ha : a = x <;> simp [ha]
  simp_rw [h, sum_add_distrib]
  simp
  ring

/-- Tensorize a one-coordinate moment bound on a specified set of keys. -/
private theorem sum_pow_hits_le {m : ℕ} [NeZero m] {U : Type*} [Fintype U] [DecidableEq U]
    (h : Finset U) (b : Bool) {v q : ℝ} (hv : 0 ≤ v)
    (h₁ : (∑ a : Fin m, if mark a = b then v else 1) ≤ (m : ℝ) * q) :
    ∑ t : U → Fin m, v ^ hits h t b ≤ (Fintype.card (U → Fin m) : ℝ) * q ^ h.card := by
  classical
  let f (u : U) (a : Fin m) : ℝ := if u ∈ h then (if mark a = b then v else 1) else 1
  have hf (t : U → Fin m) : (∏ u, f u (t u)) = v ^ hits h t b := by
    dsimp only [f]
    rw [Fintype.prod_ite_mem, ← prod_filter]
    simp [hits]
  calc
    _ = ∏ u, ∑ a, f u a := by simp_rw [← hf]; exact (Fintype.prod_sum f).symm
    _ ≤ ∏ u : U, (m : ℝ) * (if u ∈ h then q else 1) := by
      apply prod_le_prod
      · intro u _; apply sum_nonneg; intro a _; dsimp [f]; split_ifs <;> positivity
      · intro u _; by_cases hu : u ∈ h
        · simpa [f, hu] using h₁
        · simp [f, hu]
    _ = _ := by rw [prod_mul_distrib, Fintype.prod_ite_mem]; simp

private theorem exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Real.add_one_le_exp 1]

/-- Both bits have probability at least `1/m`. Thus the one-coordinate moment
at `-1` is at most `exp(-1/(2*m))`. -/
private theorem lower_single {m : ℕ} [NeZero m] (hm : 2 ≤ m) (b : Bool) :
    (∑ a : Fin m, if mark a = b then Real.exp (-1) else 1) ≤
      (m : ℝ) * Real.exp (-(1 / (2 * (m : ℝ)))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hw : ∃ x : Fin m, mark x = b := by
    cases b with
    | false => exact ⟨⟨1, by omega⟩, by simp [mark, Fin.ext_iff]⟩
    | true => exact ⟨0, by simp [mark]⟩
  obtain ⟨x, hx⟩ := hw
  have hx' : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp
  calc
    _ ≤ ∑ a : Fin m, if a = x then Real.exp (-1) else 1 := by
      apply sum_le_sum; intro a _
      by_cases ha : a = x
      · simp [ha, hx]
      · simp only [ha, if_false]; split_ifs <;> linarith [exp_neg_one_le_half]
    _ = (m : ℝ) - 1 + Real.exp (-1) := sum_single_factor ..
    _ ≤ (m : ℝ) * (1 - 1 / (2 * (m : ℝ))) := by rw [mul_sub, mul_one, hx']; linarith [exp_neg_one_le_half]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) hm'.le

private theorem sum_exp_deficit_le {m : ℕ} [NeZero m] {U : Type*} [Fintype U] [DecidableEq U]
    (hm : 2 ≤ m) (h : Finset U) (b : Bool) :
    ∑ t : U → Fin m, Real.exp ((h.card : ℝ) / (2 * m) - hits h t b) ≤
      (Fintype.card (U → Fin m) : ℝ) := by
  classical
  have hs := sum_pow_hits_le h b (Real.exp_pos (-1)).le (lower_single hm b)
  calc
    _ = Real.exp ((h.card : ℝ) / (2 * m)) * ∑ t : U → Fin m, Real.exp (-1) ^ hits h t b := by
      rw [mul_sum]; apply sum_congr rfl; intro t _
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((h.card : ℝ) / (2 * m)) *
        ((Fintype.card (U → Fin m) : ℝ) * Real.exp (-(1 / (2 * (m : ℝ)))) ^ h.card) :=
      mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
      have hz : (h.card : ℝ) / (2 * m) + h.card * -(1 / (2 * (m : ℝ))) = 0 := by ring
      rw [hz, Real.exp_zero, mul_one]

/-- Under the row budget, at least half the tables satisfy all the row tests:
`(card all) ≤ 2 * (card good)`. There is no dependence on the number of rows. -/
theorem half_goodTables {m r L : ℕ} [NeZero m] {U : Type*} [Fintype U] [DecidableEq U]
    (hm : 2 ≤ m) (hbudget : 32 * m * (r + 2) ≤ L) (H : Finset (Finset U))
    (hH : H.card ≤ 2 ^ r) (hlen : ∀ h ∈ H, L ≤ 2 * h.card) :
    Fintype.card (U → Fin m) ≤ 2 * (goodTables (m := m) L H).card := by
  classical
  let G := goodTables (m := m) L H
  let B : Finset (U → Fin m) := univ \ G
  let f (t : U → Fin m) (h : Finset U) (b : Bool) :=
    Real.exp ((h.card : ℝ) / (2 * m) - hits h t b)
  let S (t : U → Fin m) := ∑ h ∈ H, ∑ b : Bool, f t h b
  have hav : ∑ t, S t ≤ (H.card : ℝ) * (2 * (Fintype.card (U → Fin m) : ℝ)) := calc
    _ = ∑ h ∈ H, ∑ b : Bool, ∑ t : U → Fin m, f t h b := by
      dsimp only [S]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _h ∈ H, ∑ _b : Bool, (Fintype.card (U → Fin m) : ℝ) :=
      sum_le_sum fun h _ => sum_le_sum fun b _ => sum_exp_deficit_le hm h b
    _ = _ := by simp
  have hfail (t : U → Fin m) (ht : t ∈ B) : (4 : ℝ) * 2 ^ r ≤ S t := by
    have ht' : t ∉ goodTables L H := (mem_sdiff.mp ht).2
    rw [mem_goodTables] at ht'
    push Not at ht'
    obtain ⟨h, hh, b, hb⟩ := ht'
    have h₁ : 32 * (m : ℝ) * ((r : ℝ) + 2) ≤ L := by exact_mod_cast hbudget
    have h₂ : 32 * (m : ℝ) * (hits h t b : ℝ) < L := by exact_mod_cast hb
    have h₃ : (L : ℝ) ≤ 2 * (h.card : ℝ) := by exact_mod_cast hlen h hh
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have he : ((r + 2 : ℕ) : ℝ) ≤ (h.card : ℝ) / (2 * m) - hits h t b := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      push_cast
      nlinarith only [h₁, h₂, h₃, Nat.cast_nonneg (α := ℝ) h.card]
    calc
      _ = (2 : ℝ) ^ (r + 2) := by rw [pow_add]; ring
      _ ≤ Real.exp 1 ^ (r + 2) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ = Real.exp ((r + 2 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ f t h b := Real.exp_le_exp.mpr he
      _ ≤ ∑ j : Bool, f t h j := single_le_sum (f := f t h) (fun _ _ => (Real.exp_pos _).le) (mem_univ b)
      _ ≤ S t := single_le_sum (f := fun v => ∑ j : Bool, f t v j)
        (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) hh
  have hbad : (B.card : ℝ) * (4 * 2 ^ r) ≤ (2 : ℝ) ^ r * (2 * (Fintype.card (U → Fin m) : ℝ)) := calc
    _ = ∑ _t ∈ B, (4 : ℝ) * 2 ^ r := by simp
    _ ≤ ∑ t ∈ B, S t := sum_le_sum hfail
    _ ≤ ∑ t, S t := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun t _ _ => sum_nonneg fun h _ => sum_nonneg fun b _ => (Real.exp_pos _).le)
    _ ≤ _ := hav.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hH) (by positivity))
  have h₂ : (2 : ℝ) ^ r * (2 * B.card) ≤ (2 : ℝ) ^ r * (Fintype.card (U → Fin m) : ℝ) := by
    nlinarith only [hbad]
  have hhalf : 2 * B.card ≤ Fintype.card (U → Fin m) := by
    exact_mod_cast (le_of_mul_le_mul_left h₂ (by positivity))
  have heq : B.card + G.card = Fintype.card (U → Fin m) :=
    card_sdiff_add_card_eq_card (subset_univ G)
  change _ ≤ 2 * G.card
  omega

private theorem sum_pow_marked_le {m : ℕ} [NeZero m] {U : Type*} [Fintype U] [DecidableEq U]
    (h : Finset U) : ∑ t : U → Fin m, m ^ hits h t true ≤ Fintype.card (U → Fin m) * 2 ^ h.card := by
  have h₁ : (∑ a : Fin m, if mark a = true then (m : ℝ) else 1) ≤ (m : ℝ) * 2 := by
    simp only [mark, decide_eq_true_eq]
    rw [sum_single_factor]; linarith
  exact_mod_cast sum_pow_hits_le h true (Nat.cast_nonneg (α := ℝ) m) h₁

/-- Restrict the positive moment to a family of density at least one half.
For a nonempty set of keys, pay the conditioning cost using `2 ≤ 2^h.card`;
for the empty set, no conditioning cost is incurred. -/
theorem restricted_moment {m : ℕ} [NeZero m] {U : Type*} [Fintype U] [DecidableEq U]
    (G : Finset (U → Fin m)) (hG : Fintype.card (U → Fin m) ≤ 2 * G.card) (h : Finset U) :
    ∑ t ∈ G, m ^ hits h t true ≤ G.card * 4 ^ h.card := by
  classical
  by_cases he : h = ∅
  · simp [he, hits]
  have hc : 1 ≤ h.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have h₂ : 2 ≤ 2 ^ h.card := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hc
  calc
    _ ≤ ∑ t : U → Fin m, m ^ hits h t true := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ ≤ _ := sum_pow_marked_le h
    _ ≤ (2 * G.card) * 2 ^ h.card := Nat.mul_le_mul_right _ hG
    _ ≤ (2 ^ h.card * G.card) * 2 ^ h.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂)
    _ = _ := by rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow]; ring

end E138.RowMaskTools
