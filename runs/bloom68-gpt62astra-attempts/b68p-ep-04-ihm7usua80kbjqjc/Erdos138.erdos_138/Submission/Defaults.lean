import Submission.Common

/-!
# A common default on the light rows of a family of words

Divide each light row's multiplicity by `L`, obtaining a weight `x ∈ [0,1]`.
For one word and one bit, use the exponential of (one quarter of the total
weight minus the weight assigned that bit). Its average over all defaults is
at most one, by factoring into two-term sums over the individual rows. Averaging
the sum of these exponentials gives one default that works for the whole family.
-/

namespace E138
open Finset

/-- The exponential estimate for one fair bit of weight `x`. -/
private theorem two_exp_le {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.exp (x / 4 - x) + Real.exp (x / 4) ≤ 2 := by
  have hd : Real.exp (-x) ≤ 1 - x / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos x)]
    calc
      1 ≤ (1 - x / 2) * (x + 1) := by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
      _ ≤ (1 - x / 2) * Real.exp x :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (by linarith)
  have h : Real.exp (-x) + 1 ≤ 2 * Real.exp (-(x / 4)) := by
    linarith [Real.one_sub_le_exp_neg (x / 4)]
  calc
    _ = (Real.exp (-x) + 1) * Real.exp (x / 4) := by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ 2 * Real.exp (-(x / 4)) * Real.exp (x / 4) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = 2 := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private noncomputable def deficit {Z : Type*} [Fintype Z] (q : Z → ℝ) (c : Z → Bool)
    (j : Bool) : ℝ := ∑ z, (q z / 4 - if c z = j then q z else 0)

/-- Sum the exponential over all defaults, with no independence assumption to discharge:
`Fintype.prod_sum` gives the exact factorization. -/
private theorem sum_exp_deficit_le {Z : Type*} [Fintype Z] [DecidableEq Z] (q : Z → ℝ)
    (hq : ∀ z, 0 ≤ q z ∧ q z ≤ 1) (j : Bool) :
    ∑ c : Z → Bool, Real.exp (deficit q c j) ≤ (Fintype.card (Z → Bool) : ℝ) := by
  classical
  let f (z : Z) (b : Bool) := Real.exp (q z / 4 - if b = j then q z else 0)
  have hf (z : Z) : ∑ b : Bool, f z b ≤ 2 := by
    rw [Fintype.sum_bool]
    cases j <;> simpa [f, add_comm] using two_exp_le (hq z).1 (hq z).2
  calc
    _ = ∑ c : Z → Bool, ∏ z, f z (c z) := by simp only [deficit, Real.exp_sum, f]
    _ = ∏ z, ∑ b, f z b := (Fintype.prod_sum f).symm
    _ ≤ ∏ _z : Z, (2 : ℝ) := prod_le_prod
      (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) (fun z _ => hf z)
    _ = _ := by simp

/-- One default bounds every deficit in a finite family, even with different weights
for different members. -/
private theorem exists_deficit_le {ι Z : Type*} [Fintype Z] (W : Finset ι) (q : ι → Z → ℝ)
    (hq : ∀ w ∈ W, ∀ z, 0 ≤ q w z ∧ q w z ≤ 1) {m : ℕ} (hW : W.card ≤ 2 ^ m) :
    ∃ c : Z → Bool, ∀ w ∈ W, ∀ j : Bool, deficit (q w) c j ≤ ((m + 1 : ℕ) : ℝ) := by
  classical
  let S (c : Z → Bool) (w : ι) (j : Bool) := Real.exp (deficit (q w) c j)
  have hav : ∑ c : Z → Bool, (∑ w ∈ W, ∑ j : Bool, S c w j) ≤
      ∑ _c : Z → Bool, (2 : ℝ) * W.card := by
    calc
      _ = ∑ w ∈ W, ∑ j : Bool, ∑ c : Z → Bool, S c w j := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _w ∈ W, ∑ _j : Bool, (Fintype.card (Z → Bool) : ℝ) :=
        sum_le_sum fun w hw => sum_le_sum fun j _ => sum_exp_deficit_le (q w) (hq w hw) j
      _ = _ := by simp; ring
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty hav
  refine ⟨c, fun w hw j => Real.exp_le_exp.mp ?_⟩
  calc
    S c w j ≤ ∑ b : Bool, S c w b := single_le_sum (fun _ _ => (Real.exp_pos _).le) (mem_univ j)
    _ ≤ ∑ w ∈ W, ∑ b : Bool, S c w b := single_le_sum (f := fun v => ∑ b : Bool, S c v b)
      (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) hw
    _ ≤ (2 : ℝ) * W.card := hc
    _ ≤ 2 * 2 ^ m := by gcongr; exact_mod_cast hW
    _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
    _ ≤ Real.exp 1 ^ (m + 1) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_one]

/-- Summing the sizes of a collection of fibers counts the corresponding times. -/
private theorem sum_freq_ite {k : ℕ} {Z : Type*} [Fintype Z] (w : Fin k → Z)
    (p : Z → Prop) [DecidablePred p] :
    (∑ z, if p z then freq w z else 0) = ct (fun t => p (w t)) := by
  classical
  rw [← sum_filter]
  calc
    _ = (univ.filter fun t => w t ∈ univ.filter p).card :=
      sum_card_fiberwise_eq_card_filter univ (univ.filter p) w
    _ = _ := by
      apply congrArg Finset.card
      ext t
      simp

/-- Finite, numeric form of the default lemma. `m` bounds the binary logarithm
of the number of words; `16 * L * (m+1) ≤ k` absorbs the simultaneous deficit. -/
theorem exists_defaults_of_le {k L m : ℕ} {Z : Type*} [Finite Z]
    (W : Finset (Fin k → Z)) (hW : W.card ≤ 2 ^ m) (hL : 0 < L)
    (hbudget : 16 * L * (m + 1) ≤ k) :
    ∃ c : Z → Bool, ∀ w ∈ W,
      k ≤ 2 * ct (fun t => freq w (w t) < L) → ∀ j : Bool,
        k ≤ 32 * ct (fun t => freq w (w t) < L ∧ c (w t) = j) := by
  classical
  let := Fintype.ofFinite Z
  let a (w : Fin k → Z) (z : Z) : ℕ := if freq w z < L then freq w z else 0
  let q (w : Fin k → Z) (z : Z) : ℝ := a w z / (L : ℝ)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hq (w : Fin k → Z) (_ : w ∈ W) (z : Z) : 0 ≤ q w z ∧ q w z ≤ 1 := by
    have ha : a w z ≤ L := by dsimp only [a]; split <;> omega
    exact ⟨div_nonneg (Nat.cast_nonneg _) hL'.le, (div_le_one hL').mpr (Nat.cast_le.mpr ha)⟩
  obtain ⟨c, hc⟩ := exists_deficit_le W q hq hW
  refine ⟨c, ?_⟩
  intro w hw hLight j
  let T := ct (fun t => freq w (w t) < L)
  let U := ct (fun t => freq w (w t) < L ∧ c (w t) = j)
  change k ≤ 2 * T at hLight
  change k ≤ 32 * U
  have ha : (∑ z, a w z) = T := sum_freq_ite w _
  have hb : (∑ z, if c z = j then a w z else 0) = U := by
    calc
      _ = ∑ z, if freq w z < L ∧ c z = j then freq w z else 0 := by
        apply sum_congr rfl
        intro z _
        by_cases h : c z = j <;> simp [a, h]
      _ = _ := sum_freq_ite w _
  have hu (z : Z) : (if c z = j then q w z else 0) =
      ((if c z = j then a w z else 0 : ℕ) : ℝ) / L := by
    by_cases h : c z = j <;> simp [h, q]
  have hqT : (∑ z, q w z) = (T : ℝ) / L := by
    simp only [q, ← sum_div, ← Nat.cast_sum, ha]
  have hqU : (∑ z, if c z = j then q w z else 0) = (U : ℝ) / L := by
    simp only [hu, ← sum_div, ← Nat.cast_sum, hb]
  have hd := hc w hw j
  rw [deficit, sum_sub_distrib, ← sum_div, hqT, hqU] at hd
  have hi : (T : ℝ) / 4 - U ≤ ((m + 1 : ℕ) : ℝ) * L := by
    apply (div_le_iff₀ hL').mp
    calc
      _ = (T : ℝ) / L / 4 - U / L := by ring
      _ ≤ _ := hd
  have ht : (k : ℝ) ≤ 2 * T := by exact_mod_cast hLight
  have hs : 16 * (L : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hbudget
  suffices (k : ℝ) ≤ 32 * U by exact_mod_cast this
  nlinarith only [ht, hs, hi, Nat.cast_nonneg (α := ℝ) U]

/-- The budget for `k = n^20`, `L = n^6` and at most `2^(n^11)` words.
This condition is independent of the row type. -/
theorem eventually_defaults_budget : ∀ᶠ n : ℕ in Filter.atTop,
    0 < n ^ 6 ∧ 16 * n ^ 6 * (n ^ 11 + 1) ≤ n ^ 20 := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with n hn
  have hn₀ : 0 < n := by omega
  have h₁ : 0 < n ^ 11 := pow_pos hn₀ _
  have h₃ : 32 ≤ n ^ 3 := (by norm_num : 32 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hn _)
  refine ⟨pow_pos hn₀ _, ?_⟩
  calc
    16 * n ^ 6 * (n ^ 11 + 1) ≤ 16 * n ^ 6 * (2 * n ^ 11) := Nat.mul_le_mul_left _ (by omega)
    _ = 32 * n ^ 17 := by ring
    _ ≤ n ^ 3 * n ^ 17 := Nat.mul_le_mul_right _ h₃
    _ = n ^ 20 := by ring

universe u

/-- Eventually, any family of at most `2^(n^11)` words on a finite row type
has one default supplying both bits sufficiently often on each word with at
least half its positions in light rows. -/
theorem eventually_exists_defaults : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (Z : Type u) [Finite Z] (W : Finset (Fin (n ^ 20) → Z)), W.card ≤ 2 ^ (n ^ 11) →
      ∃ c : Z → Bool, ∀ w ∈ W,
        n ^ 20 ≤ 2 * ct (fun t => freq w (w t) < n ^ 6) → ∀ j : Bool,
          n ^ 20 ≤ 32 * ct (fun t => freq w (w t) < n ^ 6 ∧ c (w t) = j) := by
  filter_upwards [eventually_defaults_budget] with n hn
  intro Z _ W hW
  exact exists_defaults_of_le W hW hn.1 hn.2

end E138
