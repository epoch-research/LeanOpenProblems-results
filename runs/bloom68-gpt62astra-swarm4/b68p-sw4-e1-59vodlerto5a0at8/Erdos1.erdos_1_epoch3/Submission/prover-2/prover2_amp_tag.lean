import FormalConjecturesUtil

/-! Odd cyclic unit-cube scalar tag. Starting at the only rational coefficient
`r`, traverse the integer coefficients `p 0, q 0, p 1, q 1, ...`.
On traversing the cycle all outputs current + previous / 2 are in (-1,1).
Then the sum of the input coefficients is in (-1,1), and sum zero forces all
coefficients zero. -/

namespace OddTag
open Finset

def prev (r : ℚ) (q : ℕ → ℤ) : ℕ → ℚ
  | 0 => r
  | k+1 => q k

private lemma pair_sign (x : ℚ) (p q : ℤ) (hx : 0 ≤ x)
    (hp : |(p:ℚ)+x/2|<1) (hq : |(q:ℚ)+(p:ℚ)/2|<1) :
    p ≤ 0 ∧ 0 ≤ q := by
  have h₁ : (p:ℚ) < 1 := by linarith [(abs_lt.mp hp).2]
  have h₂ : p < (1:ℤ) := by exact_mod_cast h₁
  have h₃ : (p:ℚ) ≤ 0 := by exact_mod_cast (show p ≤ 0 by omega)
  have h₄ : -(1:ℚ) < q := by linarith [(abs_lt.mp hq).1]
  have h₅ : -(1:ℤ) < q := by exact_mod_cast h₄
  omega

private lemma pair_bds (x : ℚ) (p q : ℤ) (hl : 0 ≤ x) (hu : x ≤ 1)
    (hp : |(p:ℚ)+x/2|<1) (hq : |(q:ℚ)+(p:ℚ)/2|<1) :
    -1 ≤ p ∧ p ≤ 0 ∧ 0 ≤ q ∧ q ≤ 1 ∧ p + q ≤ 0 ∧ (x = 0 → p = 0 ∧ q = 0) := by
  obtain ⟨hps,hqs⟩ := pair_sign x p q hl hp hq
  have h₁ : -(2:ℚ) < p := by linarith [(abs_lt.mp hp).1]
  have h₂ : -(2:ℤ) < p := by exact_mod_cast h₁
  have h₃ : -(1:ℚ) ≤ p := by exact_mod_cast (show -(1:ℤ) ≤ p by omega)
  have h₄ : (q:ℚ) < 2 := by linarith [(abs_lt.mp hq).2]
  have h₅ : q < (2:ℤ) := by exact_mod_cast h₄
  have zp : p = 0 → q = 0 := by
    intro h; subst p
    have h₆ : (q:ℚ) < 1 := by simpa using (abs_lt.mp hq).2
    have h₇ : q < (1:ℤ) := by exact_mod_cast h₆
    omega
  refine ⟨by omega, hps, hqs, by omega, by by_cases p = 0 <;> omega, ?_⟩
  intro h; subst x
  have h₆ : -(1:ℚ) < p := by simpa using (abs_lt.mp hp).1
  have h₇ : -(1:ℤ) < p := by exact_mod_cast h₆
  have h₈ : p=0 := by omega
  exact ⟨h₈, zp h₈⟩

private lemma tag_pos (h : ℕ) (r : ℚ) (p q : ℕ → ℤ) (hr : 0 ≤ r)
    (hp : ∀ i < h, |(p i:ℚ) + prev r q i / 2| < 1)
    (hq : ∀ i < h, |(q i:ℚ) + (p i:ℚ) / 2| < 1)
    (hc : |r + prev r q h / 2| < 1) :
    |r + ((∑ i ∈ range h, (p i + q i) : ℤ) : ℚ)| < 1 ∧
    (r + ((∑ i ∈ range h, (p i + q i) : ℤ) : ℚ) = 0 → r = 0 ∧ ∀ i < h, p i = 0 ∧ q i = 0) := by
  have ps (i) (hi : i ≤ h) : 0 ≤ prev r q i := by
    induction i with
    | zero => exact hr
    | succ i ih =>
      change (0:ℚ) ≤ (q i:ℚ)
      exact_mod_cast (pair_sign _ _ _ (ih (by omega)) (hp _ (by omega)) (hq _ (by omega))).2
  have hr' : r < 1 := by linarith [(abs_lt.mp hc).2, ps h le_rfl]
  have pb (i) (hi : i ≤ h) : prev r q i ≤ 1 := by
    induction i with
    | zero => exact hr'.le
    | succ i ih =>
      change (q i:ℚ) ≤ 1
      exact_mod_cast (pair_bds _ _ _ (ps i (by omega)) (ih (by omega)) (hp _ (by omega)) (hq _ (by omega))).2.2.2.1
  have hlp (i) (hi : i < h) := pair_bds _ _ _ (ps i (by omega)) (pb i (by omega)) (hp i hi) (hq i hi)
  let e : ℕ → ℤ := Nat.rec 1 (fun i _ => q i)
  have he (i) (hi : i < h) : -e i ≤ p i := by
    cases i with
    | zero => exact (hlp 0 hi).1
    | succ i =>
      change -q i ≤ p (i+1)
      obtain ⟨a,_,_,_,_,b⟩ := hlp (i+1) hi
      have h₀ := (hlp i (by omega)).2.2.1
      by_cases h₁ : q i = 0
      · have h₂ : prev r q (i+1) = 0 := by simp [prev, h₁]
        have h₃ := (b h₂).1
        omega
      · omega
  have lo (j) (hj : j ≤ h) : e j - 1 ≤ ∑ i ∈ range j, (p i + q i) := by
    induction j with
    | zero => simp [e]
    | succ j ih =>
      rw [sum_range_succ]
      change q j - 1 ≤ _
      linarith [ih (by omega), he j (by omega)]
  have hrz (hz : r = 0) (j) (hj : j ≤ h) : prev r q j = 0 := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      change (q j:ℚ) = 0
      exact_mod_cast ((hlp j (by omega)).2.2.2.2.2 (ih (by omega))).2
  have zeros (hz : r = 0) (i) (hi : i < h) := (hlp i hi).2.2.2.2.2 (hrz hz i hi.le)
  by_cases hz : r = 0
  · have es : ∑ i ∈ range h, (p i + q i) = 0 := by
      apply sum_eq_zero; intro i hi
      obtain ⟨a,b⟩ := zeros hz i (mem_range.mp hi)
      simp [a,b]
    exact ⟨by simp [hz,es], fun _ => ⟨hz,zeros hz⟩⟩
  have hr'' : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have el : 0 ≤ e h := by
    cases h with
    | zero => simp [e]
    | succ j => exact (hlp j (by omega)).2.2.1
  have ls : -(1:ℤ) ≤ ∑ i ∈ range h, (p i + q i) := by linarith [lo h le_rfl]
  have us : ∑ i ∈ range h, (p i + q i) ≤ 0 :=
    sum_nonpos fun i hi => (hlp i (mem_range.mp hi)).2.2.2.2.1
  rcases (show (∑ i ∈ range h, (p i + q i)) = -1 ∨ (∑ i ∈ range h, (p i + q i)) = 0 by omega) with h₁|h₁
  all_goals rw [h₁]; push_cast; constructor
  all_goals first | apply abs_lt.mpr; constructor <;> linarith | intro hc; exfalso; linarith

theorem tag (h : ℕ) (r : ℚ) (p q : ℕ → ℤ)
    (hp : ∀ i < h, |(p i:ℚ) + prev r q i / 2| < 1)
    (hq : ∀ i < h, |(q i:ℚ) + (p i:ℚ) / 2| < 1)
    (hc : |r + prev r q h / 2| < 1) :
    |r + ((∑ i ∈ range h, (p i + q i) : ℤ) : ℚ)| < 1 ∧
    (r + ((∑ i ∈ range h, (p i + q i) : ℤ) : ℚ) = 0 → r = 0 ∧ ∀ i < h, p i = 0 ∧ q i = 0) := by
  by_cases hr : 0 ≤ r
  · exact tag_pos _ _ _ _ hr hp hq hc
  have hh (i) : prev (-r) (fun j => -q j) i = -prev r q i := by cases i <;> simp [prev]
  have n (x y : ℚ) : |-x + -y / 2| = |x+y/2| := by rw [show -x + -y / 2 = -(x+y/2) by ring,abs_neg]
  obtain ⟨a,b⟩ := tag_pos h (-r) (fun i => -p i) (fun i => -q i) (by linarith)
    (fun i hi => by simpa only [Int.cast_neg, hh, n] using hp i hi)
    (fun i hi => by simpa only [Int.cast_neg, n] using hq i hi)
    (by simpa only [hh,n] using hc)
  simp_rw [← neg_add, sum_neg_distrib, Int.cast_neg, ← neg_add, abs_neg] at a b
  exact ⟨a, fun ht => by simpa using b (by simp at ht ⊢; linarith)⟩

#print axioms tag
end OddTag
