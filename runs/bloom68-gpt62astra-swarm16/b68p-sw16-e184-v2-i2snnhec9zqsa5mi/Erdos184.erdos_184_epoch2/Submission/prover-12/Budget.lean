import FormalConjecturesUtil

/-! # Amortization for sparse separator steps and dense core steps -/

namespace EGBudget

/-- Dyadic level (shifted to count levels starting from 1). -/
def level (s : ℕ) : ℕ := s.log2 + 1

/-- The disposable per-vertex part of the budget. Going up a dyadic level adds at
least the inverse square of the upper level. -/
noncomputable def rate (s : ℕ) : ℝ := 1/2 - 1/(max 2 (level s) : ℕ)

/-- `credit s` is spent on exceptions or on cycles at halving steps only. -/
noncomputable def credit (s : ℕ) : ℝ := s * rate s

noncomputable def charge (s : ℕ) : ℝ := s / (level s : ℝ)^2

lemma level_pos (s : ℕ) : 0 < level s := Nat.succ_pos _

lemma level_mono : Monotone level := by
  intro x y h
  simp only [level, Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_monotone h) 1

lemma level_drop {t s : ℕ} (hs : 4 ≤ s) (ht : 2*t ≤ s) :
    max 2 (level t) ≤ level s - 1 := by
  have h0 : 3 ≤ level s := le_trans (show 3 ≤ level 4 by decide) (level_mono hs)
  by_cases h : t = 0
  · subst t; change max 2 1 ≤ level s - 1; omega
  · have h1 := level_mono ht
    dsimp only [level] at h1
    rw [Nat.log2_two_mul h] at h1
    dsimp only [level] at h0 ⊢
    omega

lemma rate_nonneg (s : ℕ) : 0 ≤ rate s := by
  unfold rate
  have h : (2 : ℝ) ≤ (max 2 (level s) : ℕ) := by exact_mod_cast le_max_left 2 (level s)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) h)

lemma rate_le_half (s : ℕ) : rate s ≤ 1/2 := by
  unfold rate; apply sub_le_self; positivity

lemma rate_mono : Monotone rate := by
  intro x y h
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le
  · exact_mod_cast (show 0 < max 2 (level x) by omega)
  · exact_mod_cast max_le_max_left 2 (level_mono h)

lemma credit_nonneg (s : ℕ) : 0 ≤ credit s := mul_nonneg (Nat.cast_nonneg _) (rate_nonneg _)
lemma credit_le_half (s : ℕ) : credit s ≤ s / 2 := by
  simpa [credit, div_eq_mul_inv] using mul_le_mul_of_nonneg_left (rate_le_half s) (Nat.cast_nonneg s (α := ℝ))
lemma charge_nonneg (s : ℕ) : 0 ≤ charge s := by unfold charge; positivity

/-- Amount released per vertex when all children are at most half as large as `s`. -/
lemma rate_add_inv_sq_le {s t : ℕ} (hs : 4 ≤ s) (ht : 2*t ≤ s) :
    rate t + 1/(level s : ℝ)^2 ≤ rate s := by
  have h3 : 3 ≤ level s := le_trans (show 3 ≤ level 4 by decide) (level_mono hs)
  have hp : 0 < level s - 1 := by omega
  have hq : 0 < max 2 (level t) := by omega
  have hle : ((max 2 (level t) : ℕ) : ℝ) ≤ (level s : ℝ) - 1 := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show max 2 (level t) + 1 ≤ level s by have := level_drop hs ht; omega)
  have h3' : (3:ℝ) ≤ (level s:ℝ) := by exact_mod_cast h3
  have hinv := one_div_le_one_div_of_le (by exact_mod_cast hq) hle
  have hpos : 0 < (level s : ℝ) - 1 := by linarith
  have hpos' : 0 < (level s : ℝ) := by linarith
  have hdiff : 1 / (level s : ℝ)^2 ≤ 1 / ((level s : ℝ) - 1) - 1 / (level s : ℝ) := calc
    _ ≤ 1 / ((level s : ℝ)*((level s : ℝ)-1)) :=
      one_div_le_one_div_of_le (mul_pos hpos' hpos) (by nlinarith)
    _ = _ := by field_simp [hpos.ne', hpos'.ne']; ring
  unfold rate
  rw [max_eq_right (show 2 ≤ level s by omega)]
  linarith

/-- Subadditivity of the credits over disjoint smaller regions. -/
lemma credit_pack {I : Type*} (A : Finset I) (sz : I → ℕ) {s : ℕ}
    (hs : ∑ i ∈ A, sz i ≤ s) : ∑ i ∈ A, credit (sz i) ≤ credit s := by
  calc
    ∑ i ∈ A, credit (sz i) ≤ ∑ i ∈ A, sz i * rate s := by
      apply Finset.sum_le_sum; intro i hi
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact rate_mono <| (Finset.single_le_sum (f := sz) (fun _ _ ↦ Nat.zero_le _) hi).trans hs
    _ = (∑ i ∈ A, (sz i : ℝ)) * rate s := (Finset.sum_mul ..).symm
    _ ≤ credit s := by apply mul_le_mul_of_nonneg_right _ (rate_nonneg s); exact_mod_cast hs

/-- The normalized halving cost can be charged in addition to ALL child credits. -/
lemma credit_split {I : Type*} (A : Finset I) (sz : I → ℕ) {s : ℕ} (hs : 4 ≤ s)
    (hsum : ∑ i ∈ A, sz i ≤ s) (hhalf : ∀ i ∈ A, 2*sz i ≤ s) :
    charge s + ∑ i ∈ A, credit (sz i) ≤ credit s := by
  let r : ℝ := rate s - 1/(level s : ℝ)^2
  have hr : 0 ≤ r := by
    have hx := rate_add_inv_sq_le (t := 0) hs (by omega)
    have hy := rate_nonneg 0
    dsimp [r]; linarith
  have hsum' : (∑ i ∈ A, (sz i : ℝ)) ≤ s := by exact_mod_cast hsum
  have hle : ∑ i ∈ A, credit (sz i) ≤ s * r := calc
    _ ≤ ∑ i ∈ A, sz i * r := by
      apply Finset.sum_le_sum; intro i hi
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact le_sub_iff_add_le.mpr (rate_add_inv_sq_le hs (hhalf i hi))
    _ = (∑ i ∈ A, (sz i : ℝ)) * r := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum' hr
  dsimp [charge,credit,r] at *
  linarith [show (s:ℝ) * (rate s - 1/(level s : ℝ)^2) = (s:ℝ) * rate s - s/(level s : ℝ)^2 by ring]

/-- Overall budget for an independently processed region of order `s`:
`z` vertices have been deferred (all undecomposed edges incident to them are
handled in one final step); `c` is the cost paid so far. Every dense peel is
allowed to defer `Q` vertices and spend `K` pieces per removed good vertex.
Halving steps have the supplemental cumulative allowance `credit s`. -/
structure Account (Q K s z c : ℕ) : Prop where
  marked_le : z ≤ s
  marked : (z : ℝ) ≤ (Q : ℝ) * ((s : ℝ) - (z : ℝ)) + credit s
  cost : (c : ℝ) ≤ (K : ℝ) * ((s : ℝ) - (z : ℝ)) + credit s

namespace Account

/-- Terminating the small base case at a fixed absolute cost per vertex. -/
lemma stop (Q : ℕ) {K s c : ℕ} (hc : c ≤ K*s) : Account Q K s 0 c := by
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · simp only [Nat.cast_zero, sub_zero]; positivity [credit_nonneg s]
  · simp only [Nat.cast_zero, sub_zero]
    have h : (c : ℝ) ≤ K*(s:ℝ) := by exact_mod_cast hc
    linarith [credit_nonneg s]

/-- Smaller actual cardinalities, e.g. if unions collapse repeated descriptors. -/
lemma mono {Q K s z c z' c' : ℕ} (a : Account Q K s z c)
    (hz : z' ≤ z) (hc : c' ≤ c) : Account Q K s z' c' := by
  have hz' : (z' : ℝ) ≤ z := by exact_mod_cast hz
  have hc' : (c' : ℝ) ≤ c := by exact_mod_cast hc
  have hd : (s : ℝ) - z ≤ s - (z' : ℝ) := by linarith
  exact ⟨hz.trans a.marked_le,
    hz'.trans (a.marked.trans (add_le_add (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg Q)) le_rfl)),
    hc'.trans (a.cost.trans (add_le_add (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg K)) le_rfl))⟩

/-- Remove `good` paid vertices and `mid` marked vertices, and continue with a
residual region of order at most `s-good-mid` (no factor-two shrink required). -/
lemma peel {Q K s r good mid spend z c : ℕ} (a : Account Q K r z c)
    (hmass : r+good+mid ≤ s) (hm : mid ≤ Q*good) (hp : spend ≤ K*good) :
    Account Q K s (mid+z) (spend+c) := by
  have hcr : credit r ≤ credit s := by
    have h' := credit_pack ({()} : Finset Unit) (fun _ ↦ r) (s := s)
    simpa using h' (by simp; omega)
  have hsR : (r:ℝ)+good+mid ≤ s := by exact_mod_cast hmass
  have hmR : (mid:ℝ) ≤ (Q:ℝ)*good := by exact_mod_cast hm
  have hpR : (spend:ℝ) ≤ (K:ℝ)*good := by exact_mod_cast hp
  have hd : (r:ℝ) - z + good ≤ s - (mid+z : ℝ) := by linarith
  refine ⟨by have := a.marked_le; omega, ?_, ?_⟩ <;> push_cast
  · have ht := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg Q)
    linarith [a.marked]
  · have ht := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg K)
    linarith [a.cost]

/-- Summation of independent recursively obtained certificates on disjoint
smaller regions, with one splitter-level charge for new bad vertices and pieces. -/
lemma split {I : Type*} (A : Finset I) {Q K s newZ spend : ℕ} {size z c : I → ℕ}
    (hs : 4 ≤ s) (hmass : newZ + ∑ i ∈ A, size i ≤ s)
    (hd : ∀ i ∈ A, 2*size i ≤ s)
    (hm : (newZ : ℝ) ≤ charge s) (hp : (spend : ℝ) ≤ charge s)
    (ha : ∀ i ∈ A, Account Q K (size i) (z i) (c i)) :
    Account Q K s (newZ + ∑ i ∈ A, z i) (spend + ∑ i ∈ A, c i) := by
  have hz := Finset.sum_le_sum (fun i hi ↦ (ha i hi).marked_le)
  refine ⟨by omega, ?_, ?_⟩
  all_goals
    have hs0 : ∑ i ∈ A, size i ≤ s := by omega
    have hcr := credit_split A size hs hs0 hd
    have hs' : (newZ : ℝ) + (∑ i ∈ A, (size i:ℝ)) ≤ s := by exact_mod_cast hmass
    have hsum : (∑ i ∈ A, ((size i:ℝ)-(z i:ℝ))) ≤ s-((newZ:ℝ)+∑ i ∈ A, (z i:ℝ)) := by
      rw [Finset.sum_sub_distrib]; linarith
    push_cast
  · have hz' := Finset.sum_le_sum (fun i hi ↦ (ha i hi).marked)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hz'
    have h := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg Q)
    linarith
  · have hc' := Finset.sum_le_sum (fun i hi ↦ (ha i hi).cost)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hc'
    have h := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg K)
    linarith

/-- A definite positive fraction of the vertices have *not* been marked. -/
lemma paid_fraction {Q K s z c : ℕ} (a : Account Q K s z c) :
    s ≤ (2*(Q+1)) * (s-z) := by
  have hz := a.marked
  have hcred := credit_le_half s
  have hr : (s:ℝ) ≤ (2*((Q:ℝ)+1)) * (s-z : ℝ) := by linarith
  rw [← Nat.cast_sub a.marked_le] at hr
  exact_mod_cast hr

lemma strict {Q K s z c : ℕ} (a : Account Q K s z c) (hs : s ≠ 0) : z < s := by
  apply lt_of_le_of_ne a.marked_le
  rintro rfl
  simpa [hs] using a.paid_fraction

/-- An `A*s` final (e.g. bipartite) cost and induction on the deferred vertices
are compatible with one universal linear coefficient. -/
lemma close {Q K s z c : ℕ} (a : Account Q K s z c) (A : ℕ) :
    c + A*s + ((K+A+1)*(2*(Q+1)))*z ≤ ((K+A+1)*(2*(Q+1)))*s := by
  have hs := a.marked_le
  have hr : (s:ℝ)-z ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) z]
  have hc : c ≤ (K+1)*s := by
    have hz := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) K)
    have h : (c:ℝ) ≤ ((K:ℝ)+1)*s := by linarith [a.cost, credit_le_half s, Nat.cast_nonneg (α := ℝ) s]
    exact_mod_cast h
  have h1 := Nat.mul_le_mul_left (K+A+1) a.paid_fraction
  have h2 : c+A*s ≤ (K+A+1)*s := by calc
    _ ≤ (K+1)*s + A*s := Nat.add_le_add_right hc _
    _ = _ := by ring
  rw [← mul_assoc] at h1
  calc
    _ ≤ (K+A+1)*(2*(Q+1))*(s-z) + ((K+A+1)*(2*(Q+1)))*z :=
      Nat.add_le_add_right (h2.trans h1) _
    _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel hs]

end Account
end EGBudget
