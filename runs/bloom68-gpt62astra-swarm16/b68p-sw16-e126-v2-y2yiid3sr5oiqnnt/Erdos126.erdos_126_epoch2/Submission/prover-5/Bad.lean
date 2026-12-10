import Submission.PolyBase

/-! # Exceptional neighborhoods for the signed congruence kernel

Fix a prime `p` and a positive pivot `x`. If all points of a finite set are
congruent to `-x` modulo `p^t` but `p^t ∤ 2*x`, their same-residue and
opposite-residue counts give a signed energy of exactly the cardinality
squared at this level. Summing over all such levels of the kernel bounds the
number of points on which `v_p(x+b)` exceeds `v_p(2*x)` by a prescribed
amount.
-/

namespace Erdos126.Poly

open Finset Real Classical

private def blevel (q : ℕ) (B : Finset ℕ) : ℝ := ∑ a ∈ B, ∑ b ∈ B, lev q a b

private lemma blevel_eq_sq (q x : ℕ) (B : Finset ℕ)
    (hx : ¬ q ∣ 2*x) (hflat : ∀ a ∈ B, q ∣ x+a) : blevel q B = (B.card:ℝ)^2 := by
  have hl (a : ℕ) (ha : a ∈ B) (b : ℕ) (hb : b ∈ B) : lev q a b = 1 := by
    have had := hflat a ha
    have hbd := hflat b hb
    have hsame : Nat.ModEq q a b := Nat.ModEq.add_left_cancel' x <|
      (Nat.modEq_zero_iff_dvd.mpr had).trans (Nat.modEq_zero_iff_dvd.mpr hbd).symm
    have hop : ¬ q ∣ a+b := by
      intro hab
      apply hx
      have h : q ∣ 2*x + (a+b) := by
        rw [show 2*x + (a+b) = (x+a)+(x+b) by ring]; exact dvd_add had hbd
      exact (Nat.dvd_add_left hab).1 h
    simp [lev, hsame, hop]
  calc
    _ = ∑ a ∈ B, ∑ _b ∈ B, (1:ℝ) := by
      apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb; exact hl a ha b hb
    _ = _ := by simp [sq]

private lemma energy_as_levels (B : Finset ℕ) (p M : ℕ) :
    energy B p M = (∑ i ∈ range (cut p M), blevel (p^(i+1)) B) * log p := by
  unfold energy ker blevel
  rw [sum_mul]
  simp_rw [sum_mul]
  calc
    _ = ∑ a ∈ B, ∑ i ∈ range (cut p M), ∑ b ∈ B, lev (p ^ (i + 1)) a b * log p := by
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := sum_comm

/-- The product of an exceptional neighborhood's cardinality and its minimum
excess is at most the per-point energy budget. -/
lemma exceptional_card_bound (A S : Finset ℕ) (M x p : ℕ) (E : ℝ)
    (hpos : ∀ a ∈ A, 0 < a) (hM : ∀ a ∈ A, a ≤ M)
    (hx : x ∈ A) (hp : p ∈ S) (hS : ∀ q ∈ S, Nat.Prime q) (hE : 0 < E)
    (hlevel : ∀ m : ℕ, 0 < m → ∀ B : Finset ℕ, 0 ≤ ∑ a ∈ B, ∑ b ∈ B, lev m a b)
    (hbudget : ∀ B ⊆ A, ∑ q ∈ S, energy B q M ≤ (B.card:ℝ) * (S.card:ℝ) * ht M) :
    ((A.filter (fun b => wt p (2*x) + E < wt p (x+b))).card:ℝ) * E ≤ (S.card:ℝ) * ht M := by
  let B := A.filter (fun b => wt p (2*x) + E < wt p (x+b))
  change (B.card:ℝ) * E ≤ _
  have hB : B ⊆ A := filter_subset _ _
  have h0 := hpos x hx
  have hMpos : 0 < M := lt_of_lt_of_le h0 (hM _ hx)
  have hH : 0 < ht M := log_pos (by exact_mod_cast (show 1 < 2*M by omega))
  by_cases hne : B.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hp' := hS p hp
  have hlp : 0 < log (p:ℝ) := log_pos (by exact_mod_cast hp'.one_lt)
  have hBp : 0 < (B.card:ℝ) := by exact_mod_cast (card_pos.mpr hne)
  obtain ⟨bmin, hb, hmin⟩ := B.exists_min_image (fun b => (x+b).factorization p) hne
  let s : ℕ := (2*x).factorization p
  let t : ℕ := (x+bmin).factorization p
  have hgap : (s:ℝ)*log p + E < (t:ℝ)*log p := (mem_filter.mp hb).2
  have hst : s ≤ t := by
    by_contra! ht
    have := mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ s by exact_mod_cast ht.le) hlp.le
    linarith
  have htcut : t ≤ cut p M := by
    apply Nat.le_log_of_pow_le hp'.one_lt
    apply le_trans (Nat.le_of_dvd (show 0 < x+bmin by omega) ?_)
    · have h1 := hM bmin (hB hb); have h2 := hM x hx; omega
    · exact (hp'.pow_dvd_iff_le_factorization (show x+bmin ≠ 0 by omega)).2 (le_refl _)
  have hlarge (i : ℕ) (hi : i ∈ Ico s t) : blevel (p^(i+1)) B = (B.card:ℝ)^2 := by
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
    apply blevel_eq_sq _ x _
    · rw [hp'.pow_dvd_iff_le_factorization (show 2*x ≠ 0 by omega)]
      change ¬ i+1 ≤ s
      omega
    · intro b hb'
      rw [hp'.pow_dvd_iff_le_factorization (show x+b ≠ 0 by omega)]
      exact le_trans (show i+1 ≤ t by omega) (hmin b hb')
  have hlevels : ↑(t-s) * (B.card:ℝ)^2 ≤ ∑ i ∈ range (cut p M), blevel (p^(i+1)) B := by
    calc
      _ = ∑ _i ∈ Ico s t, (B.card:ℝ)^2 := by simp
      _ = ∑ i ∈ Ico s t, blevel (p^(i+1)) B := sum_congr rfl fun i hi => (hlarge i hi).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi; exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 htcut)
        · intro i _ _; exact hlevel _ (pow_pos hp'.pos _) B
  have hbudget' : energy B p M ≤ (B.card:ℝ) * (S.card:ℝ) * ht M := by
    refine le_trans (single_le_sum (s := S) (f := fun q => energy B q M) ?_ hp) (hbudget B hB)
    intro q hq
    rw [energy_as_levels]
    exact mul_nonneg (sum_nonneg fun i _ => hlevel _ (pow_pos (hS _ hq).pos _) B) (log_natCast_nonneg q)
  have htotal := (mul_le_mul_of_nonneg_right hlevels hlp.le).trans (energy_as_levels B p M ▸ hbudget')
  have hgb : E ≤ ((t-s : ℕ):ℝ) * log p := by rw [Nat.cast_sub hst]; linarith
  apply (mul_le_mul_iff_right₀ hBp).mp
  calc
    _ ≤ (B.card:ℝ) * ((B.card:ℝ) * (((t-s:ℕ):ℝ) * log p)) := by gcongr
    _ = ((t-s : ℕ):ℝ) * (B.card:ℝ)^2 * log p := by ring
    _ ≤ _ := by simpa only [mul_assoc] using htotal

/-- At most `K * S.card` possible partners have a valuation logarithm above
the baseline by more than `ht M / K` for a given pivot and prime. -/
lemma exception_card (A S : Finset ℕ) (M K x p : ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hM : ∀ a ∈ A, a ≤ M) (hK : 0 < K)
    (hx : x ∈ A) (hp : p ∈ S) (hS : ∀ q ∈ S, Nat.Prime q)
    (hlevel : ∀ m : ℕ, 0 < m → ∀ B : Finset ℕ, 0 ≤ ∑ a ∈ B, ∑ b ∈ B, lev m a b)
    (hbudget : ∀ B ⊆ A, ∑ q ∈ S, energy B q M ≤ (B.card:ℝ) * (S.card:ℝ) * ht M) :
    (A.filter (Exc M K p x)).card ≤ S.card*K := by
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hK
  have hMp : 0 < M := lt_of_lt_of_le (hpos x hx) (hM _ hx)
  have hH : 0 < ht M := log_pos (by exact_mod_cast (show 1 < 2*M by omega))
  have h := exceptional_card_bound A S M x p (ht M / K) hpos hM hx hp hS (div_pos hH hK') hlevel hbudget
  let n := (A.filter (Exc M K p x)).card
  change (n:ℝ) * (ht M / (K:ℝ)) ≤ _ at h
  rw [← mul_div_assoc, div_le_iff₀ hK'] at h
  have h' : (n:ℝ) * ht M ≤ ((S.card:ℝ) * K) * ht M := by linarith
  exact_mod_cast (mul_le_mul_iff_left₀ hH).mp h'

end Erdos126.Poly
