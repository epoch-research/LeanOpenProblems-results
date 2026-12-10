import Submission.LayerPSD
import Submission.KernelUpper

/-! # Per-prime bound on exceptional partners of a fixed pivot

A pivot `x` and a prime `p` have only polynomially many partners at which the
valuation exceeds the level of `2*x` by more than the threshold `ht M / K`.
Indeed these partners all coincide modulo the lowest of their high prime
powers, a single residue class strictly different from its opposite. On each
such layer, the squared class size counts in full towards their energy.
-/
namespace Erdos126.Poly
open Finset Real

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

open Classical in
lemma bad_card (A S : Finset ℕ) (M K p x : ℕ) (hm : 0 < M) (hK : 0 < K)
    (hp : p ∈ S) (hx : x ∈ A) (hA : ∀ b ∈ A, 0 < b ∧ b ≤ M)
    (hS : ∀ q ∈ S, Nat.Prime q)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    (A.filter (Exc M K p x)).card ≤ S.card*K := by
  classical
  let B := A.filter (Exc M K p x)
  change B.card ≤ _
  have hB : B ⊆ A := filter_subset _ _
  have hx0 := (hA x hx).1
  have hH : 0 < ht M := log_pos (by exact_mod_cast (show 1 < 2*M by omega))
  by_cases hne : B.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  have hp' := hS p hp
  have hlp : 0 < log (p:ℝ) := log_pos (by exact_mod_cast hp'.one_lt)
  have hBp : 0 < (B.card:ℝ) := by exact_mod_cast (card_pos.mpr hne)
  obtain ⟨bmin, hb, hmin⟩ := B.exists_min_image (fun b => (x+b).factorization p) hne
  let s : ℕ := (2*x).factorization p
  let t : ℕ := (x+bmin).factorization p
  let E : ℝ := ht M / (K:ℝ)
  have hKr : 0 < (K:ℝ) := by exact_mod_cast hK
  have hE : 0 < E := div_pos hH hKr
  have hgap : (s:ℝ)*log p + E < (t:ℝ)*log p := (mem_filter.mp hb).2
  have hst : s ≤ t := by
    by_contra! ht
    have := mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ s by exact_mod_cast ht.le) hlp.le
    linarith
  have htcut : t ≤ cut p M := factor_le_cut p M _ hp' (by omega) (by
    have h1 := (hA bmin (hB hb)).2; have h2 := (hA x hx).2; omega)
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
        · intro i _ _; exact layer_nonneg _ (pow_pos hp'.pos _) B
  have hbudget : energy B p M ≤ (B.card:ℝ) * (S.card:ℝ) * ht M :=
    (single_le_sum (s := S) (f := fun q => energy B q M) (fun q hq => energy_nonneg B q M (hS q hq)) hp).trans <|
      energy_upper B S M hm (fun b hb => hA b (hB hb)) hS (fun a ha b hb => hs a (hB ha) b (hB hb))
  have htotal := (mul_le_mul_of_nonneg_right hlevels hlp.le).trans (energy_layers B p M ▸ hbudget)
  have hgb : E ≤ ((t-s : ℕ):ℝ) * log p := by rw [Nat.cast_sub hst]; linarith
  have h : (B.card:ℝ)*E ≤ (S.card:ℝ)*ht M := by
    apply (mul_le_mul_iff_right₀ hBp).mp
    calc
      _ ≤ (B.card:ℝ) * ((B.card:ℝ) * (((t-s:ℕ):ℝ) * log p)) := by gcongr
      _ = ((t-s : ℕ):ℝ) * (B.card:ℝ)^2 * log p := by ring
      _ ≤ _ := by simpa only [mul_assoc] using htotal
  change (B.card:ℝ) * (ht M / (K:ℝ)) ≤ _ at h
  rw [← mul_div_assoc, div_le_iff₀ hKr] at h
  have h' : (B.card:ℝ) * ht M ≤ ((S.card:ℝ) * K) * ht M := by linarith
  exact_mod_cast (mul_le_mul_iff_left₀ hH).mp h'
end Erdos126.Poly
