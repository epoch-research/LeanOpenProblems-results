import Submission.AvShape

/-!
# Truncation of the two-label average

The cost of a prime used by either label is charged just once, for both the
coprimality restriction and the loss at the product cutoff.
-/

open Finset Real
noncomputable section
namespace Erdos5.Av

private lemma coprime_fraction {U : Finset ℕ} (hu : Primes U) {T : ℕ} (ht : 0 < T) :
    1 - ∑ p ∈ U, 1 / (p : ℝ) ≤
      (((Icc 1 T).filter fun t => (md U).Coprime t).card : ℝ) / T := by
  let I := Icc 1 T
  let bad := I.filter fun t => ¬(md U).Coprime t
  have sub : bad ⊆ U.biUnion (fun p => I.filter fun t => p ∣ t) := by
    intro t ht'
    obtain ⟨hi, hc⟩ := mem_filter.mp ht'
    by_contra hn
    apply hc
    rw [md, Nat.coprime_prod_left_iff]
    intro p hp
    exact (hu p hp).coprime_iff_not_dvd.mpr fun hd =>
      hn (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hi, hd⟩⟩)
  have hb : bad.card ≤ ∑ p ∈ U, T / p := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    have hi : I = Ioc 0 T := by ext; simp only [I, mem_Icc, mem_Ioc]; omega
    simp only [hi, Nat.Ioc_filter_dvd_card_eq_div, le_refl]
  have hb' : (bad.card : ℝ) ≤ ∑ p ∈ U, 1 / (p : ℝ) * T := by
    refine (Nat.cast_le.mpr hb).trans ?_
    rw [Nat.cast_sum]
    refine sum_le_sum fun p _ => Nat.cast_div_le.trans ?_
    rw [div_mul_eq_mul_div, one_mul]
  have he : ((I.filter fun t => (md U).Coprime t).card : ℝ) + bad.card = T := by
    rw [← Nat.cast_add, show (I.filter fun t => (md U).Coprime t).card + bad.card = T by
      simpa only [I, Nat.card_Icc, Nat.add_sub_cancel] using
        card_filter_add_card_filter_not (s := I) (fun t => (md U).Coprime t)]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < T), sub_mul, one_mul, sum_mul]
  linarith only [hb', he]

private def toll (R p : ℕ) : ℝ := 1 / (p : ℝ) + log p / log R

private lemma log_toll_nonneg {R p : ℕ} (hr : 1 < R) (hp : p.Prime) :
    0 ≤ log p / log R :=
  div_nonneg (log_nonneg (by exact_mod_cast hp.one_lt.le))
    (log_nonneg (by exact_mod_cast hr.le))

private lemma pair_retention {k : ℕ} {P : Finset ℕ} (hp : Primes P) {T R : ℕ}
    (ht : 0 < T) (hr : 1 < R) (a b : Pick k) :
    1 - ∑ p ∈ both P a b, toll R p ≤
      if md (used P a) ≤ R ∧ md (used P b) ≤ R then
        (((Icc 1 T).filter fun t => (md (both P a b)).Coprime t).card : ℝ) / T
      else 0 := by
  have hu : Primes (both P a b) := fun p h => hp p (sub_both P a b h)
  unfold toll
  rw [sum_add_distrib]
  split
  · refine le_trans (sub_le_sub_left (le_add_of_nonneg_right ?_) _) (coprime_fraction hu ht)
    exact sum_nonneg fun p h => log_toll_nonneg hr (hu p h)
  · rename_i h
    have hm : R ≤ md (both P a b) := by
      by_contra! hlt
      have mono (s) (hs : s ⊆ both P a b) : md s ≤ R :=
        (Nat.le_of_dvd hu.pos (prod_dvd_prod_of_subset _ _ (fun p => p) hs)).trans hlt.le
      exact h ⟨mono _ subset_union_left, mono _ subset_union_right⟩
    have hr' : (1 : ℝ) < R := by exact_mod_cast hr
    rw [sub_nonpos, ← sum_div]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by positivity) ?_
    rw [le_div_iff₀ (log_pos hr'), one_mul]
    have hl := log_le_log (zero_lt_one.trans hr') (Nat.cast_le.mpr hm)
    rw [md, Nat.cast_prod, log_prod (fun p h => Nat.cast_ne_zero.mpr (hu p h).ne_zero)] at hl
    exact hl

-- Suppressing the single omitted-omitted entry makes the marked sum separable.
private lemma marked_le {k : ℕ} {P : Finset ℕ} {p : ℕ} (hp : p ∈ P)
    (g : ℕ → Label k → Label k → ℝ) (hg : ∀ q ∈ P, ∀ i j, 0 ≤ g q i j)
    (hi : ∀ q ∈ P, g q none none = 1) (A : ℕ → ℝ)
    (ha : ∀ q ∈ P, (∑ i, ∑ j, g q i j) = 1 + A q) :
    (∑ a ∈ box P k, ∑ b ∈ box P k,
      if p ∈ both P a b then ∏ q ∈ P, g q (a q) (b q) else 0) ≤
      A p * ∏ q ∈ P, (1 + A q) := by
  let f (q : ℕ) (i j : Label k) := if q = p ∧ i = none ∧ j = none then 0 else g q i j
  have hm : (∑ i, ∑ j, f p i j) = A p := by
    simpa [Fintype.sum_option, f, hi p hp, add_assoc] using ha p hp
  have hap : 0 ≤ A p := by
    rw [← hm]
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    unfold f
    split
    · exact le_rfl
    · exact hg p hp i j
  calc
    _ = ∑ a ∈ box P k, ∑ b ∈ box P k, ∏ q ∈ P, f q (a q) (b q) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      split
      · rename_i h
        refine prod_congr rfl fun q _ => Eq.symm (if_neg ?_)
        rintro ⟨rfl, he⟩
        exact (mem_both.mp h).2 he
      · rename_i h
        refine Eq.symm (prod_eq_zero hp (if_pos ⟨rfl, ?_⟩))
        exact by_contra fun he => h (mem_both.mpr ⟨hp, he⟩)
    _ = A p * ∏ q ∈ P.erase p, (1 + A q) := by
      rw [box_pair, ← mul_prod_erase P _ hp, hm]
      congr 1
      refine prod_congr rfl fun q hq => ?_
      simpa [f, (mem_erase.mp hq).1] using ha q (mem_erase.mp hq).2
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ hap
      rw [← mul_prod_erase P (fun q => 1 + A q) hp]
      refine le_mul_of_one_le_left (prod_nonneg ?_) (le_add_of_nonneg_right hap)
      intro q hq
      rw [← ha q (mem_of_mem_erase hq)]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => hg q (mem_of_mem_erase hq) i j

private lemma box_toll {k : ℕ} (P : Finset ℕ) (w : Pick k → Pick k → ℝ) (c : ℕ → ℝ) :
    (∑ a ∈ box P k, ∑ b ∈ box P k, (∑ p ∈ both P a b, c p) * w a b) =
      ∑ p ∈ P, c p * ∑ a ∈ box P k, ∑ b ∈ box P k,
        if p ∈ both P a b then w a b else 0 := by
  simp_rw [mul_sum, sum_comm (s := P) (t := box P k)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp_rw [mul_ite, mul_zero]
  rw [sum_ite_mem, inter_eq_right.mpr (sub_both P a b), sum_mul]

private lemma cut_eq {k : ℕ} (P : Finset ℕ) (R : ℕ) (f : Pick k → Pick k → ℝ) :
    (∑ a ∈ cut P k R, ∑ b ∈ cut P k R, f a b) =
      ∑ a ∈ box P k, ∑ b ∈ box P k,
        if md (used P a) ≤ R ∧ md (used P b) ≤ R then f a b else 0 := by
  simp only [cut, sum_filter, ite_and, sum_ite_irrel, sum_const_zero]

/-- The total mass after both product cutoffs and the coprimality restriction. -/
theorem trunc {k : ℕ} {P : Finset ℕ} (hp : Primes P) {T R : ℕ} (ht : 0 < T) (hr : 1 < R)
    (g : ℕ → Label k → Label k → ℝ) (hg : ∀ p ∈ P, ∀ a b, 0 ≤ g p a b)
    (hi : ∀ p ∈ P, g p none none = 1) (A : ℕ → ℝ)
    (ha : ∀ p ∈ P, (∑ a, ∑ b, g p a b) = 1 + A p) :
    (∏ p ∈ P, (1 + A p)) * (1 - ∑ p ∈ P, (1/(p:ℝ) + log p / log R) * A p) ≤
      ∑ a ∈ cut P k R, ∑ b ∈ cut P k R,
        (((Icc 1 T).filter fun t => (md (both P a b)).Coprime t).card : ℝ) / T *
           (∏ p ∈ P, g p (a p) (b p)) := by
  let w (a b : Pick k) := ∏ p ∈ P, g p (a p) (b p)
  have hw : (∑ a ∈ box P k, ∑ b ∈ box P k, w a b) = ∏ p ∈ P, (1 + A p) :=
    (box_pair P g).trans (prod_congr rfl ha)
  have hcost : (∑ a ∈ box P k, ∑ b ∈ box P k, (∑ p ∈ both P a b, toll R p) * w a b) ≤
      (∏ p ∈ P, (1 + A p)) * ∑ p ∈ P, toll R p * A p := by
    rw [box_toll, mul_sum]
    refine sum_le_sum fun p h => ?_
    rw [mul_comm (∏ q ∈ P, (1 + A q)), mul_assoc]
    have hc : 0 ≤ toll R p := add_nonneg (by positivity) (log_toll_nonneg hr (hp p h))
    exact mul_le_mul_of_nonneg_left (marked_le h g hg hi A ha) hc
  calc
    _ ≤ ∑ a ∈ box P k, ∑ b ∈ box P k, (1 - ∑ p ∈ both P a b, toll R p) * w a b := by
      simp only [sub_mul, one_mul, sum_sub_distrib, hw, mul_sub, mul_one]
      exact sub_le_sub_left hcost _
    _ ≤ _ := by
      rw [cut_eq]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      have hn : 0 ≤ w a b := prod_nonneg fun p h => hg p h (a p) (b p)
      have H := mul_le_mul_of_nonneg_right (pair_retention hp ht hr a b) hn
      rw [ite_mul, zero_mul] at H
      exact H

end Erdos5.Av
