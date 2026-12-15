import Submission.PtSetup

/-! # Prime-site lower bound with dilation in a translated interval

In the truncation argument of `AvTrunc`, the interval costs an extra factor
`M+1` only in the coprimality toll. We pay this from a summable tail and
apply the Euler comparison at the square root of the original radius.
-/

open Finset Real Filter
noncomputable section
namespace Erdos5.Av
namespace Window

private lemma coprime_fraction (M : ℕ) {U : Finset ℕ} (hu : Primes U) {T : ℕ} (ht : 0 < T) :
    1 - ∑ p ∈ U, ((M:ℝ)+1) / (p : ℝ) ≤
      (((times M T).filter fun t => (md U).Coprime t).card : ℝ) / T := by
  let I := times M T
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
  have hb : bad.card ≤ ∑ p ∈ U, (M+1)*T / p := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    refine sum_le_sum fun p _ => ?_
    have subI : I ⊆ Ioc 0 ((M+1)*T) := fun t h =>
      mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp h).1, (mem_Ioc.mp h).2⟩
    simpa only [Nat.Ioc_filter_dvd_card_eq_div] using
      card_le_card (filter_subset_filter (fun t => p ∣ t) subI)
  have hb' : (bad.card : ℝ) ≤ ∑ p ∈ U, ((M:ℝ)+1) / (p : ℝ) * T := by
    refine (Nat.cast_le.mpr hb).trans ?_
    rw [Nat.cast_sum]
    refine sum_le_sum fun p _ => Nat.cast_div_le.trans ?_
    push_cast
    rw [div_mul_eq_mul_div]
  have he : ((I.filter fun t => (md U).Coprime t).card : ℝ) + bad.card = T := by
    rw [← Nat.cast_add, show (I.filter fun t => (md U).Coprime t).card + bad.card = T by
      simpa only [bad, I, times, Nat.card_Ioc, add_mul, one_mul, Nat.add_sub_cancel_left] using
        card_filter_add_card_filter_not (s := I) (fun t => (md U).Coprime t)]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < T), sub_mul, one_mul, sum_mul]
  linarith only [hb', he]

private def toll (M R p : ℕ) : ℝ := ((M:ℝ)+1) / (p : ℝ) + log p / log R

private lemma log_toll_nonneg {R p : ℕ} (hr : 1 < R) (hp : p.Prime) :
    0 ≤ log p / log R :=
  div_nonneg (log_nonneg (by exact_mod_cast hp.one_lt.le))
    (log_nonneg (by exact_mod_cast hr.le))

private lemma pair_retention (M : ℕ) {k : ℕ} {P : Finset ℕ} (hp : Primes P) {T R : ℕ}
    (ht : 0 < T) (hr : 1 < R) (a b : Pick k) :
    1 - ∑ p ∈ both P a b, toll M R p ≤
      if md (used P a) ≤ R ∧ md (used P b) ≤ R then
        (((times M T).filter fun t => (md (both P a b)).Coprime t).card : ℝ) / T
      else 0 := by
  have hu : Primes (both P a b) := fun p h => hp p (sub_both P a b h)
  unfold toll
  rw [sum_add_distrib]
  split
  · refine le_trans (sub_le_sub_left (le_add_of_nonneg_right ?_) _) (coprime_fraction M hu ht)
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
private theorem trunc (M : ℕ) {k : ℕ} {P : Finset ℕ} (hp : Primes P) {T R : ℕ} (ht : 0 < T) (hr : 1 < R)
    (g : ℕ → Label k → Label k → ℝ) (hg : ∀ p ∈ P, ∀ a b, 0 ≤ g p a b)
    (hi : ∀ p ∈ P, g p none none = 1) (A : ℕ → ℝ)
    (ha : ∀ p ∈ P, (∑ a, ∑ b, g p a b) = 1 + A p) :
    (∏ p ∈ P, (1 + A p)) * (1 - ∑ p ∈ P, (((M:ℝ)+1)/(p:ℝ) + log p / log R) * A p) ≤
      ∑ a ∈ cut P k R, ∑ b ∈ cut P k R,
        (((times M T).filter fun t => (md (both P a b)).Coprime t).card : ℝ) / T *
           (∏ p ∈ P, g p (a p) (b p)) := by
  let w (a b : Pick k) := ∏ p ∈ P, g p (a p) (b p)
  have hw : (∑ a ∈ box P k, ∑ b ∈ box P k, w a b) = ∏ p ∈ P, (1 + A p) :=
    (box_pair P g).trans (prod_congr rfl ha)
  have hcost : (∑ a ∈ box P k, ∑ b ∈ box P k, (∑ p ∈ both P a b, toll M R p) * w a b) ≤
      (∏ p ∈ P, (1 + A p)) * ∑ p ∈ P, toll M R p * A p := by
    rw [box_toll, mul_sum]
    refine sum_le_sum fun p h => ?_
    rw [mul_comm (∏ q ∈ P, (1 + A q)), mul_assoc]
    have hc : 0 ≤ toll M R p := add_nonneg (by positivity) (log_toll_nonneg hr (hp p h))
    exact mul_le_mul_of_nonneg_left (marked_le h g hg hi A ha) hc
  calc
    _ ≤ ∑ a ∈ box P k, ∑ b ∈ box P k, (1 - ∑ p ∈ both P a b, toll M R p) * w a b := by
      simp only [sub_mul, one_mul, sum_sub_distrib, hw, mul_sub, mul_one]
      exact sub_le_sub_left hcost _
    _ ≤ _ := by
      rw [cut_eq]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      have hn : 0 ≤ w a b := prod_nonneg fun p h => hg p h (a p) (b p)
      have H := mul_le_mul_of_nonneg_right (pair_retention M hp ht hr a b) hn
      rw [ite_mul, zero_mul] at H
      exact H

private lemma quad_tail (C : ℝ) : ∀ᶠ w : ℕ in atTop, ∀ z l : ℕ,
    ∑ p ∈ zone w z l, C / (p : ℝ)^2 ≤ 1/8 := by
  have hs : Summable (fun n : ℕ => C / (n : ℝ)^2) := by
    simpa only [← mul_div_assoc, mul_one] using
      (summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C
  obtain ⟨s, hs⟩ := summable_iff_vanishing.mp hs (Set.Iio (1/8))
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8))
  filter_upwards [eventually_ge_atTop (s.sup id)] with w hw
  intro z l
  have hd : Disjoint (zone w z l) s := by
    refine disjoint_left.mpr fun {p} hp h => ?_
    obtain ⟨hu, hw'⟩ := mem_sdiff.mp hp
    exact hw' (Sift.mem_small.mpr ⟨(Sift.mem_small.mp hu).1, le_trans (le_sup (f := id) h) hw⟩)
  exact le_of_lt (hs _ hd)

variable {k l M T w z Q R S : ℕ} {W : ℕ → ℕ} {x : Chart k} {P : Finset ℕ}

private lemma gain_bounds (z : ℕ) (r s : Levels k l) (j : Fin k) (p : ℕ) :
    0 ≤ gain z r s j p ∧ gain z r s j p ≤ (k:ℝ)+2 := by
  have hi (v : Levels k l) (i : Fin k) : 0 ≤ inc z v i p ∧ inc z v i p ≤ 1 := by
    unfold inc; split <;> norm_num
  rw [gain]
  constructor
  · exact add_nonneg (add_nonneg (hi r j).1 (hi s j).1) (sum_nonneg fun i _ =>
      mul_nonneg (hi r i).1 (hi s i).1)
  · have h : (∑ i ∈ univ.erase j, inc z r i p * inc z s i p) ≤ k := by
      refine (sum_le_card_nsmul _ _ 1 (fun i _ =>
        mul_le_one₀ (hi r i).2 (hi s i).1 (hi s i).2)).trans ?_
      simp
    linarith only [h, (hi r j).2, (hi s j).2]

-- Halving the exponent doubles the logarithmic toll. Thus even after
-- charging the entire coprimality loss we keep three quarters of the bound.
private lemma toll_compare (hR : R = S^2)
    (htail : ∑ p ∈ P, ((M:ℝ)+1)*(k+2:ℝ)/(p:ℝ)^2 ≤ 1/8)
    (z : ℕ) (r s : Levels k l) (j : Fin k) :
    3/4 * (1 - ∑ p ∈ P, (1/(p:ℝ) + log p / log S) * (gain z r s j p / p)) ≤
      1 - ∑ p ∈ P, toll M R p * (gain z r s j p / p) := by
  let a (p : ℕ) := gain z r s j p / p
  have h : (∑ p ∈ P, toll M R p * a p) ≤
      3/4 * (∑ p ∈ P, (1/(p:ℝ) + log p / log S) * a p) +
        ∑ p ∈ P, ((M:ℝ)+1)*(k+2:ℝ)/(p:ℝ)^2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    have hg := gain_bounds z r s j p
    have hn : 0 ≤ a p := div_nonneg hg.1 (Nat.cast_nonneg _)
    rw [toll, add_mul, add_comm]
    refine add_le_add ?_ ?_
    · rw [← mul_assoc, hR, Nat.cast_pow, log_pow, Nat.cast_ofNat]
      refine mul_le_mul_of_nonneg_right ?_ hn
      rw [show log p / (2 * log S) = log p / log S / 2 by ring]
      linarith only [div_nonneg (log_natCast_nonneg p) (log_natCast_nonneg S),
        show 0 ≤ 1/(p:ℝ) by positivity]
    · unfold a
      rw [div_mul_div_comm, ← sq]
      gcongr; exact hg.2
  unfold a at h
  linarith only [h, htail]

private lemma split_avg (hm : 0 < M) (ht : 0 < T) (f : ℕ → ℝ) :
    (∑ t ∈ times M T, f t) / T =
      ((M:ℝ)+1) * ((∑ t ∈ Icc 1 ((M+1)*T), f t) / ((M+1)*T : ℕ)) -
      (M:ℝ) * ((∑ t ∈ Icc 1 (M*T), f t) / (M*T : ℕ)) := by
  have hu : Icc 1 ((M+1)*T) = Icc 1 (M*T) ∪ times M T := by
    ext t; simp only [times, mem_union, mem_Ioc, mem_Icc, add_mul, one_mul]; omega
  have hd : Disjoint (Icc 1 (M*T)) (times M T) := disjoint_left.mpr fun _ h h' =>
    not_lt.mpr (mem_Icc.mp h).2 (mem_Ioc.mp h').1
  rw [hu, sum_union hd]
  push_cast
  field_simp
  ring

private def main (x : Chart k) (P : Finset ℕ) (z : ℕ) (W : ℕ → ℕ) (R M T : ℕ)
    (r s : Levels k l) (j : Fin k) : ℝ :=
  ((M:ℝ)+1) * mass x P z W R ((M+1)*T) r s j - (M:ℝ) * mass x P z W R (M*T) r s j

private lemma fixed_mass (H : SiteScale w z k l) (hx : ∀ p ∈ zone w z l, Marks p k W (x p))
    (hm : 0 < M) (ht : 0 < T) (hs : 1 < S) (hR : R = S^2)
    (htail : ∑ p ∈ zone w z l, ((M:ℝ)+1)*(k+2:ℝ)/(p:ℝ)^2 ≤ 1/8)
    (r s : Levels k l) (j : Fin k) :
    3/4 * (extra w z r s j * (3/4 - (2*log z / log S) * work r s j)) ≤
      main x (zone w z l) z W R M T r s j := by
  have h (p) (hp : p ∈ zone w z l) := cond_bounds (H.pset p hp) (hx p hp) z r s j
  have hr : 1 < R := hR.symm ▸ one_lt_pow₀ hs (by decide : 2 ≠ 0)
  refine (mul_le_mul_of_nonneg_left ((H.good r s).2 j S hs) (by norm_num : (0:ℝ) ≤ 3/4)).trans ?_
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (toll_compare hR htail z r s j)
    (prod_nonneg fun p _ => add_nonneg zero_le_one
      (div_nonneg (gain_bounds z r s j p).1 (Nat.cast_nonneg _)))) ?_
  refine (trunc M H.pset ht hr (lowM z r s j) (fun p hp a b => ((h p hp).2.1 a b).1)
    (fun _ _ => rfl) (fun p => gain z r s j p / p) (fun p hp => (h p hp).2.2.1)).trans ?_
  unfold main mass
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  refine le_trans (mul_le_mul_of_nonneg_left (prod_le_prod (fun p hp => ((h p hp).2.1 (a p) (b p)).1)
    (fun p hp => ((h p hp).2.1 (a p) (b p)).2)) (by positivity)) ?_
  have hf := split_avg hm ht (fun t => if (md (both (zone w z l) a b)).Coprime t then (1:ℝ) else 0)
  simp only [sum_boole] at hf
  rw [hf, kernel, kernel, sub_mul, mul_assoc, mul_assoc (M:ℝ)]

private lemma main_total (H : SiteScale w z k l) (hx : ∀ p ∈ zone w z l, Marks p k W (x p))
    (hm : 0 < M) (ht : 0 < T) (he : R = z^(spanPower k l))
    (htail : ∑ p ∈ zone w z l, ((M:ℝ)+1)*(k+2:ℝ)/(p:ℝ)^2 ≤ 1/8) (j : Fin k) :
    3/8 * model w z k l ≤ combine (fun r s : Levels k l => main x (zone w z l) z W R M T r s j) := by
  have hz : 1 < z := H.size.trans H.base
  have ha : 0 < log z := log_pos (Nat.one_lt_cast.mpr hz)
  have hk := H.width_pos
  have hl := H.len
  let S := z^(50000*k*l)
  have hs : 1 < S := one_lt_pow₀ hz (by positivity)
  have hR : R = S^2 := by
    unfold S
    rw [he, ← pow_mul, spanPower]
    congr 1; ring
  have hS := log_pos (Nat.one_lt_cast.mpr hs)
  have hmodel := H.mass_pos.le
  have hwork := mix_work H.size H.base H.len H.power j
  let a := 2*log z / log S
  have hcost : a * (1002*k*l) ≤ 1/4 := by
    unfold a S
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hS (by norm_num)]
    rw [Nat.cast_pow, log_pow]
    push_cast
    have hp : 0 ≤ log z * k * l := by positivity
    linarith only [hp]
  let U := fun r s : Levels k l => extra w z r s j
  let D := fun r s : Levels k l => extra w z r s j * work r s j
  have hu : combine U = model w z k l := mix_extra w z l j
  have hd : combine D ≤ 1002*k*l * model w z k l := by
    simpa only [combine, D, model, mul_assoc] using hwork
  refine le_trans ?_ (combine_mono (fun r s => fixed_mass H hx hm ht hs hR htail r s j))
  have eq (r s : Levels k l) : extra w z r s j * (3/4 - (2*log z / log S) * work r s j) =
      3/4 * U r s + (-a) * D r s := by unfold U D a; ring
  simp_rw [eq]
  rw [combine_smul, combine_add, combine_smul, combine_smul, hu]
  linarith only [mul_le_mul_of_nonneg_left hd (by unfold a; positivity : 0 ≤ a),
    mul_le_mul_of_nonneg_right hcost hmodel]

-- Local versions of the private prime and drift estimates in AvProfit.
private theorem prime_mass : ∀ᶠ Q : ℕ in atTop,
    (Q:ℝ)^200 / 10 ≤ ∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, log p := by
  filter_upwards [(tendsto_pow_atTop (by decide : 200 ≠ 0)).eventually lower_pi,
    eventually_ge_atTop 10000] with Q hlo hq
  let I := (Ioc (Q^150) (Q^200)).filter Nat.Prime
  have hcard : (Q^200).primeCounting' ≤ Q^150 + 1 + I.card := by
    have hsub : Sift.small (Q^200) ⊆ range (Q^150+1) ∪ I := by
      intro p hp
      obtain ⟨hp,he⟩ := Sift.mem_small.mp hp
      by_cases h : Q^150 < p
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, he⟩, hp⟩)
      · exact mem_union_left _ (mem_range.mpr (by omega))
    refine (Nat.monotone_primeCounting' (Nat.le_succ _)).trans ?_
    rw [← Nat.primeCounting, ← Sift.small_eq]
    simpa only [card_range] using (card_le_card hsub).trans (card_union_le _ _)
  have hq' : 10000 ≤ (Q:ℝ) := by exact_mod_cast hq
  have hp : 1 ≤ (Q:ℝ) := by linarith
  have hl : 0 < log Q := log_pos (by linarith)
  have herr : ((Q:ℝ)^150+1) * (200*log Q) ≤ (Q:ℝ)^200/20 := by
    calc
      _ ≤ (Q^150+Q^150 : ℝ) * (200 * Q) := by gcongr; exact one_le_pow₀ hp; exact log_le_self (by positivity)
      _ = 400 * (Q:ℝ)^151 := by ring
      _ ≤ (Q:ℝ)^152 / 20 := by
        rw [show 152 = 151+1 from rfl, pow_succ (Q:ℝ) 151]
        linarith only [mul_le_mul_of_nonneg_left (show (8000:ℝ) ≤ Q by linarith) (by positivity : 0 ≤ (Q:ℝ)^151)]
      _ ≤ _ := by gcongr; norm_num
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at hlo
  have hle := (div_le_iff₀ (by positivity)).mp (hlo.trans (Nat.cast_le.mpr hcard))
  push_cast at hle
  have hlog : 3/10 ≤ log 2 / 2 := by linarith [log_two_gt_d9]
  calc
    _ ≤ (I.card:ℝ) * (150*log Q) := by
      linarith only [herr, hle, mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ (Q:ℝ)^200),
        (show 0 ≤ (Q:ℝ)^200 by positivity)]
    _ = ∑ _p ∈ I, 150 * log Q := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
      simpa only [Nat.cast_pow, log_pow, Nat.cast_ofNat] using
        log_le_log (Nat.cast_pos.mpr (pow_pos (by omega : 0 < Q) _)) (Nat.cast_le.mpr h.le)

private theorem scaled_estimate {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ S : Finset (Finset ℕ), ∀ f : Finset ℕ → ℕ → ℝ,
    ∀ A : ℝ, 0 < A → (∀ s ∈ S, Primes s ∧ s.Nonempty ∧ md s ≤ Q ∧ ∀ p ∈ s, b^2 ≤ p) →
    (∀ s ∈ S, Test s (f s)) →
    (∀ s ∈ S, ∑ x ∈ range (md s), |f s x| ≤ (b:ℝ)^s.card * A) →
    (∀ s ∈ S, ∀ m, |f s m| * (log (log Q))^(b^2+3) ≤ (b:ℝ)^s.card * A) →
    |∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, log p * ∑ s ∈ S, f s p| ≤
      ε * (Q:ℝ)^200 * A := by
  filter_upwards [estimate hb he] with Q h
  intro S f A ha hs hf h1 h2
  let g := fun s m => f s m / A
  have ht (s) (h : s ∈ S) : Test s (g s) := by
    constructor
    · simpa only [g, div_eq_inv_mul] using ((hf s h).center.scale A⁻¹)
    · intro m hm; simp [g, (hf s h).unit m hm]
  have hone (s) (h : s ∈ S) : ∑ x ∈ range (md s), |g s x| ≤ (b:ℝ)^s.card := by
    simp only [g, abs_div, abs_of_pos ha, ← sum_div]
    exact (div_le_iff₀ ha).mpr (h1 s h)
  have htwo (s) (h : s ∈ S) (m : ℕ) : |g s m| * (log (log Q))^(b^2+3) ≤ (b:ℝ)^s.card := by
    rw [show g s m = _ from rfl, abs_div, abs_of_pos ha, div_mul_eq_mul_div]
    exact (div_le_iff₀ ha).mpr (h2 s h m)
  have h' := h S g hs ht hone htwo
  simp only [g, ← sum_div, ← mul_div_assoc, abs_div, abs_of_pos ha] at h'
  exact (div_le_iff₀ ha).mp h'

private theorem small_drift (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ {l z : ℕ} {W : ℕ → ℕ} {R T : ℕ} {P : Finset ℕ} {x : Chart k},
      (∀ p ∈ P, p.Prime ∧ p ≤ Q ∧ (budget k)^2 ≤ p) →
      (∀ p ∈ P, Marks p k W (x p)) → 0 < T →
      (log (log Q))^((budget k)^2+3) ≤ sqrt T → R^2 = Q →
      ∀ (r s : Levels k l) (j : Fin k),
      |∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime,
          log p * ∑ D ∈ mods P (R^2), delta x P z W R T r s j D p| ≤
        ε * (Q:ℝ)^200 * (log Q)^(k+1) := by
  obtain ⟨K,hk,hk'⟩ := expense_est k
  have hb : 2 ≤ budget k := by unfold budget; exact le_trans (by norm_num : 2 ≤ 4) (Nat.le_mul_of_pos_right _ (by positivity))
  filter_upwards [scaled_estimate hb (div_pos he hk), eventually_ge_atTop 2] with Q h hQ
  intro l z W R T P x hp hx ht hlog hR r s j
  let A := K * (log Q)^(k+1)
  have hl := log_pos (Nat.one_lt_cast.mpr hQ)
  have hA : 0 < A := by unfold A; positivity
  have hD (D : Finset ℕ) (hd : D ∈ mods P (R^2)) : D ⊆ P ∧ D.Nonempty ∧ md D ≤ Q := by
    simpa only [mods, mem_filter, mem_powerset, hR] using hd
  have htest (D) (hd : D ∈ mods P (R^2)) := error_bounds (R := R) (z := z) (fun p h => (hp p h).1) hx ht r s j (hD D hd).2.1
  have hbnd (D) (hd : D ∈ mods P (R^2)) := hk' (R := R) (z := z) hQ
     (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hx r s j (hD D hd).1
  refine (h _ (delta x P z W R T r s j) A hA ?_ (fun D hd => (htest D hd).1)
    (fun D hd => (htest D hd).2.1.trans (hbnd D hd)) ?_).trans_eq ?_
  · intro D hd
    exact ⟨fun p h => (hp p ((hD D hd).1 h)).1, (hD D hd).2.1, (hD D hd).2.2,
       fun p h => (hp p ((hD D hd).1 h)).2.2⟩
  · intro D hd m
    exact (mul_le_mul_of_nonneg_left hlog (abs_nonneg _)).trans (((htest D hd).2.2 m).trans (hbnd D hd))
  · unfold A; field_simp

private lemma gain_error (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Q)
    (hx : ∀ p ∈ P, Marks p k W (x p)) (hrow : (∀ j : Fin k, W j.val*T ≤ Q^150))
    (r s : Levels k l) (j : Fin k) (e : ℝ)
    (herr : |∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime,
          log p * ∑ D ∈ mods P (R^2), delta x P z W R T r s j D p| ≤ e) :
    |gainSum (Q^150) (Q^200) W T j (fun n t => scale x P z R r n t * scale x P z R s n t) -
      (∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, log p) * mass x P z W R T r s j| ≤ e := by
  rw [gainSum]
  have hpt (m) (hm : m ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime) :
      (∑ t ∈ Icc 1 T, scale x P z R r (m-W j.val*t) t * scale x P z R s (m-W j.val*t) t) / T =
      mass x P z W R T r s j + ∑ D ∈ mods P (R^2), delta x P z W R T r s j D m := by
    obtain ⟨hm,hmp⟩ := mem_filter.mp hm
    have hl := (mem_Ioc.mp hm).1
    have hn (p) (hp : p ∈ P) : ¬ p ∣ m := by
      have hlt := (hP p hp).2.trans_lt ((Nat.le_self_pow (by decide : 150 ≠ 0) Q).trans_lt hl)
      exact fun h => hlt.ne ((Nat.prime_dvd_prime_iff_eq (hP p hp).1 hmp).mp h)
    have hle : W j.val*T ≤ m := (hrow j).trans hl.le
    exact point (z := z) (R := R) (fun p h => (hP p h).1) hx hn r s j hle
  rw [sum_mul, ← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg (fun y : ℝ => |y|) (sum_congr rfl ?_))) herr
  intro m hm
  rw [hpt m hm, mul_add, add_sub_cancel_left]

private lemma split_gain (hm : 0 < M) (ht : 0 < T) (V X : ℕ) (W : ℕ → ℕ) (j : Fin k)
    (f : ℕ → ℕ → ℝ) :
    intGain V X W M T j f = ((M:ℝ)+1) * gainSum V X W ((M+1)*T) j f -
      (M:ℝ) * gainSum V X W (M*T) j f := by
  rw [intGain, gainSum, gainSum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [split_avg hm ht (fun t => f (m-W j.val*t) t), mul_sub, mul_left_comm (log m),
    mul_left_comm (log m)]

private lemma combine_sub (f g : Levels k l → Levels k l → ℝ) :
    combine (fun r s => f r s - g r s) = combine f - combine g := by
  simp only [combine, mul_sub, sum_sub_distrib]

private lemma diff_bound {m a b c d e p : ℝ} (hm : 0 ≤ m)
    (h₁ : |a - p*c| ≤ e) (h₂ : |b - p*d| ≤ e) :
    p * ((m+1)*d - m*c) + -((2*m+1)*e) ≤ (m+1)*b - m*a := by
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 hm,
    mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 (add_nonneg hm zero_le_one)]

end Window

open Window in
theorem interval_profit {k l M : ℕ} (hk : 0 < k) (hl : 0 < l) (hm : 0 < M) :
  ∀ᶠ w : ℕ in atTop, ∀ᶠ Q : ℕ in atTop, ∀ {R z T : ℕ} {W : ℕ → ℕ} {x : Chart k},
    SiteScale w z k l → R = z^(spanPower k l) → R^2 = Q → 1 < R →
    (∀ p ∈ zone w z l, Marks p k W (x p)) → (∀ j : Fin k, W j.val*((M+1)*T) ≤ Q^150) →
    0 < T → (log (log Q))^((budget k)^2+3) ≤ sqrt T → ∀ j : Fin k,
    (Q:ℝ)^200 * model w z k l / 40 ≤ intGain (Q^150) (Q^200) W M T j
      (fun n t => (total x (zone w z l) z R l n t)^2) := by
  filter_upwards [eventually_ge_atTop ((budget k)^2),
    Window.quad_tail (((M:ℝ)+1)*(k+2:ℝ))] with w hw htail
  let a := (SiteScale.rate w k l)^(k+1)
  have hp : 0 < a := by
    have hd := Sift.den_pos w
    unfold a SiteScale.rate spanPower
    positivity
  let ε := a / (100 * ((2*(M:ℝ)+1) * tax k l + 1))
  have ht := tax_nn k l
  have hε : 0 < ε := by unfold ε; positivity
  have htax : ε * ((2*(M:ℝ)+1) * tax k l) ≤ a / 100 := by
    unfold ε
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hp]
  filter_upwards [Window.prime_mass, Window.small_drift k hε] with Q hsum hdrift
  intro R z T W x H he hq _hr hx hrow ht' hlog j
  let e := ε * (Q:ℝ)^200 * (log Q)^(k+1)
  let E := (2*(M:ℝ)+1)*e
  have hz := H.zone_max hw he hq
  have hT (n : ℕ) (hn : 0 < n) : T ≤ n*T := Nat.le_mul_of_pos_left _ hn
  have herr (n : ℕ) (hn : 0 < n) (hle : n ≤ M+1) (r s : Levels k l) :=
    gain_error (R := R) (z := z) (T := n*T) (fun p h => ⟨(hz p h).1,(hz p h).2.1⟩) hx
      (fun i => (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right T hle)).trans (hrow i)) r s j e
      (hdrift hz hx (ht'.trans_le (hT n hn))
        (hlog.trans (sqrt_le_sqrt (Nat.cast_le.mpr (hT n hn)))) hq r s j)
  have hlower (r s : Levels k l) := diff_bound (Nat.cast_nonneg M)
    (herr M hm (Nat.le_succ M) r s) (herr (M+1) (Nat.succ_pos _) le_rfl r s)
  rw [split_gain hm ht', gain_sq, gain_sq, ← combine_smul, ← combine_smul, ← combine_sub]
  refine le_trans ?_ (combine_mono hlower)
  rw [combine_add, combine_smul, combine_const]
  have hpos := H.mass_pos
  have hmain := mul_le_mul hsum (main_total H hx hm ht' he (htail z l) j)
    (by positivity) ((by positivity : 0 ≤ (Q:ℝ)^200 / 10).trans hsum)
  have hb : E * tax k l ≤ (Q:ℝ)^200 * model w z k l / 100 := by
    have h0 := log_natCast_nonneg Q
    calc
      _ = (ε * ((2*(M:ℝ)+1) * tax k l)) * (Q:ℝ)^200 * (log Q)^(k+1) := by unfold E e; ring
      _ ≤ (a/100) * (Q:ℝ)^200 * (log Q)^(k+1) := by gcongr
      _ = (Q:ℝ)^200 * (a * (log Q)^(k+1)) / 100 := by ring
      _ ≤ _ := by gcongr; exact (H.levels_min he hq).2
  have aux (X B Y Z e c : ℝ) (hp : 0 ≤ X*B) (h1 : X/10*(3/8*B) ≤ Y*Z)
      (h2 : e*c ≤ X*B/100) : X*B/40 ≤ Y*Z + -e*c := by linarith
  exact aux ((Q:ℝ)^200) (model w z k l) _ _ E (tax k l)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg Q) 200) hpos.le) hmain hb

end Erdos5.Av
