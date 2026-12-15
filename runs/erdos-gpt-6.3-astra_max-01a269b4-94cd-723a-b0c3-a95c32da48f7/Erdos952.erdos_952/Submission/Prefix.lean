import Submission.StartData
/-! Observing one whole prefix gives at least about half the full bit count by spacing. -/
noncomputable section
namespace Moat.Start
open Finset
open scoped BigOperators

private theorem part_pos {l t : ℕ} (ht : t ∈ times l) (z : Path) (P : Finset SP) :
    0 < ((part l z clear P t).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨t, part_mem ht z clear P⟩)

/-- Along a chain the intermediate cell sizes cancel. -/
private theorem sum_price (l : ℕ) (z : Path) {D : Pref} {P : Finset SP} (hc : Chain D P) :
    ∑ i ∈ P, price l z D i =
      𝔼 t ∈ times l, Real.log (((times l).card : ℝ) / (part l z clear P t).card) / Real.log 2 := by
  have hT : ((times l).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr (times_ne l))).ne'
  induction hc with
  | empty =>
    rw [sum_empty]
    symm
    refine expect_eq_zero fun t _ ↦ ?_
    have he : part l z clear ∅ t = times l := by ext s; simp [part, cell, prior_eq]
    rw [he, div_self hT, Real.log_one, zero_div]
  | @push J i _ hi hD ih =>
    rw [sum_insert hi, ih, price, hD, ← expect_add_distrib]
    refine expect_congr rfl fun t ht ↦ ?_
    have hJ := (part_pos ht z J).ne'
    have hI := (part_pos ht z (insert i J)).ne'
    rw [Real.log_div hJ hI, Real.log_div hT hJ, Real.log_div hT hI]
    ring

/-- The block index is injective on each cell: the product of the observed primes
would otherwise divide a smaller, nonzero norm. -/
private theorem part_card_le {K h l u : ℕ} {z : Path} {P : Finset SP}
    (hK : K ≤ 2^h) (w : Walk K (2^l) z) (hu : u ≤ l)
    (hs : 2*u+2*h+2 ≤ ∑ i ∈ P, slot i) (t : ℕ) :
    (part l z clear P t).card ≤ 2^(l-u) := by
  rw [← card_range (2^(l-u))]
  refine card_le_card_of_injOn (fun a ↦ a / 2^u) ?_ ?_
  · intro a ha
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.pow_sub_mul_pow 2 hu]
    exact times_mem.mp (part_sub l z clear P t ha)
  intro a ha b hb hab
  obtain ⟨ha, ea⟩ := mem_filter.mp ha
  obtain ⟨hb, eb⟩ := mem_filter.mp hb
  rw [times_mem] at ha hb
  apply w.inj ha hb
  by_contra hne
  have hd : (∏ i ∈ P, i.p) ∣ nn (z a - z b) := by
    refine prod_dvd_nn P fun i hi ↦ ?_
    rw [map_sub, sub_eq_zero]
    exact congrArg Prod.fst (prior_eq.mp (ea.trans eb.symm) i hi)
  have hlo : 2^(∑ i ∈ P, slot i) ≤ nn (z a - z b) := by
    refine le_trans ?_ (Nat.le_of_dvd (nn_pos.mpr (sub_ne_zero.mpr hne)) hd)
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun i _ ↦ (slot_bounds i).1
  have hhi : nn (z a - z b) ≤ 2^((h+u)*2+1) := by
    have hdist := blk_dist (show a ∈ blk u b from mem_blk.mpr hab)
    rw [pow_succ', pow_mul, pow_add]
    exact ((w.lip a b ha hb).mono (Nat.mul_le_mul hK hdist.le)).nn
  have := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (hlo.trans hhi)
  omega

theorem price_ge {K h l : ℕ} {z : Path} {D : Pref} {P : Finset SP}
    (hh : 100 ≤ h) (hK : K ≤ 2^h) (w : Walk K (2^l) z)
    (hc : Chain D P) (hp : ∀ i ∈ P, 10^6*h ≤ slot i) (hl : ∑ i ∈ P, slot i ≤ l) :
    (4999:ℝ)/10000 * (∑ i ∈ P, (slot i:ℝ)) ≤ ∑ i ∈ P, price l z D i := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  let n := ∑ i ∈ P, slot i
  have hn : 10^6*h ≤ n := (hp i hi).trans (single_le_sum (f := slot) (fun _ _ ↦ Nat.zero_le _) hi)
  let u := n / 2 - h - 2
  have hs : 2*u+2*h+2 ≤ n := by omega
  have hu : u ≤ l := by omega
  refine le_trans (b := (u:ℝ)) ?_ ?_
  · rw [← Nat.cast_sum, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    exact_mod_cast (show 4999 * n ≤ u * 10000 by omega)
  rw [sum_price l z hc]
  refine le_expect (times_ne l) fun t ht ↦ ?_
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), ← Real.log_pow]
  refine Real.log_le_log (by positivity) ((le_div_iff₀ (part_pos ht z P)).mpr ?_)
  have hcard := part_card_le hK w hu hs t
  have hmul : 2^u * (part l z clear P t).card ≤ (times l).card := by
    rw [times_card, mul_comm]
    exact (Nat.mul_le_mul_right _ hcard).trans_eq (Nat.pow_sub_mul_pow 2 hu)
  exact_mod_cast hmul

end Moat.Start
