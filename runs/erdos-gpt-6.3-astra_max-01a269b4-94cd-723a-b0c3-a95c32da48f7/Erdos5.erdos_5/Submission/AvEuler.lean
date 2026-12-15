import Submission.AvShape

/-!
# Euler product estimates for the averaged weight

At each prime the distinct sites contribute nonnegative increments. Replacing
all products of increments by their linear part incurs a quadratic error. Its
sum is small uniformly in the levels and in the upper end of the prime zone.
-/

open Finset Real Filter
noncomputable section
namespace Erdos5.Av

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

private lemma linear_le_prod {ι : Type} (S : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ S, a i ≤ ∏ i ∈ S, (1 + a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (ha i)))
    linarith only [mul_nonneg (ha i) (sum_nonneg (s := S) fun j _ => ha j)]

-- A small total error in the exponents costs only a small fixed proportion.
private lemma small_correction {P : Finset ℕ} {e f g : ℕ → ℝ}
    (he : ∑ p ∈ P, e p ≤ 1/8) (hf : ∀ p ∈ P, 0 ≤ f p)
    (h : ∀ p ∈ P, f p ≤ g p * exp (e p)) :
    7/8 * (∏ p ∈ P, f p) ≤ ∏ p ∈ P, g p := by
  have hp := prod_le_prod hf h
  rw [prod_mul_distrib, ← exp_sum] at hp
  have hb : 7/8 ≤ exp (-(∑ p ∈ P, e p)) :=
    le_trans (by linarith only [he]) (one_sub_le_exp_neg _)
  calc
    _ ≤ exp (-(∑ p ∈ P, e p)) * ∏ p ∈ P, f p :=
      mul_le_mul_of_nonneg_right hb (prod_nonneg hf)
    _ ≤ exp (-(∑ p ∈ P, e p)) * ((∏ p ∈ P, g p) * exp (∑ p ∈ P, e p)) :=
      mul_le_mul_of_nonneg_left hp (exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]

private lemma inflated {P : Finset ℕ} {k : ℕ} (a : ℕ → ℝ)
    (ha : ∀ p, 0 ≤ a p ∧ a p ≤ k) (he : ∑ p ∈ P, 4*k*k / (p : ℝ)^2 ≤ 1/8) :
    (∏ p ∈ P, (1 + a p * (1 + 4*k/(p:ℝ)) / p)) ≤ 2 * ∏ p ∈ P, (1 + a p / p) := by
  have h : 7/8 * (∏ p ∈ P, (1 + a p * (1 + 4*k/(p:ℝ)) / p)) ≤
      ∏ p ∈ P, (1 + a p / p) := by
    refine small_correction he (fun p _ => by have := (ha p).1; positivity) ?_
    intro p _
    obtain ⟨h₀, hk⟩ := ha p
    calc
      _ = 1 + a p / p + 4*k*a p / (p:ℝ)^2 := by ring
      _ ≤ 1 + a p / p + 4*k*k / (p:ℝ)^2 := by gcongr
      _ ≤ (1 + a p / p) * (4*k*k / (p:ℝ)^2 + 1) := by
        linarith only [show 0 ≤ a p / p * (4*k*k / (p:ℝ)^2) by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
  have h₀ : 0 ≤ ∏ p ∈ P, (1 + a p / p) :=
    prod_nonneg fun p _ => by have := (ha p).1; positivity
  linarith only [h, h₀]

private lemma exp_linear {x : ℝ} (hx : 0 ≤ x) : exp x ≤ (1+x) * exp (x^2) := by
  have hp : 0 < 1 + x := by positivity
  rw [← exp_log hp, ← exp_add, exp_le_exp]
  calc
    _ ≤ 1 - (1+x)⁻¹ + x^2 := by
      field_simp
      linarith only [pow_nonneg hx 3]
    _ ≤ _ := by gcongr; exact one_sub_inv_le_log_of_pos hp

private lemma compressed {P : Finset ℕ} {B : ℝ} (a : ℕ → ℝ)
    (ha : ∀ p, 0 ≤ a p ∧ a p ≤ B) (he : ∑ p ∈ P, B^2 / (p : ℝ)^2 ≤ 1/8) :
    7/8 * (∏ p ∈ P, exp (a p / p)) ≤ ∏ p ∈ P, (1 + a p / p) := by
  refine small_correction he (fun _ _ => (exp_pos _).le) ?_
  intro p _
  obtain ⟨h₀, hb⟩ := ha p
  refine (exp_linear (x := a p / p) (by positivity)).trans ?_
  rw [div_pow]
  gcongr

/- A family of levels, indexed by its sites. The same representation works
for the common sites and for the family in which a marked site splits. -/
private def hit (z i p : ℕ) : ℝ := if p ≤ z^(2^i) then 1 else 0

private lemma hit_nonneg (z i p : ℕ) : 0 ≤ hit z i p := by
  unfold hit
  split <;> norm_num

private lemma cutoff_mono {z : ℕ} (hz : 1 < z) : Monotone fun i : ℕ => z^(2^i) :=
  fun _ _ h => Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) h)

private lemma hit_min {z : ℕ} (hz : 1 < z) (a b p : ℕ) :
    hit z (min a b) p = hit z a p * hit z b p := by
  unfold hit
  rw [(cutoff_mono hz).map_min]
  by_cases h : p ≤ z^(2^a) <;> simp [h]

private lemma hit_load {w z l i : ℕ} (hz : 1 < z) (hi : i ≤ l) :
    ∏ p ∈ zone w z l, (1 + hit z i p / p) = load w z i := by
  have hf : (zone w z l).filter (fun p => p ≤ z^(2^i)) = zone w z i := by
    ext p
    rw [mem_filter]
    constructor
    · rintro ⟨hp, h⟩
      obtain ⟨hp, hw⟩ := mem_sdiff.mp hp
      exact mem_sdiff.mpr ⟨Sift.mem_small.mpr ⟨(Sift.mem_small.mp hp).1, h⟩, hw⟩
    · intro hp
      obtain ⟨hp, hw⟩ := mem_sdiff.mp hp
      obtain ⟨h, hi'⟩ := Sift.mem_small.mp hp
      exact ⟨mem_sdiff.mpr ⟨Sift.mem_small.mpr ⟨h, hi'.trans (cutoff_mono hz hi)⟩, hw⟩, hi'⟩
  rw [load, ← hf, prod_filter]
  exact prod_congr rfl fun p _ => by unfold hit; split <;> simp

private lemma hit_log {w z l : ℕ} (hz : 1 < z) (i : ℕ) :
    ∑ p ∈ zone w z l, hit z i p * (log p / p) ≤ 2 * log z * (2:ℝ)^i := by
  have ht : 1 < z^(2^i) := hz.trans_le (Nat.le_self_pow (by positivity) z)
  calc
    _ = ∑ p ∈ zone w z l with p ≤ z^(2^i), log p / p := by
      rw [sum_filter]
      exact sum_congr rfl fun p _ => by unfold hit; split <;> simp
    _ ≤ 2 * log (z^(2^i) : ℕ) := by
      refine Sift.prime_log_sum ht fun p hp => ?_
      obtain ⟨hp, hi⟩ := mem_filter.mp hp
      exact ⟨(Sift.mem_small.mp (mem_sdiff.mp hp).1).1, hi⟩
    _ = _ := by rw [Nat.cast_pow, log_pow]; push_cast; ring

variable {ι : Type} [Fintype ι]

private def hits (z : ℕ) (d : ι → ℕ) (p : ℕ) : ℝ := ∑ i, hit z (d i) p

private lemma hits_bounds (z : ℕ) (d : ι → ℕ) (p : ℕ) :
    0 ≤ hits z d p ∧ hits z d p ≤ Fintype.card ι := by
  refine ⟨sum_nonneg fun i _ => hit_nonneg _ _ _, ?_⟩
  calc
    _ ≤ ∑ _i : ι, (1:ℝ) := sum_le_sum fun i _ => by unfold hit; split <;> norm_num
    _ = _ := by simp

private lemma hits_prod {w z l : ℕ} (hz : 1 < z) (d : ι → ℕ) (hd : ∀ i, d i ≤ l) :
    (∏ p ∈ zone w z l, (1 + hits z d p / p)) ≤ ∏ i, load w z (d i) ∧
    (∏ i, load w z (d i)) ≤ ∏ p ∈ zone w z l, exp (hits z d p / p) := by
  have hload : (∏ i, load w z (d i)) =
      ∏ p ∈ zone w z l, ∏ i, (1 + hit z (d i) p / p) := by
    rw [Finset.prod_comm]
    exact prod_congr rfl fun i _ => (hit_load hz (hd i)).symm
  have h₀ (p : ℕ) (i : ι) : 0 ≤ hit z (d i) p / p :=
    div_nonneg (hit_nonneg ..) (Nat.cast_nonneg _)
  simp only [hload, hits, sum_div]
  constructor
  · exact prod_le_prod (fun p _ => add_nonneg zero_le_one (sum_nonneg fun i _ => h₀ p i))
      (fun p _ => linear_le_prod _ _ (h₀ p))
  · exact prod_le_prod (fun p _ => prod_nonneg fun i _ => add_nonneg zero_le_one (h₀ p i))
      (fun p _ => prod_one_add_le_exp_sum _ (h₀ p))

private lemma hits_log {w z l : ℕ} (hz : 1 < z) (d : ι → ℕ) :
    ∑ p ∈ zone w z l, hits z d p * (log p / p) ≤ 2 * log z * ∑ i, (2:ℝ)^(d i) := by
  simp only [hits, sum_mul]
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun i _ => hit_log hz (d i)

-- Split the loss into a summable part and a logarithmic first moment.
private lemma loss_bounds {P : Finset ℕ} {B L : ℝ} (R : ℕ) (a : ℕ → ℝ)
    (ha : ∀ p, 0 ≤ a p ∧ a p ≤ B) (he : ∑ p ∈ P, B / (p : ℝ)^2 ≤ 1/8)
    (hl : ∑ p ∈ P, a p * (log p / p) ≤ L) :
    0 ≤ ∑ p ∈ P, (1/(p:ℝ) + log p / log R) * (a p / p) ∧
    ∑ p ∈ P, (1/(p:ℝ) + log p / log R) * (a p / p) ≤ 1/8 + L / log R := by
  constructor
  · refine sum_nonneg fun p _ => ?_
    have := (ha p).1
    have := log_natCast_nonneg p
    have := log_natCast_nonneg R
    positivity
  · calc
      _ = (∑ p ∈ P, a p / (p:ℝ)^2) + (∑ p ∈ P, a p * (log p / p)) / log R := by
        rw [sum_div, ← sum_add_distrib]
        exact sum_congr rfl fun p _ => by ring
      _ ≤ _ := add_le_add (le_trans (sum_le_sum fun p _ =>
        div_le_div_of_nonneg_right (ha p).2 (sq_nonneg _)) he)
        (div_le_div_of_nonneg_right hl (log_natCast_nonneg _))

-- Transfer the constant and the subtracted loss separately: the difference
-- need not be nonnegative.
private lemma with_loss {E G L T : ℝ} (hn : 0 ≤ G) (h₁ : G ≤ E) (h₂ : 7/8 * E ≤ G)
    (hl : 0 ≤ L ∧ L ≤ 1/8 + T) : E * (3/4 - T) ≤ G * (1 - L) := by
  have hm := mul_le_mul h₁ hl.2 hl.1 (hn.trans h₁)
  linarith only [hm, h₂]

private lemma hits_lower {w z l : ℕ} (hz : 1 < z) (d : ι → ℕ) (hd : ∀ i, d i ≤ l) (R : ℕ)
    (h₁ : ∑ p ∈ zone w z l, (Fintype.card ι : ℝ) / (p : ℝ)^2 ≤ 1/8)
    (h₂ : ∑ p ∈ zone w z l, (Fintype.card ι : ℝ)^2 / (p : ℝ)^2 ≤ 1/8) :
    (∏ i, load w z (d i)) * (3/4 - (2*log z / log R) * ∑ i, (2:ℝ)^(d i)) ≤
      (∏ p ∈ zone w z l, (1 + hits z d p / p)) *
        (1 - ∑ p ∈ zone w z l, (1/(p:ℝ) + log p / log R) * (hits z d p / p)) := by
  obtain ⟨hlo, hhi⟩ := hits_prod (w := w) hz d hd
  have hb := hits_bounds z d
  have hl := loss_bounds R _ hb h₁ (hits_log hz d)
  rw [← div_mul_eq_mul_div] at hl
  exact with_loss (prod_nonneg fun p _ => by have := (hb p).1; positivity) hlo
    ((mul_le_mul_of_nonneg_left hhi (by norm_num)).trans (compressed _ hb h₂)) hl

variable {k l : ℕ}

-- At the marked site keep both levels instead of their minimum.
private def splitLevel (r s : Levels k l) (j : Fin k) : Option (Fin k) → ℕ
  | none => (r j).val
  | some i => if i = j then (s j).val else min (r i).val (s i).val

@[to_additive]
private lemma splitLevel_prod {M : Type} [CommMonoid M] (r s : Levels k l) (j : Fin k) (f : ℕ → M) :
    (∏ i, f (splitLevel r s j i)) = f (r j).val * f (s j).val *
      ∏ i ∈ univ.erase j, f (min (r i).val (s i).val) := by
  rw [Fintype.prod_option, ← mul_prod_erase _ _ (mem_univ j), mul_assoc]
  simp only [splitLevel, if_true]
  refine congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl fun i hi => ?_))
  rw [if_neg (ne_of_mem_erase hi)]

private lemma hits_split {z : ℕ} (hz : 1 < z) (r s : Levels k l) (j : Fin k) :
    hits z (splitLevel r s j) = gain z r s j := by
  funext p
  rw [hits, splitLevel_sum r s j (fun i => hit z i p), gain]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => hit_min hz _ _ p)

theorem prod_estimates (k l : ℕ) : ∀ᶠ w : ℕ in atTop, ∀ z : ℕ, w ≤ z → ∀ r s : Levels k l,
    let P := zone w z l
    ((∏ p ∈ P, (1 + active z r s p * (1 + 4*k/(p:ℝ)) / p)) ≤ 2 * ∏ i, common w z r s i) ∧
    ∀ j : Fin k, ∀ R : ℕ, 1 < R →
      extra w z r s j * (3/4 - (2*log z / log R) * work r s j) ≤
        (∏ p ∈ P, (1 + gain z r s j p / p)) *
          (1 - ∑ p ∈ P, (1/(p:ℝ) + log p / log R) * (gain z r s j p / p)) := by
  filter_upwards [eventually_ge_atTop 2, quad_tail (4*k*k), quad_tail (k+1),
    quad_tail ((k+1)^2)] with w hw h₀ h₁ h₂
  intro z hwz r s
  have hz : 1 < z := hw.trans hwz
  constructor
  · let d (i : Fin k) := min (r i).val (s i).val
    have hd (i : Fin k) : d i ≤ l := (min_le_left _ _).trans (r i).isLt.le
    have ha : hits z d = active z r s := by
      funext p
      exact sum_congr rfl fun i _ => hit_min hz _ _ p
    rw [← ha]
    have hb : ∀ p, 0 ≤ hits z d p ∧ hits z d p ≤ k := by simpa using hits_bounds z d
    exact (inflated _ hb (h₀ z l)).trans
      (mul_le_mul_of_nonneg_left (hits_prod hz d hd).1 (by norm_num))
  · intro j R _
    have hd : ∀ i, splitLevel r s j i ≤ l := by
      rintro (_|i)
      · exact (r j).isLt.le
      · simp only [splitLevel]
        split
        · exact (s j).isLt.le
        · exact (min_le_left _ _).trans (r i).isLt.le
    have h := hits_lower (w := w) hz _ hd R (by simpa using h₁ z l) (by simpa using h₂ z l)
    rw [splitLevel_prod, splitLevel_sum r s j (fun i => (2:ℝ)^i), hits_split hz] at h
    exact h

end Erdos5.Av
