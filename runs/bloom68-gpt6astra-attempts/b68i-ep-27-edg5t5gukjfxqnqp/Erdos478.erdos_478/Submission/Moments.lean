import Mathlib

/-!
# Finite collision moments and a conditional reduction for Erdős problem 478

This file proves finite identities and a conditional reduction. It does not
assert the factorial-residue density conjecture (or its negation).

For a map on a finite set, `collisionMoment s f r` is the sum of the binomial
coefficients `choose (multiplicity s f a) r` over its image.  For positive `r`,
this is also the sum over any finite codomain containing that image.  The
alternating partial sum is indexed by `range n`: its summand at `r` uses
`C_(r+1)`, so it includes the positive orders 1 through n.

Main results:
* `alternatingMoment_eq_card_sub_remainder`: an exact finite signed-remainder identity;
* `image_card_eq_alternatingMoment` and `bonferroni`: full inclusion-exclusion and
  its even/odd truncation inequalities;
* `image_density_tendsto_poisson`: a general conditional moment criterion;
* `stauduhar_of_higher_collision_moments`: the precise factorial-density target,
  conditional on the limits `C_r(p)/p → 1/r!` for every fixed `r ≥ 2`;
* `factorialMoment_two_eq_sum_polynomial_roots`: the exact expression for `C₂`
  as a sum of distinct root counts of `∏_{j=1}^h (X+j) - 1` over `ZMod p`.

The higher moment limits for factorials are not established here.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace Factorial478Moments

variable {α β : Type*} [DecidableEq β]

/-- The number of points of `s` mapping to `a`. -/
def multiplicity (s : Finset α) (f : α → β) (a : β) : ℕ :=
  (s.filter (fun x => f x = a)).card

/-- The unordered collision moment of order `r` (summed over occupied values). -/
def collisionMoment (s : Finset α) (f : α → β) (r : ℕ) : ℕ :=
  ∑ a ∈ s.image f, (multiplicity s f a).choose r

/-- The first `n` terms of the inclusion-exclusion sum, with real coefficients. -/
def alternatingMoment (s : Finset α) (f : α → β) (n : ℕ) : ℝ :=
  ∑ r ∈ range n, (-1 : ℝ) ^ r * (collisionMoment s f (r + 1) : ℝ)

/-- The nonnegative remainder in the finite Bonferroni identity. -/
def collisionRemainder (s : Finset α) (f : α → β) (n : ℕ) : ℕ :=
  ∑ a ∈ s.image f, (multiplicity s f a - 1).choose n

theorem multiplicity_pos {s : Finset α} {f : α → β} {a : β}
    (ha : a ∈ s.image f) : 0 < multiplicity s f a := by
  obtain ⟨x, hx, hfx⟩ := mem_image.mp ha
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hfx⟩⟩

theorem multiplicity_le_card (s : Finset α) (f : α → β) (a : β) :
    multiplicity s f a ≤ s.card := card_filter_le _ _

@[simp] theorem collisionMoment_one (s : Finset α) (f : α → β) :
    collisionMoment s f 1 = s.card := by
  simp only [collisionMoment, Nat.choose_one_right]
  exact (card_eq_sum_card_image f s).symm

/-- A scalar form of the exact remainder identity, valid for every positive multiplicity. -/
theorem alternating_choose_remainder {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∑ r ∈ range n, (-1 : ℝ) ^ r * (m.choose (r + 1) : ℝ)) =
      1 - (-1 : ℝ) ^ n * ((m - 1).choose n : ℝ) := by
  have hm' : m - 1 + 1 = m := by omega
  have h := Int.alternating_sum_range_choose_eq_choose (n := m - 1) (m := n)
  rw [hm'] at h
  have hr : (∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ)) =
      (-1 : ℝ) ^ n * ((m - 1).choose n : ℝ) := by
    exact_mod_cast h
  rw [sum_range_succ'] at hr
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at hr
  have hs : (∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * (m.choose (k + 1) : ℝ)) =
      -(∑ k ∈ range n, (-1 : ℝ) ^ k * (m.choose (k + 1) : ℝ)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    rw [pow_succ]
    ring
  rw [hs] at hr
  linarith

/-- Exact finite collision-moment formula, including its signed remainder. -/
theorem alternatingMoment_eq_card_sub_remainder (s : Finset α) (f : α → β) (n : ℕ) :
    alternatingMoment s f n = (s.image f).card -
      (-1 : ℝ) ^ n * (collisionRemainder s f n : ℝ) := by
  unfold alternatingMoment collisionMoment collisionRemainder
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    (∑ a ∈ s.image f, ∑ r ∈ range n,
        (-1 : ℝ) ^ r * ((multiplicity s f a).choose (r + 1) : ℝ)) =
        ∑ a ∈ s.image f, (1 - (-1 : ℝ) ^ n *
          ((multiplicity s f a - 1).choose n : ℝ)) := by
      apply sum_congr rfl
      intro a ha
      exact alternating_choose_remainder (multiplicity_pos ha) n
    _ = _ := by simp [sum_sub_distrib]

/-- The full finite inclusion-exclusion identity, truncated at the domain size. -/
theorem image_card_eq_alternatingMoment (s : Finset α) (f : α → β) :
    ((s.image f).card : ℝ) = alternatingMoment s f s.card := by
  rw [alternatingMoment_eq_card_sub_remainder]
  have hzero : collisionRemainder s f s.card = 0 := by
    apply sum_eq_zero
    intro a ha
    exact Nat.choose_eq_zero_of_lt (by
      have := multiplicity_pos ha
      have := multiplicity_le_card s f a
      omega)
  rw [hzero]
  simp

/-- Even truncations are lower bounds (also valid for `K = 0`). -/
theorem bonferroni_even (s : Finset α) (f : α → β) (K : ℕ) :
    alternatingMoment s f (2 * K) ≤ ((s.image f).card : ℝ) := by
  rw [alternatingMoment_eq_card_sub_remainder]
  have hsign : (-1 : ℝ) ^ (2 * K) = 1 := by simp [pow_mul]
  rw [hsign, one_mul]
  exact sub_le_self _ (Nat.cast_nonneg _)

/-- Odd truncations are upper bounds. -/
theorem bonferroni_odd (s : Finset α) (f : α → β) (K : ℕ) :
    ((s.image f).card : ℝ) ≤ alternatingMoment s f (2 * K + 1) := by
  rw [alternatingMoment_eq_card_sub_remainder]
  have hsign : (-1 : ℝ) ^ (2 * K + 1) = -1 := by simp [pow_add, pow_mul]
  rw [hsign, neg_one_mul, sub_neg_eq_add]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- Bonferroni bounds in the usual `2K` / `2K-1` indexing. -/
theorem bonferroni (s : Finset α) (f : α → β) {K : ℕ} (hK : 0 < K) :
    alternatingMoment s f (2 * K) ≤ ((s.image f).card : ℝ) ∧
      ((s.image f).card : ℝ) ≤ alternatingMoment s f (2 * K - 1) := by
  refine ⟨bonferroni_even s f K, ?_⟩
  have h : 2 * K - 1 = 2 * (K - 1) + 1 := by omega
  rw [h]
  exact bonferroni_odd s f (K - 1)

/-- Empty fibers do not contribute to any positive collision moment. -/
theorem collisionMoment_eq_sum_of_image_subset (s : Finset α) (f : α → β)
    (t : Finset β) (hst : s.image f ⊆ t) {r : ℕ} (hr : 0 < r) :
    collisionMoment s f r = ∑ a ∈ t, (multiplicity s f a).choose r := by
  apply sum_subset hst
  intro a hat ha
  have hm : multiplicity s f a = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro x hx hfx
    exact ha (mem_image.mpr ⟨x, hx, hfx⟩)
  rw [hm]
  exact Nat.choose_eq_zero_of_lt hr

/-- The second collision moment counts unordered equal-value pairs, represented
by their increasing ordering. -/
theorem collisionMoment_two_eq_card_pairs [LinearOrder α]
    (s : Finset α) (f : α → β) :
    collisionMoment s f 2 =
      ((s ×ˢ s).filter (fun xy => xy.1 < xy.2 ∧ f xy.1 = f xy.2)).card := by
  let t := (s ×ˢ s).filter (fun xy => xy.1 < xy.2 ∧ f xy.1 = f xy.2)
  have hmap : (t : Set (α × α)).MapsTo (fun xy => f xy.1) (s.image f) := by
    intro xy hxy
    exact mem_image_of_mem f (mem_product.mp (mem_filter.mp hxy).1).1
  rw [collisionMoment, card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro a ha
  rw [multiplicity, ← card_product_filter_lt]
  congr 1
  ext xy
  simp only [t, mem_filter, mem_product]
  aesop

/-- Decomposition of the second moment on `range p` by the positive gap
between the two equal-value positions. -/
theorem collisionMoment_range_two_eq_sum_gaps (p : ℕ) (f : ℕ → β) :
    collisionMoment (range p) f 2 =
      ∑ h ∈ Ico 1 p, ((range (p - h)).filter (fun x => f x = f (x + h))).card := by
  rw [collisionMoment_two_eq_card_pairs]
  let t := ((range p) ×ˢ (range p)).filter
    (fun xy => xy.1 < xy.2 ∧ f xy.1 = f xy.2)
  have hmap : (t : Set (ℕ × ℕ)).MapsTo (fun xy => xy.2 - xy.1) (Ico 1 p) := by
    intro xy hxy
    change xy ∈ t at hxy
    change xy.2 - xy.1 ∈ Ico 1 p
    simp only [t, mem_filter, mem_product, mem_range] at hxy
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro h hh
  have hh' := mem_Ico.mp hh
  apply card_bij (fun xy _ => xy.1)
  · intro xy hxy
    simp only [t, mem_filter, mem_product, mem_range] at hxy
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), ?_⟩
    have heq : xy.1 + h = xy.2 := by omega
    rw [heq]
    exact hxy.1.2.2
  · intro xy hxy uv huv heq
    simp only [t, mem_filter, mem_product, mem_range] at hxy huv
    apply Prod.ext heq
    omega
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    refine ⟨(x, x + h), ?_, rfl⟩
    simp only [t, mem_filter, mem_product, mem_range]
    exact ⟨⟨⟨by omega, by omega⟩, by omega, hx.2⟩, by omega⟩

/-- Alternating partial sums of a proposed limiting moment sequence. -/
def alternatingPartial (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ range n, (-1 : ℝ) ^ r * u (r + 1)

/-- Only finitely many moment limits are needed for each fixed truncation. -/
theorem tendsto_alternatingMoment {ι : Type*} (l : Filter ι)
    (s : ι → Finset α) (f : ι → α → β) (b : ι → ℝ) (u : ℕ → ℝ)
    (hm : ∀ r : ℕ, 0 < r →
      Tendsto (fun i => (collisionMoment (s i) (f i) r : ℝ) / b i) l (𝓝 (u r)))
    (n : ℕ) :
    Tendsto (fun i => alternatingMoment (s i) (f i) n / b i) l
      (𝓝 (alternatingPartial u n)) := by
  simpa only [alternatingMoment, alternatingPartial, sum_div, mul_div_assoc] using
    (tendsto_finsetSum (range n) (fun r _ => (hm (r + 1) (by omega)).const_mul
      ((-1 : ℝ) ^ r)))

/-- A general conditional density criterion.  Bonferroni bounds allow the
truncation order to be sent to infinity *after* each fixed-order moment limit;
no uniform-in-order estimate and no exchange of two infinite limits is assumed. -/
theorem image_density_tendsto_of_collision_moments {ι : Type*} (l : Filter ι)
    (s : ι → Finset α) (f : ι → α → β) (b : ι → ℝ) (u : ℕ → ℝ) (L : ℝ)
    (hb : ∀ᶠ i in l, 0 ≤ b i)
    (hm : ∀ r : ℕ, 0 < r →
      Tendsto (fun i => (collisionMoment (s i) (f i) r : ℝ) / b i) l (𝓝 (u r)))
    (hu : Tendsto (alternatingPartial u) atTop (𝓝 L)) :
    Tendsto (fun i => ((s i |>.image (f i)).card : ℝ) / b i) l (𝓝 L) := by
  have heven : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
    tendsto_atTop_mono (fun K => by dsimp; omega) tendsto_id
  have hodd : Tendsto (fun K : ℕ => 2 * K + 1) atTop atTop :=
    tendsto_atTop_mono (fun K => by dsimp; omega) tendsto_id
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨K, hK⟩ := ((tendsto_order.mp (hu.comp heven)).1 a ha).exists
    have hlim := tendsto_alternatingMoment l s f b u hm (2 * K)
    filter_upwards [(tendsto_order.mp hlim).1 a hK, hb] with i hi hbi
    exact hi.trans_le (div_le_div_of_nonneg_right (bonferroni_even (s i) (f i) K) hbi)
  · intro a ha
    obtain ⟨K, hK⟩ := ((tendsto_order.mp (hu.comp hodd)).2 a ha).exists
    have hlim := tendsto_alternatingMoment l s f b u hm (2 * K + 1)
    filter_upwards [(tendsto_order.mp hlim).2 a hK, hb] with i hi hbi
    exact (div_le_div_of_nonneg_right (bonferroni_odd (s i) (f i) K) hbi).trans_lt hi

/-- The limiting partial sums for Poisson(1) binomial moments. -/
theorem poisson_alternatingPartial_eq (n : ℕ) :
    alternatingPartial (fun r => 1 / (r.factorial : ℝ)) n =
      1 - ∑ r ∈ range (n + 1), (-1 : ℝ) ^ r / (r.factorial : ℝ) := by
  rw [sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have hs : (∑ r ∈ range n, (-1 : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ)) =
      -alternatingPartial (fun r => 1 / (r.factorial : ℝ)) n := by
    unfold alternatingPartial
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro r hr
    rw [pow_succ]
    ring
  rw [hs]
  ring

/-- The Poisson(1) Bonferroni endpoints converge to `1 - exp(-1)`. -/
theorem tendsto_poisson_alternatingPartial :
    Tendsto (alternatingPartial (fun r => 1 / (r.factorial : ℝ))) atTop
      (𝓝 (1 - 1 / Real.exp 1)) := by
  have hs : HasSum (fun r : ℕ => (-1 : ℝ) ^ r / (r.factorial : ℝ)) (Real.exp (-1)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_apply, ← poisson_alternatingPartial_eq, Real.exp_neg, one_div] using h

/-- If every positive collision moment, divided by the scale, converges to `1/r!`,
the image density converges to `1 - 1/e`.  This is a conditional theorem. -/
theorem image_density_tendsto_poisson {ι : Type*} (l : Filter ι)
    (s : ι → Finset α) (f : ι → α → β) (b : ι → ℝ)
    (hb : ∀ᶠ i in l, 0 ≤ b i)
    (hm : ∀ r : ℕ, 0 < r →
      Tendsto (fun i => (collisionMoment (s i) (f i) r : ℝ) / b i) l
        (𝓝 (1 / (r.factorial : ℝ)))) :
    Tendsto (fun i => ((s i |>.image (f i)).card : ℝ) / b i) l
      (𝓝 (1 - 1 / Real.exp 1)) :=
  image_density_tendsto_of_collision_moments l s f b _ _ hb hm
    tendsto_poisson_alternatingPartial

/-- Factorial collision moments use exactly the domain `0, ..., p-1`. -/
def factorialMoment (p r : ℕ) : ℕ :=
  collisionMoment (range p) (fun k => k.factorial % p) r

@[simp] theorem factorialMoment_one (p : ℕ) : factorialMoment p 1 = p := by
  simp [factorialMoment]

/-- Adding `0!` to the usual domain does not change the image, since `0! = 1!`. -/
theorem factorial_image_range_eq_Ico (p : ℕ) (hp : 2 ≤ p) :
    (range p).image (fun k => k.factorial % p) =
      (Ico 1 p).image (fun k => k.factorial % p) := by
  apply Subset.antisymm
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    by_cases hk0 : k = 0
    · exact mem_image.mpr ⟨1, mem_Ico.mpr ⟨by omega, by omega⟩, by simp [hk0]⟩
    · exact mem_image.mpr ⟨k, mem_Ico.mpr ⟨by omega, mem_range.mp hk⟩, rfl⟩
  · apply image_subset_image
    intro k hk
    exact mem_range.mpr (mem_Ico.mp hk).2

/-- **Conditional Stauduhar reduction**, in exactly the filter and target
normalization used in `Submission/Spec.lean`.  The moment limits are hypotheses,
not conclusions of this file. -/
theorem stauduhar_of_collision_moments
    (hm : ∀ r : ℕ, 0 < r →
      Tendsto (fun p : ℕ => (factorialMoment p r : ℝ) / p)
        (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 (1 / (r.factorial : ℝ)))) :
    Tendsto (fun p : ℕ =>
      (((Ico 1 p).image (fun k => k.factorial % p)).card : ℝ) / p)
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 (1 - 1 / Real.exp 1)) := by
  have hd := image_density_tendsto_poisson
    (atTop ⊓ principal {p : ℕ | p.Prime})
    (fun p : ℕ => range p) (fun p k : ℕ => k.factorial % p) (fun p : ℕ => (p : ℝ))
    (Eventually.of_forall (fun p => Nat.cast_nonneg p)) hm
  have hprime : ∀ᶠ p in (atTop ⊓ principal {p : ℕ | p.Prime}), p.Prime :=
    Eventually.filter_mono inf_le_right (by simp)
  apply hd.congr'
  filter_upwards [hprime] with p hp
  rw [factorial_image_range_eq_Ico p hp.two_le]

/-- The first normalized moment already has the required limit; thus the
conditional criterion only needs genuinely new estimates in orders at least 2. -/
theorem stauduhar_of_higher_collision_moments
    (hm : ∀ r : ℕ, 2 ≤ r →
      Tendsto (fun p : ℕ => (factorialMoment p r : ℝ) / p)
        (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 (1 / (r.factorial : ℝ)))) :
    Tendsto (fun p : ℕ =>
      (((Ico 1 p).image (fun k => k.factorial % p)).card : ℝ) / p)
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 (1 - 1 / Real.exp 1)) := by
  apply stauduhar_of_collision_moments
  intro r hr
  by_cases hr1 : r = 1
  · subst r
    have hprime : ∀ᶠ p in (atTop ⊓ principal {p : ℕ | p.Prime}), p.Prime :=
      Eventually.filter_mono inf_le_right (by simp)
    have heq : (fun p : ℕ => (factorialMoment p 1 : ℝ) / p) =ᶠ[
        atTop ⊓ principal {p : ℕ | p.Prime}] (fun _ => (1 : ℝ)) := by
      filter_upwards [hprime] with p hp
      simp [hp.ne_zero]
    simpa using tendsto_const_nhds.congr' heq.symm
  · exact hm r (by omega)

/-- The product `(x+1)...(x+h)` in the residue ring. -/
def risingProduct {p : ℕ} (h : ℕ) (x : ZMod p) : ZMod p :=
  ∏ j ∈ range h, (x + ((j + 1 : ℕ) : ZMod p))

/-- Factorial cancellation is available for all indices below the prime. -/
theorem factorial_cast_ne_zero (p x : ℕ) [Fact p.Prime] (hx : x < p) :
    (x.factorial : ZMod p) ≠ 0 := by
  intro hzero
  have hdvd : p ∣ x.factorial := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  exact (not_le_of_gt hx) ((Fact.out : p.Prime).dvd_factorial.mp hdvd)

/-- The factorial ratio is the rising product, before any cancellation. -/
theorem factorial_mul_risingProduct (p x h : ℕ) :
    (x.factorial : ZMod p) * risingProduct h (x : ZMod p) =
      ((x + h).factorial : ZMod p) := by
  rw [← Nat.factorial_mul_ascFactorial x h, Nat.cast_mul]
  congr 1
  rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  unfold risingProduct
  apply prod_congr rfl
  intro j hj
  push_cast
  ring

/-- A factorial collision at gap `h` is exactly the equation
`(x+1)...(x+h) = 1` in the prime field. -/
theorem factorial_gap_eq_iff (p x h : ℕ) [Fact p.Prime] (hx : x < p) :
    x.factorial % p = (x + h).factorial % p ↔
      risingProduct h (x : ZMod p) = 1 := by
  rw [← ZMod.natCast_eq_natCast_iff', ← factorial_mul_risingProduct p x h]
  constructor
  · intro heq
    apply mul_left_cancel₀ (factorial_cast_ne_zero p x hx)
    simpa using heq.symm
  · intro heq
    rw [heq, mul_one]

/-- If the interval reaches `p`, one factor is zero.  In particular, the last
`h` representatives excluded by the gap parametrization cannot be roots. -/
theorem risingProduct_eq_zero_of_wrap (p x h : ℕ) (hx : x < p) (hwrap : p ≤ x + h) :
    risingProduct h (x : ZMod p) = 0 := by
  unfold risingProduct
  apply prod_eq_zero (i := p - x - 1)
  · exact mem_range.mpr (by omega)
  · have heq : x + (p - x - 1 + 1) = p := by omega
    rw [← Nat.cast_add, heq, ZMod.natCast_self]

/-- Number of distinct roots of the gap equation in the entire residue field. -/
def gapRootCount (p h : ℕ) [NeZero p] : ℕ :=
  (univ.filter (fun x : ZMod p => risingProduct h x = 1)).card

/-- Exact equality with the full-field root count, not a heuristic replacement
of the short interval by the field.  It holds for every gap size. -/
theorem factorial_gap_count_eq_rootCount (p h : ℕ) [Fact p.Prime] :
    ((range (p - h)).filter
      (fun x => x.factorial % p = (x + h).factorial % p)).card = gapRootCount p h := by
  unfold gapRootCount
  apply card_bij (fun (x : ℕ) _ => (x : ZMod p))
  · intro x hx
    obtain ⟨hx, heq⟩ := mem_filter.mp hx
    have hxp : x < p := by have := mem_range.mp hx; omega
    exact mem_filter.mpr ⟨mem_univ _, (factorial_gap_eq_iff p x h hxp).mp heq⟩
  · intro x hx y hy hxy
    have hxp : x < p := by have := mem_range.mp (mem_filter.mp hx).1; omega
    have hyp : y < p := by have := mem_range.mp (mem_filter.mp hy).1; omega
    simpa only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hxp,
      Nat.mod_eq_of_lt hyp] using hxy
  · intro x hx
    have hroot := (mem_filter.mp hx).2
    have hlt : x.val + h < p := by
      by_contra hnot
      have hz := risingProduct_eq_zero_of_wrap p x.val h x.val_lt (by omega)
      rw [ZMod.natCast_zmod_val, hroot] at hz
      exact one_ne_zero hz
    refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩,
      ZMod.natCast_zmod_val x⟩
    apply (factorial_gap_eq_iff p x.val h x.val_lt).mpr
    simpa only [ZMod.natCast_zmod_val] using hroot

/-- The exact second-moment/root-count identity for actual factorials. -/
theorem factorialMoment_two_eq_sum_rootCount (p : ℕ) [Fact p.Prime] :
    factorialMoment p 2 = ∑ h ∈ Ico 1 p, gapRootCount p h := by
  rw [factorialMoment, collisionMoment_range_two_eq_sum_gaps]
  apply sum_congr rfl
  intro h hh
  exact factorial_gap_count_eq_rootCount p h

/-- The gap polynomial `∏_{j=1}^h (X+j) - 1`, with `j` represented as `j+1`
for `j ∈ range h`. -/
def gapPolynomial (p h : ℕ) : Polynomial (ZMod p) :=
  (∏ j ∈ range h, (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ZMod p))) - 1

theorem gapPolynomial_eval (p h : ℕ) (x : ZMod p) :
    (gapPolynomial p h).eval x = risingProduct h x - 1 := by
  simp [gapPolynomial, risingProduct, Polynomial.eval_prod]

/-- A polynomial formulation of the exact second-moment identity.  Roots are
counted as distinct field elements, not with algebraic multiplicity. -/
theorem factorialMoment_two_eq_sum_polynomial_roots (p : ℕ) [Fact p.Prime] :
    factorialMoment p 2 = ∑ h ∈ Ico 1 p,
      (univ.filter (fun x : ZMod p => (gapPolynomial p h).IsRoot x)).card := by
  rw [factorialMoment_two_eq_sum_rootCount]
  apply sum_congr rfl
  intro h hh
  unfold gapRootCount
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, Polynomial.IsRoot, gapPolynomial_eval,
    sub_eq_zero]

end Factorial478Moments
