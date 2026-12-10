import Mathlib
import Submission.R970.Det14

/-!
# Sparse pair overlaps and a dictionary of rational sources

The Cauchy bound counts ordered pairs of incidences. Each diagonal pair costs
at most the whole test set; distinct pairs are charged the sparse overlap cap.

For rational sources, a common prime test divides the signed cross determinant.
The logarithmic prime-bin estimate from `Det14` therefore supplies the overlap
hypothesis. `dictionary` enumerates exactly the bounded-height sources with
the required density, and `globalDictionary` takes their union across cells.
-/

namespace Erdos970.Pair14

private theorem sum_hits {β : Type*} [DecidableEq β] {R S : Finset β} (h : S ⊆ R) :
    (∑ r ∈ R, if r ∈ S then (1 : ℝ) else 0) = S.card := by
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr h]

/-- Finite Cauchy packing: events of density at least `rho` with pairwise
intersection density at most `rho² / 2` have at most `2 / rho²` indices. -/
theorem card_le_of_pair_sparse {α β : Type*} [DecidableEq β]
    (X : Finset α) (R : Finset β) (E : α → Finset β) {rho : ℝ}
    (hrho : 0 < rho) (hR : R.Nonempty) (hsub : ∀ x ∈ X, E x ⊆ R)
    (hdense : ∀ x ∈ X, rho * R.card ≤ ((E x).card : ℝ))
    (hpair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ((E x ∩ E y).card : ℝ) ≤ (rho ^ 2 / 2) * R.card) :
    (X.card : ℝ) ≤ 2 / rho ^ 2 := by
  rcases X.eq_empty_or_nonempty with hX | hX
  · rw [hX, Finset.card_empty, Nat.cast_zero]
    positivity
  let : DecidableEq α := Classical.decEq α
  let d (r : β) : ℝ := (X.filter fun x => r ∈ E x).card
  let cap := (rho ^ 2 / 2) * R.card
  have hmean : X.card * (rho * R.card) ≤ ∑ r ∈ R, d r := calc
    _ = ∑ _x ∈ X, rho * R.card := by simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ X, ((E x).card : ℝ) := Finset.sum_le_sum hdense
    _ = ∑ x ∈ X, ∑ r ∈ R, if r ∈ E x then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun x hx => (sum_hits (hsub x hx)).symm
    _ = ∑ r ∈ R, ∑ x ∈ X, if r ∈ E x then (1 : ℝ) else 0 := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_boole, d]
  have henergy : (∑ t ∈ X ×ˢ X, ((E t.1 ∩ E t.2).card : ℝ)) = ∑ r ∈ R, d r ^ 2 := calc
    _ = ∑ t ∈ X ×ˢ X, ∑ r ∈ R, if r ∈ E t.1 ∩ E t.2 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun t ht =>
        (sum_hits (Finset.inter_subset_left.trans (hsub t.1 (Finset.mem_product.mp ht).1))).symm
    _ = ∑ r ∈ R, ∑ t ∈ X ×ˢ X, if r ∈ E t.1 ∩ E t.2 then (1 : ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hf : (X ×ˢ X).filter (fun t => r ∈ E t.1 ∩ E t.2) =
          (X.filter fun x => r ∈ E x) ×ˢ (X.filter fun x => r ∈ E x) := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]; tauto
      rw [Finset.sum_boole, hf, Finset.card_product, Nat.cast_mul, pow_two]
  have hupper : (∑ r ∈ R, d r ^ 2) ≤ X.card * (X.card * cap + R.card) := by
    rw [← henergy, Finset.sum_product]
    calc
      _ ≤ ∑ x ∈ X, ∑ y ∈ X, (cap + if y = x then (R.card : ℝ) else 0) := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
        by_cases h : y = x
        · subst y
          simp only [Finset.inter_self, if_true]
          exact (Nat.cast_le.mpr (Finset.card_le_card (hsub x hx))).trans
            (le_add_of_nonneg_left (by dsimp [cap]; positivity))
        · simpa only [if_neg h, add_zero] using hpair x hx y hy (Ne.symm h)
      _ = ∑ _x ∈ X, (X.card * cap + R.card) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [Finset.sum_add_distrib, hx, nsmul_eq_mul]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hcs := sq_sum_le_card_mul_sum_sq (s := R) (f := d)
  have h := (pow_le_pow_left₀ (by positivity : 0 ≤ X.card * (rho * R.card)) hmean 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg _)))
  have hn : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hm : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  apply (le_div_iff₀ (sq_pos_of_pos hrho)).mpr
  apply (mul_le_mul_iff_right₀ (show 0 < (X.card : ℝ) * (R.card : ℝ) ^ 2 by positivity)).mp
  dsimp only [cap] at h
  linarith only [h]

/-! ## Rational anchors and their common prime tests -/

/-- Physical height in canonical coordinates (in particular the denominator is positive). -/
def height (q : ℚ) : ℕ := max q.num.natAbs q.den

theorem height_pos (q : ℚ) : 0 < height q := lt_of_lt_of_le q.den_pos (le_max_right ..)

/-- Real-envelope form, directly compatible with a bound on `|num|` and `den`. -/
theorem height_le_iff {q : ℚ} {B : ℝ} :
    (height q : ℝ) ≤ B ↔ |(q.num : ℝ)| ≤ B ∧ (q.den : ℝ) ≤ B := by
  simp only [height, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, max_le_iff]

/-- Agreement with a signed label. Coprimality says the denominator is a unit
modulo `r`; the product congruence does not divide by a nonunit. -/
abbrev Fit (q : ℚ) (r : ℕ) (z : ℤ) : Prop :=
  q.den.Coprime r ∧ (q.den : ℤ) * z ≡ q.num [ZMOD (r : ℤ)]

/-- The notation `q.Fit r z` is available after `open Erdos970.Pair14`. -/
abbrev Rat.Fit (q : ℚ) (r : ℕ) (z : ℤ) : Prop := Pair14.Fit q r z

theorem fit_iff_isUnit_and_modEq {q : ℚ} {r : ℕ} {z : ℤ} :
    Fit q r z ↔ IsUnit (q.den : ZMod r) ∧ (q.den : ℤ) * z ≡ q.num [ZMOD (r : ℤ)] := by
  rw [ZMod.isUnit_iff_coprime]

/-- The true test set of a candidate, in a single cell `R`. -/
def fitSet (R : Finset ℕ) (a : ℕ → ℤ) (q : ℚ) : Finset ℕ := R.filter fun r => Fit q r (a r)

@[simp] theorem mem_fitSet {R : Finset ℕ} {a : ℕ → ℤ} {q : ℚ} {r : ℕ} :
    r ∈ fitSet R a q ↔ r ∈ R ∧ Fit q r (a r) := Finset.mem_filter

/-- The cross determinant of two canonical fractions. -/
def crossDet (q t : ℚ) : ℤ := q.num * t.den - t.num * q.den

theorem crossDet_eq_zero_iff {q t : ℚ} : crossDet q t = 0 ↔ q = t :=
  sub_eq_zero.trans Rat.eq_iff_mul_eq_mul.symm

/-- Cofitting forces divisibility, even without primality. -/
theorem dvd_crossDet {q t : ℚ} {r : ℕ} {z : ℤ} (hq : Fit q r z) (ht : Fit t r z) :
    (r : ℤ) ∣ crossDet q t := by
  have h : t.num * q.den ≡ q.num * t.den [ZMOD (r : ℤ)] := calc
    _ ≡ (t.den : ℤ) * z * q.den [ZMOD (r : ℤ)] := ht.2.symm.mul_right _
    _ = (q.den : ℤ) * z * t.den := by ring
    _ ≡ _ [ZMOD (r : ℤ)] := hq.2.mul_right _
  exact h.dvd

/-- Integer determinant bin containing all cofits; no hypotheses on the test set. -/
theorem cofit_subset_dvd (R : Finset ℕ) (a : ℕ → ℤ) (q t : ℚ) [dec : DecidableEq ℕ] :
    fitSet R a q ∩ fitSet R a t ⊆ R.filter fun r : ℕ => (r : ℤ) ∣ crossDet q t := by
  intro r hr
  obtain ⟨hq, ht⟩ := Finset.mem_inter.mp hr
  exact Finset.mem_filter.mpr
    ⟨(mem_fitSet.mp hq).1, dvd_crossDet (mem_fitSet.mp hq).2 (mem_fitSet.mp ht).2⟩

/-- For distinct sources every common prime is a prime factor of the cross determinant. -/
theorem cofit_subset_primeFactors (R : Finset ℕ) (a : ℕ → ℤ) {q t : ℚ} [dec : DecidableEq ℕ]
    (hP : ∀ r ∈ R, r.Prime) (hne : q ≠ t) :
    fitSet R a q ∩ fitSet R a t ⊆ (crossDet q t).natAbs.primeFactors := by
  intro r hr
  obtain ⟨hrR, hd⟩ := Finset.mem_filter.mp (cofit_subset_dvd R a q t hr)
  apply (hP r hrR).mem_primeFactors _ (Int.natAbs_ne_zero.mpr (crossDet_eq_zero_iff.not.mpr hne))
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

theorem abs_crossDet_le {q t : ℚ} {B : ℝ} (hq : (height q : ℝ) ≤ B) (ht : (height t : ℝ) ≤ B) :
    |(crossDet q t : ℝ)| ≤ 2 * B ^ 2 := by
  have hB := (Nat.cast_nonneg (height q) : 0 ≤ (height q : ℝ)).trans hq
  obtain ⟨hn, hd⟩ := height_le_iff.mp hq
  obtain ⟨hn', hd'⟩ := height_le_iff.mp ht
  calc
    _ ≤ |(q.num : ℝ)| * t.den + |(t.num : ℝ)| * q.den := by
      simpa [crossDet, abs_mul] using abs_sub ((q.num : ℝ) * t.den) ((t.num : ℝ) * q.den)
    _ ≤ B * B + B * B := add_le_add (mul_le_mul hn hd' (Nat.cast_nonneg _) hB)
      (mul_le_mul hn' hd (Nat.cast_nonneg _) hB)
    _ = _ := by ring

/-- Logarithmic overlap cap. The bound uses the full prime bin, not a count of
all integer divisors, and is uniform in the signed labels. -/
theorem cofit_card_le (R : Finset ℕ) (a : ℕ → ℤ) {q t : ℚ} {B : ℝ} [dec : DecidableEq ℕ]
    (hP : ∀ r ∈ R, r.Prime) (hq : (height q : ℝ) ≤ B) (ht : (height t : ℝ) ≤ B) (hne : q ≠ t) :
    ((fitSet R a q ∩ fitSet R a t).card : ℝ) ≤ Real.log (2 * B ^ 2) / Real.log 2 :=
  (Nat.cast_le.mpr (Finset.card_le_card (cofit_subset_dvd R a q t))).trans <|
    Det14.prime_bin_bound_of_le _ R hP (crossDet_eq_zero_iff.not.mpr hne) (abs_crossDet_le hq ht)

/-! ## Exact finite enumeration -/

/-- Enumerate `[-N,N] × [1,N]`, keeping only reduced pairs. The result is
computable, with no arbitrary finite witness or quotient representatives. -/
def anchors (N : ℕ) : Finset ℚ :=
  -- Use the computable integer order, rather than a conditional-completeness instance.
  let _ : Preorder ℤ := Int.instLinearOrder.toPartialOrder.toPreorder
  ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc 1 N).filter fun t => t.1.natAbs.Coprime t.2).image
    fun t => mkRat t.1 t.2

@[simp] theorem mem_anchors {q : ℚ} {N : ℕ} : q ∈ anchors N ↔ height q ≤ N := by
  constructor
  · intro h
    obtain ⟨⟨n, d⟩, hp, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hb, hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hn, hd⟩ := Finset.mem_product.mp hb
    have hn' : n.natAbs ≤ N := by
      have hs : (n.natAbs : ℤ) ≤ N := by
        simpa only [Int.natCast_natAbs, abs_le] using Finset.mem_Icc.mp hn
      exact_mod_cast hs
    obtain ⟨hd₀, hdN⟩ := Finset.mem_Icc.mp hd
    rw [← Rat.mk_eq_mkRat n d (Nat.ne_of_gt hd₀) hc]
    exact max_le hn' hdN
  · intro h
    obtain ⟨hn, hd⟩ := max_le_iff.mp h
    refine Finset.mem_image.mpr
      ⟨(q.num, q.den), Finset.mem_filter.mpr ⟨?_, q.reduced⟩, Rat.mkRat_self q⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ⟨q.den_pos, hd⟩⟩
    have hs : (q.num.natAbs : ℤ) ≤ N := by exact_mod_cast hn
    simpa only [Int.natCast_natAbs, abs_le] using hs

/-- Computable dictionary for integer height and match-count cutoffs. -/
def dictionaryNat (N : ℕ) (R : Finset ℕ) (a : ℕ → ℤ) (k : ℕ) : Finset ℚ :=
  (anchors N).filter fun q => k ≤ (fitSet R a q).card

@[simp] theorem mem_dictionaryNat {N k : ℕ} {R : Finset ℕ} {a : ℕ → ℤ} {q : ℚ} :
    q ∈ dictionaryNat N R a k ↔ height q ≤ N ∧ k ≤ (fitSet R a q).card := by
  simp only [dictionaryNat, Finset.mem_filter, mem_anchors]

/-- The per-cell dictionary: all and only reduced sources of real height at
most `B` fitting at least `beta * R.card` tests. For height `H³` set `B := H^3`.
Only the floor and ceiling of the real cutoffs are needed. -/
noncomputable def dictionary (B : ℝ) (R : Finset ℕ) (a : ℕ → ℤ) (beta : ℝ) : Finset ℚ :=
  dictionaryNat ⌊B⌋₊ R a ⌈beta * R.card⌉₊

@[simp] theorem mem_dictionary {B beta : ℝ} {R : Finset ℕ} {a : ℕ → ℤ} {q : ℚ} :
    q ∈ dictionary B R a beta ↔ (height q : ℝ) ≤ B ∧ beta * R.card ≤ ((fitSet R a q).card : ℝ) := by
  simp only [dictionary, mem_dictionaryNat, Nat.le_floor_iff' (height_pos q).ne', Nat.ceil_le]

/-- Completeness with a witness subfamily: a source need not identify all the
primes on which it fits before it can be put in the dictionary. -/
theorem mem_dictionary_of_fitsOn {B beta : ℝ} {R S : Finset ℕ} {a : ℕ → ℤ} {q : ℚ}
    (hq : (height q : ℝ) ≤ B) (hSR : S ⊆ R) (hdense : beta * R.card ≤ (S.card : ℝ))
    (hf : ∀ r ∈ S, Fit q r (a r)) : q ∈ dictionary B R a beta := by
  have hs : S ⊆ fitSet R a q := fun r hr => mem_fitSet.mpr ⟨hSR hr, hf r hr⟩
  exact mem_dictionary.mpr ⟨hq, hdense.trans (Nat.cast_le.mpr (Finset.card_le_card hs))⟩

/-- Any finite family of bounded-height sources fitting a `beta` fraction of
this cell has size at most `2 / beta²` once the logarithmic bin is sparse. -/
theorem card_le_of_dense_fits (X : Finset ℚ) (R : Finset ℕ) (a : ℕ → ℤ) {B beta : ℝ}
    (hbeta : 0 < beta) (hR : R.Nonempty) (hP : ∀ r ∈ R, r.Prime)
    (hheight : ∀ q ∈ X, (height q : ℝ) ≤ B)
    (hdense : ∀ q ∈ X, beta * R.card ≤ ((fitSet R a q).card : ℝ))
    (hlog : Real.log (2 * B ^ 2) / Real.log 2 ≤ (beta ^ 2 / 2) * R.card) :
    (X.card : ℝ) ≤ 2 / beta ^ 2 :=
  card_le_of_pair_sparse X R (fitSet R a) hbeta hR (fun _ _ => Finset.filter_subset _ _) hdense
    fun _ hq _ ht hne => (cofit_card_le R a hP (hheight _ hq) (hheight _ ht) hne).trans hlog

/-- Explicit polynomial cap on the *complete* dictionary in a prime cell. -/
theorem dictionary_card_le (R : Finset ℕ) (a : ℕ → ℤ) {B beta : ℝ}
    (hbeta : 0 < beta) (hR : R.Nonempty) (hP : ∀ r ∈ R, r.Prime)
    (hlog : Real.log (2 * B ^ 2) / Real.log 2 ≤ (beta ^ 2 / 2) * R.card) :
    ((dictionary B R a beta).card : ℝ) ≤ 2 / beta ^ 2 :=
  card_le_of_dense_fits _ R a hbeta hR hP (fun _ hq => (mem_dictionary.mp hq).1)
    (fun _ hq => (mem_dictionary.mp hq).2) hlog

/-- One global dictionary over a finite collection of cells. Cells need not be
disjoint. A source fitting in any one cell is included just once. -/
noncomputable def globalDictionary {ι : Type*} (I : Finset ι) (B : ℝ) (R : ι → Finset ℕ)
    (a : ℕ → ℤ) (beta : ℝ) : Finset ℚ := I.biUnion fun i => dictionary B (R i) a beta

@[simp] theorem mem_globalDictionary {ι : Type*} {I : Finset ι} {B beta : ℝ} {R : ι → Finset ℕ}
    {a : ℕ → ℤ} {q : ℚ} : q ∈ globalDictionary I B R a beta ↔
    ∃ i ∈ I, (height q : ℝ) ≤ B ∧ beta * (R i).card ≤ ((fitSet (R i) a q).card : ℝ) := by
  simp only [globalDictionary, Finset.mem_biUnion, mem_dictionary]

/-- The global dictionary costs only one polynomial cap per cell. -/
theorem globalDictionary_card_le {ι : Type*} (I : Finset ι) (R : ι → Finset ℕ) (a : ℕ → ℤ)
    {B beta : ℝ} (hbeta : 0 < beta) (hR : ∀ i ∈ I, (R i).Nonempty)
    (hP : ∀ i ∈ I, ∀ r ∈ R i, r.Prime)
    (hlog : ∀ i ∈ I, Real.log (2 * B ^ 2) / Real.log 2 ≤ (beta ^ 2 / 2) * (R i).card) :
    ((globalDictionary I B R a beta).card : ℝ) ≤ I.card * (2 / beta ^ 2) := calc
  _ ≤ ((∑ i ∈ I, (dictionary B (R i) a beta).card : ℕ) : ℝ) := Nat.cast_le.mpr Finset.card_biUnion_le
  _ = ∑ i ∈ I, ((dictionary B (R i) a beta).card : ℝ) := Nat.cast_sum ..
  _ ≤ ∑ _i ∈ I, 2 / beta ^ 2 := Finset.sum_le_sum fun i hi =>
    dictionary_card_le (R i) a hbeta (hR i hi) (hP i hi) (hlog i hi)
  _ = _ := by simp [nsmul_eq_mul]

end Erdos970.Pair14
