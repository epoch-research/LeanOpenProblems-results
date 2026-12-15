import FormalConjecturesUtil

/-!
# A moment reduction for Erdős problem 478

For a finite map, the binomial moments of its fibre sizes give upper and lower
Bonferroni bounds for the size of its image.  Passing to the exponential
series proves the desired conditional reduction for factorial residues.  The
first-moment hypothesis is automatic, so only moments of order at least two
remain to be established.
-/

open Finset Filter
open scoped Topology

namespace Erdos478

/-- The first `m` nonconstant terms in the inclusion-exclusion expansion for a fibre of size `n`. -/
def partialBinomialSum (n m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * (n.choose (i + 1) : ℝ)

/-- The exact remainder for a nonempty fibre. -/
theorem partialBinomialSum_succ (n m : ℕ) :
    partialBinomialSum (n + 1) m = 1 - (-1 : ℝ) ^ m * (n.choose m : ℝ) := by
  have hz := @Int.alternating_sum_range_choose_eq_choose n m
  have hr : (∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((n + 1).choose i : ℝ)) =
      (-1 : ℝ) ^ m * (n.choose m : ℝ) := by
    exact_mod_cast hz
  rw [sum_range_succ'] at hr
  have hsum : (∑ i ∈ range m, (-1 : ℝ) ^ (i + 1) * ((n + 1).choose (i + 1) : ℝ)) =
      -partialBinomialSum (n + 1) m := by
    rw [partialBinomialSum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [pow_succ]
    ring
  rw [hsum] at hr
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hr
  linarith

/-- Even truncations underestimate the indicator of a nonempty fibre. -/
theorem partialBinomialSum_even_le (n m : ℕ) :
    partialBinomialSum n (2 * m) ≤ (if n = 0 then 0 else 1) := by
  cases n with
  | zero => simp [partialBinomialSum]
  | succ n =>
    rw [partialBinomialSum_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte, (even_two_mul m).neg_one_pow, one_mul]
    have : (0 : ℝ) ≤ (n.choose (2 * m) : ℝ) := Nat.cast_nonneg _
    linarith

/-- Odd truncations overestimate the indicator of a nonempty fibre. -/
theorem le_partialBinomialSum_odd (n m : ℕ) :
    (if n = 0 then 0 else 1) ≤ partialBinomialSum n (2 * m + 1) := by
  cases n with
  | zero => simp [partialBinomialSum]
  | succ n =>
    rw [partialBinomialSum_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ, (even_two_mul m).neg_one_pow,
      one_mul, neg_mul, one_mul]
    have : (0 : ℝ) ≤ (n.choose (2 * m + 1) : ℝ) := Nat.cast_nonneg _
    linarith

/-- Number of elements in the fibre over `a` of `f` restricted to `s`. -/
def fibreCard {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (a : β) : ℕ :=
  (s.filter fun x => f x = a).card

/-- The sum of the `j`th binomial coefficients of the fibre sizes over the target `t`. -/
def binomialMoment {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (j : ℕ) : ℕ :=
  ∑ a ∈ t, (fibreCard s f a).choose j

/-- The finite inclusion-exclusion sum formed from the first `m` positive moments. -/
def alternatingMoment {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, (-1 : ℝ) ^ i * (binomialMoment s t f (i + 1) : ℝ)

/-- Interchanging the two finite sums expresses the truncation fibre by fibre. -/
theorem alternatingMoment_eq_sum_fibres {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (m : ℕ) :
    alternatingMoment s t f m = ∑ a ∈ t, partialBinomialSum (fibreCard s f a) m := by
  classical
  unfold alternatingMoment binomialMoment partialBinomialSum
  simp only [Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Summing the nonempty-fibre indicators counts the image, if `t` contains that image. -/
theorem sum_fibre_indicators {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (h : s.image f ⊆ t) :
    (∑ a ∈ t, if fibreCard s f a = 0 then (0 : ℝ) else 1) = (s.image f).card := by
  classical
  have hne (a : β) : fibreCard s f a ≠ 0 ↔ a ∈ s.image f := by
    simp [fibreCard, Finset.mem_image]
  have hfilter : t.filter (fun a => a ∈ s.image f) = s.image f := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr h]
  calc
    (∑ a ∈ t, if fibreCard s f a = 0 then (0 : ℝ) else 1) =
        ∑ a ∈ t, if a ∈ s.image f then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hz : fibreCard s f a = 0
      · have hn : a ∉ s.image f := fun hh => (hne a).2 hh hz
        simp [hz, hn]
      · have hn : a ∈ s.image f := (hne a).1 hz
        simp [hz, hn]
    _ = (s.image f).card := by rw [Finset.sum_boole, hfilter]

/-- Finite Bonferroni bounds for the image of an arbitrary finite map. -/
theorem bonferroni_image {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (h : s.image f ⊆ t) (m : ℕ) :
    alternatingMoment s t f (2 * m) ≤ (s.image f).card ∧
    ((s.image f).card : ℝ) ≤ alternatingMoment s t f (2 * m + 1) := by
  constructor
  · rw [alternatingMoment_eq_sum_fibres, ← sum_fibre_indicators s t f h]
    exact Finset.sum_le_sum fun a _ => partialBinomialSum_even_le _ _
  · rw [alternatingMoment_eq_sum_fibres, ← sum_fibre_indicators s t f h]
    exact Finset.sum_le_sum fun a _ => le_partialBinomialSum_odd _ _

/-- The set appearing in the Erdős 478 density. -/
def factorialResidues (p : ℕ) : Finset ℕ :=
  (Finset.Ico 1 p).image (fun k => Nat.factorial k % p)

/-- The exact binomial collision count `C_j(p)` from the problem statement. -/
def factorialMoment (p j : ℕ) : ℕ :=
  binomialMoment (Finset.Ico 1 p) (Finset.range p) (fun k => Nat.factorial k % p) j

/-- Expanding `factorialMoment` gives the specified sum over residues and fibres. -/
theorem factorialMoment_eq (p j : ℕ) :
    factorialMoment p j =
      ∑ a ∈ Finset.range p,
        (((Finset.Ico 1 p).filter (fun k => Nat.factorial k % p = a)).card).choose j := rfl

/-- Every factorial residue from the index interval lies in `range p`, including at `p = 0`. -/
theorem factorialResidues_subset_range (p : ℕ) : factorialResidues p ⊆ Finset.range p := by
  unfold factorialResidues
  apply Finset.image_subset_iff.mpr
  intro k hk
  apply Finset.mem_range.mpr
  have hp : 0 < p := by
    have hk' := Finset.mem_Ico.mp hk
    omega
  exact Nat.mod_lt _ hp

/-- The first collision moment simply counts the `p - 1` indices. -/
theorem factorialMoment_one (p : ℕ) : factorialMoment p 1 = p - 1 := by
  rw [factorialMoment_eq]
  have hmaps : Set.MapsTo (fun k : ℕ => k.factorial % p)
      (↑(Finset.Ico 1 p) : Set ℕ) (↑(Finset.range p) : Set ℕ) :=
    Finset.image_subset_iff.mp (factorialResidues_subset_range p)
  simpa only [Nat.choose_one_right, Nat.card_Ico] using
    (Finset.card_eq_sum_card_fiberwise hmaps).symm

/-- The required first-moment limit holds even along all natural moduli. -/
theorem factorialMoment_one_tendsto :
    Tendsto (fun p : ℕ => (factorialMoment p 1 : ℝ) / p) atTop (𝓝 1) := by
  have hcast : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun p : ℕ => 1 / (p : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hcast)
  have hlim : Tendsto (fun p : ℕ => 1 - 1 / (p : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using hinv.const_sub 1
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
  rw [factorialMoment_one, Nat.cast_sub hp, Nat.cast_one]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  field_simp

/-- Exact even/odd Bonferroni bounds for the factorial residue image, for every modulus. -/
theorem factorial_bonferroni (p m : ℕ) :
    (∑ i ∈ range (2 * m), (-1 : ℝ) ^ i * (factorialMoment p (i + 1) : ℝ)) ≤
        (factorialResidues p).card ∧
    ((factorialResidues p).card : ℝ) ≤
        ∑ i ∈ range (2 * m + 1), (-1 : ℝ) ^ i * (factorialMoment p (i + 1) : ℝ) := by
  simpa only [factorialResidues, factorialMoment, alternatingMoment] using
    bonferroni_image (Finset.Ico 1 p) (Finset.range p) (fun k => Nat.factorial k % p)
      (factorialResidues_subset_range p) m

/-- The same bounds after normalisation by `p`; they are valid even at `p = 0`. -/
theorem factorial_bonferroni_normalized (p m : ℕ) :
    (∑ i ∈ range (2 * m), (-1 : ℝ) ^ i * ((factorialMoment p (i + 1) : ℝ) / p)) ≤
        ((factorialResidues p).card : ℝ) / p ∧
    ((factorialResidues p).card : ℝ) / p ≤
        ∑ i ∈ range (2 * m + 1), (-1 : ℝ) ^ i * ((factorialMoment p (i + 1) : ℝ) / p) := by
  have hb := factorial_bonferroni p m
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  constructor
  · simpa only [Finset.sum_div, mul_div_assoc] using div_le_div_of_nonneg_right hb.1 hp
  · simpa only [Finset.sum_div, mul_div_assoc] using div_le_div_of_nonneg_right hb.2 hp

/-- The limiting `m`-term inclusion-exclusion polynomial for Poisson parameter `μ`. -/
noncomputable def partialPoisson (μ : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, (-1 : ℝ) ^ i * (μ ^ (i + 1) / ((i + 1).factorial : ℝ))

/-- The truncated Poisson expressions tend to `1 - exp (-μ)`. -/
theorem tendsto_partialPoisson (μ : ℝ) :
    Tendsto (partialPoisson μ) atTop (𝓝 (1 - Real.exp (-μ))) := by
  have hexp : Tendsto (fun m : ℕ => ∑ i ∈ range m, (-μ) ^ i / (i.factorial : ℝ))
      atTop (𝓝 (Real.exp (-μ))) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (-μ)).tendsto_sum_nat
  have hshift : Tendsto (fun m : ℕ => ∑ i ∈ range (m + 1), (-μ) ^ i / (i.factorial : ℝ))
      atTop (𝓝 (Real.exp (-μ))) :=
    hexp.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
  have hsum (m : ℕ) :
      (∑ i ∈ range m, (-μ) ^ (i + 1) / ((i + 1).factorial : ℝ)) =
      -partialPoisson μ m := by
    rw [partialPoisson, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [neg_pow, pow_succ]
    ring
  have heq (m : ℕ) : partialPoisson μ m =
      1 - ∑ i ∈ range (m + 1), (-μ) ^ i / (i.factorial : ℝ) := by
    rw [sum_range_succ', hsum]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  exact (tendsto_const_nhds.sub hshift).congr (fun m => (heq m).symm)

/--
A two-stage squeeze: fixed truncations converge along an arbitrary filter,
and their even and odd terms eventually bound the desired quantity.  If the
limiting truncations converge to `z`, then the desired quantity converges to `z`.
-/
theorem tendsto_of_bonferroni_sandwich {α : Type*} (l : Filter α) (x : α → ℝ)
    (B : ℕ → α → ℝ) (b : ℕ → ℝ) (z : ℝ)
    (hB : ∀ m, Tendsto (B m) l (𝓝 (b m)))
    (hb : Tendsto b atTop (𝓝 z))
    (hbound : ∀ m, ∀ᶠ a in l, B (2 * m) a ≤ x a ∧ x a ≤ B (2 * m + 1) a) :
    Tendsto x l (𝓝 z) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hb.eventually (eventually_gt_nhds hy))
    have hyM : y < b (2 * M) := hM (2 * M) (by omega)
    have hBgt := (hB (2 * M)).eventually (eventually_gt_nhds hyM)
    filter_upwards [hBgt, hbound M] with a ha hbnd
    exact lt_of_lt_of_le ha hbnd.1
  · intro y hy
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hb.eventually (eventually_lt_nhds hy))
    have hyM : b (2 * M + 1) < y := hM (2 * M + 1) (by omega)
    have hBlt := (hB (2 * M + 1)).eventually (eventually_lt_nhds hyM)
    filter_upwards [hBlt, hbound M] with a ha hbnd
    exact lt_of_le_of_lt hbnd.2 ha

/--
Poisson moment reduction for finite maps, along an arbitrary filter.  The
normalising factors need only be eventually nonnegative.  The positive
binomial moments, not ordinary powers of fibre sizes, are the hypotheses.
-/
theorem tendsto_image_of_binomial_moments {ι α β : Type*} [DecidableEq β]
    (l : Filter ι) (s : ι → Finset α) (t : ι → Finset β) (f : ι → α → β)
    (d : ι → ℝ) (μ : ℝ)
    (hsub : ∀ᶠ i in l, (s i).image (f i) ⊆ t i)
    (hd : ∀ᶠ i in l, 0 ≤ d i)
    (hmom : ∀ j : ℕ, 0 < j →
      Tendsto (fun i => (binomialMoment (s i) (t i) (f i) j : ℝ) / d i) l
        (𝓝 (μ ^ j / (j.factorial : ℝ)))) :
    Tendsto (fun i => (((s i).image (f i)).card : ℝ) / d i) l
      (𝓝 (1 - Real.exp (-μ))) := by
  classical
  let B : ℕ → ι → ℝ := fun m i =>
    ∑ j ∈ range m, (-1 : ℝ) ^ j * ((binomialMoment (s i) (t i) (f i) (j + 1) : ℝ) / d i)
  have hB (m : ℕ) : Tendsto (B m) l (𝓝 (partialPoisson μ m)) := by
    dsimp only [B, partialPoisson]
    apply tendsto_finsetSum
    intro j hj
    exact (hmom (j + 1) (by omega)).const_mul ((-1 : ℝ) ^ j)
  have hbound (m : ℕ) : ∀ᶠ i in l,
      B (2 * m) i ≤ (((s i).image (f i)).card : ℝ) / d i ∧
      (((s i).image (f i)).card : ℝ) / d i ≤ B (2 * m + 1) i := by
    filter_upwards [hsub, hd] with i hsub_i hd_i
    have h := bonferroni_image (s i) (t i) (f i) hsub_i m
    constructor
    · simpa only [B, alternatingMoment, Finset.sum_div, mul_div_assoc] using
        div_le_div_of_nonneg_right h.1 hd_i
    · simpa only [B, alternatingMoment, Finset.sum_div, mul_div_assoc] using
        div_le_div_of_nonneg_right h.2 hd_i
  exact tendsto_of_bonferroni_sandwich l _ B (partialPoisson μ) _ hB
    (tendsto_partialPoisson μ) hbound

/-- The prime filter in the conditional statements is nontrivial, by infinitude of primes. -/
theorem prime_filter_neBot : (atTop ⊓ principal {p : ℕ | p.Prime}).NeBot :=
  frequently_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr Nat.infinite_setOfPred_prime)

/--
Conditional reduction for Erdős 478: if for every fixed `j ≥ 1` the normalised
binomial collision count tends to `1 / j!` along the prime filter, then the
factorial-residue image density tends to `1 - 1 / exp 1` along that filter.

This does not assert the moment hypothesis; it isolates the remaining
number-theoretic task.
-/
theorem erdos_478_of_binomial_moments
    (hmom : ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun p : ℕ => (factorialMoment p j : ℝ) / p)
        (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 (1 / (j.factorial : ℝ)))) :
    Tendsto
      (fun p : ℕ => (((Finset.Ico 1 p).image (fun k => Nat.factorial k % p)).card : ℝ) / p)
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 (1 - 1 / Real.exp 1)) := by
  have h := tendsto_image_of_binomial_moments
    (atTop ⊓ principal {p : ℕ | p.Prime})
    (fun p => Finset.Ico 1 p) (fun p => Finset.range p)
    (fun p k => Nat.factorial k % p) (fun p => (p : ℝ)) (1 : ℝ)
    (Filter.Eventually.of_forall fun p => factorialResidues_subset_range p)
    (Filter.Eventually.of_forall fun p => Nat.cast_nonneg p)
    (by
      intro j hj
      simpa only [factorialMoment, one_pow] using hmom j hj)
  simpa only [Real.exp_neg, one_div] using h

/-- The same reduction with the collision-count formula fully expanded in the hypothesis. -/
theorem erdos_478_of_explicit_binomial_moments
    (hmom : ∀ j : ℕ, 1 ≤ j →
      Tendsto (fun p : ℕ =>
        (((∑ a ∈ Finset.range p,
            (((Finset.Ico 1 p).filter (fun k => Nat.factorial k % p = a)).card).choose j) : ℕ) : ℝ) / p)
        (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 (1 / (j.factorial : ℝ)))) :
    Tendsto
      (fun p : ℕ => (((Finset.Ico 1 p).image (fun k => Nat.factorial k % p)).card : ℝ) / p)
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 (1 - 1 / Real.exp 1)) := by
  apply erdos_478_of_binomial_moments
  intro j hj
  simpa only [factorialMoment_eq] using hmom j hj

/--
A slightly stronger reduction: the `j = 1` case is automatic, so it suffices
to establish the binomial moment limits for each fixed `j ≥ 2`.
-/
theorem erdos_478_of_higher_binomial_moments
    (hmom : ∀ j : ℕ, 2 ≤ j →
      Tendsto (fun p : ℕ => (factorialMoment p j : ℝ) / p)
        (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 (1 / (j.factorial : ℝ)))) :
    Tendsto
      (fun p : ℕ => (((Finset.Ico 1 p).image (fun k => Nat.factorial k % p)).card : ℝ) / p)
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 (1 - 1 / Real.exp 1)) := by
  apply erdos_478_of_binomial_moments
  intro j hj
  by_cases hj1 : j = 1
  · subst j
    simpa using factorialMoment_one_tendsto.mono_left
      (show (atTop ⊓ principal {p : ℕ | p.Prime}) ≤ atTop from inf_le_left)
  · exact hmom j (by omega)

end Erdos478
