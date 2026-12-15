import FormalConjecturesUtil

/-!
# Elementary reductions for Erdős problem 371

These lemmas prove that adjacent largest prime factors never tie, establish a
finite threshold-crossing identity, and reduce the asserted density to the
vanishing of the ordinary (not logarithmically averaged) signed bias. The
vanishing of that bias is not proved in this file.
-/

namespace Erdos371Aux

/-- Consecutive natural numbers have different largest prime factors. -/
lemma maxPrimeFac_succ_ne (n : ℕ) :
    Nat.maxPrimeFac (n + 1) ≠ Nat.maxPrimeFac n := by
  intro h
  cases n with
  | zero => simp [Nat.maxPrimeFac_zero, Nat.maxPrimeFac_one] at h
  | succ n =>
    have hp : Nat.Prime (Nat.maxPrimeFac (Nat.succ n + 1)) :=
      Nat.prime_maxPrimeFac_of_one_lt _ (by omega)
    have h1 : Nat.maxPrimeFac (Nat.succ n + 1) ∣ Nat.succ n + 1 :=
      Nat.maxPrimeFac_dvd
    have h0 : Nat.maxPrimeFac (Nat.succ n + 1) ∣ Nat.succ n := by
      rw [h]
      exact Nat.maxPrimeFac_dvd
    have hdiv : Nat.maxPrimeFac (Nat.succ n + 1) ∣ 1 := by
      have hh := Nat.dvd_sub h1 h0
      simpa using hh
    exact hp.not_dvd_one hdiv

/-- For any binary state, up-crossings and down-crossings differ only at the endpoints. -/
lemma crossing_balance (b : ℕ → Prop) [DecidablePred b] (N : ℕ) :
    (∑ n ∈ Finset.range N, (if b n ∧ ¬ b (n + 1) then (1 : ℤ) else 0)) -
      (∑ n ∈ Finset.range N, (if ¬ b n ∧ b (n + 1) then (1 : ℤ) else 0)) =
      (if b 0 then (1 : ℤ) else 0) - (if b N then (1 : ℤ) else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    by_cases hN : b N <;> by_cases hS : b (N + 1) <;> simp [hN, hS] at * <;> omega

/-- A comparison of two finite ranks is the sum of their adjacent-cut fluxes. -/
lemma grid_exact (K a b : ℕ) (ha : a < K) (hb : b < K) :
    ((if a < b then 1 else 0) : ℤ) - (if b < a then 1 else 0) =
      (∑ j ∈ Finset.range K, if a < j ∧ j = b then (1 : ℤ) else 0) -
      (∑ j ∈ Finset.range K, if b < j ∧ j = a then (1 : ℤ) else 0) := by
  have key (x y : ℕ) (hy : y < K) :
      (∑ j ∈ Finset.range K, if x < j ∧ j = y then (1 : ℤ) else 0) =
        (if x < y then 1 else 0) := by
    have form (j : ℕ) :
        (if x < j ∧ j = y then (1 : ℤ) else 0) =
          if j = y then (if x < j then (1 : ℤ) else 0) else 0 := by
      by_cases h : j = y <;> simp [h]
    simp_rw [form]
    rw [Finset.sum_ite_eq']
    simp [hy]
  rw [key a b hb, key b a ha]

/-- Replacing values by ordered ranks changes their comparison only on a rank tie. -/
lemma rank_compare_error {α : Type*} [LinearOrder α] (a b : α) (i j : ℕ)
    (hab : i < j → a < b) (hba : j < i → b < a) :
    |((if a < b then 1 else 0) : ℤ) - (if b < a then 1 else 0) -
      ((if i < j then 1 else 0) - (if j < i then 1 else 0))| ≤
        if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    rcases lt_trichotomy a b with hab' | heq | hba'
    · simp [hab', not_lt_of_gt hab']
    · subst b; simp
    · simp [hba', not_lt_of_gt hba']
  · rcases lt_or_gt_of_ne hij with hi | hj
    · have hab' := hab hi
      simp [hi, not_lt_of_gt hi, hab', not_lt_of_gt hab', hij]
    · have hba' := hba hj
      simp [hj, not_lt_of_gt hj, hba', not_lt_of_gt hba', hij]

/-- The signed comparison bias is bounded by the adjacent-cut fluxes and rank ties. -/
lemma ranked_bias_bound {α : Type*} [LinearOrder α] (f : ℕ → α) (r : ℕ → ℕ)
    (N K : ℕ) (hr : ∀ n ≤ N, r n < K)
    (hmono : ∀ n < N, r n < r (n + 1) → f n < f (n + 1))
    (hrev : ∀ n < N, r (n + 1) < r n → f (n + 1) < f n) :
    |(∑ n ∈ Finset.range N,
          (((if f n < f (n + 1) then 1 else 0) : ℤ) -
            (if f (n + 1) < f n then 1 else 0))) -
      (∑ j ∈ Finset.range K, ∑ n ∈ Finset.range N,
          (((if r n < j ∧ j = r (n + 1) then 1 else 0) : ℤ) -
            (if r (n + 1) < j ∧ j = r n then 1 else 0)))| ≤
      ∑ n ∈ Finset.range N, if r n = r (n + 1) then (1 : ℤ) else 0 := by
  let cs (n : ℕ) : ℤ := (if f n < f (n + 1) then 1 else 0) -
    (if f (n + 1) < f n then 1 else 0)
  let rs (n : ℕ) : ℤ := (if r n < r (n + 1) then 1 else 0) -
    (if r (n + 1) < r n then 1 else 0)
  let fl (n j : ℕ) : ℤ := (if r n < j ∧ j = r (n + 1) then 1 else 0) -
    (if r (n + 1) < j ∧ j = r n then 1 else 0)
  have hgrid : ∀ n ∈ Finset.range N, rs n = ∑ j ∈ Finset.range K, fl n j := by
    intro n hn
    have hn' : n < N := Finset.mem_range.mp hn
    dsimp [rs, fl]
    rw [Finset.sum_sub_distrib]
    exact grid_exact K (r n) (r (n + 1)) (hr n (by omega)) (hr (n + 1) (by omega))
  have hflux : (∑ j ∈ Finset.range K, ∑ n ∈ Finset.range N, fl n j) =
      ∑ n ∈ Finset.range N, rs n := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    exact (hgrid n hn).symm
  change |(∑ n ∈ Finset.range N, cs n) -
      (∑ j ∈ Finset.range K, ∑ n ∈ Finset.range N, fl n j)| ≤ _
  rw [hflux, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Finset.range N, |cs n - rs n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' : n < N := Finset.mem_range.mp hn
      exact rank_compare_error (f n) (f (n + 1)) (r n) (r (n + 1))
        (hmono n hn') (hrev n hn')

/-- Every adjacent pair is either an increase or a decrease. -/
lemma maxPrimeFac_comparison_partition (N : ℕ) :
    ((Finset.range N).filter fun n => Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)).card +
    ((Finset.range N).filter fun n => Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n).card = N := by
  have hfilter :
      (Finset.range N).filter (fun n => Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n) =
      (Finset.range N).filter (fun n => ¬ (Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1))) := by
    apply Finset.filter_congr
    intro n _
    have hn := maxPrimeFac_succ_ne n
    omega
  rw [hfilter, Finset.card_filter_add_card_filter_not]
  simp

/-- The number of increases among pairs starting in `Finset.range N`. -/
noncomputable def rise (N : ℕ) : ℝ :=
  ((Finset.range N).filter fun n => Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)).card

/-- The number of decreases among pairs starting in `Finset.range N`. -/
noncomputable def fall (N : ℕ) : ℝ :=
  ((Finset.range N).filter fun n => Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n).card

lemma rises_add_falls (N : ℕ) : rise N + fall N = (N : ℝ) := by
  unfold rise fall
  exact_mod_cast maxPrimeFac_comparison_partition N

/-- The unproved analytic input is that the ordinary signed bias tends to zero. -/
lemma hasDensity_of_zero_bias
    (h : Filter.Tendsto (fun N : ℕ => (rise N - fall N) / (N : ℝ))
      Filter.atTop (nhds 0)) :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) := by
  have hh : Filter.Tendsto (fun N : ℕ => (1 + (rise N - fall N) / N) / 2)
      Filter.atTop (nhds ((1 : ℝ) / 2)) := by
    have ht := (h.const_add 1).div_const 2
    simpa using ht
  have hheq : (fun N : ℕ => (1 + (rise N - fall N) / N) / 2) =ᶠ[Filter.atTop]
      (fun N : ℕ => rise N / N) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hc := rises_add_falls N
    field_simp
    linarith
  have hh' : Filter.Tendsto (fun N : ℕ => rise N / N) Filter.atTop (nhds ((1 : ℝ) / 2)) :=
    hh.congr' hheq
  have hcard (N : ℕ) :
      (({n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)} ∩ Set.Iio N).ncard : ℝ) = rise N := by
    unfold rise
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [and_comm]
  unfold Set.HasDensity Set.partialDensity
  simpa only [Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, hcard] using hh'

/-- Sum of the signed adjacent-cut fluxes for a finite rank function. -/
noncomputable def rankFlux (r : ℕ → ℕ) (N K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, ∑ n ∈ Finset.range N,
    (((if r n < j ∧ j = r (n + 1) then 1 else 0) : ℝ) -
      (if r (n + 1) < j ∧ j = r n then 1 else 0))

/-- Number of adjacent pairs in the same rank bin. -/
noncomputable def rankTies (r : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, if r n = r (n + 1) then 1 else 0

/-- The real-valued version of the finite rank bound. -/
lemma ranked_bias_bound_real (r : ℕ → ℕ) (N K : ℕ) (hr : ∀ n ≤ N, r n < K)
    (hmono : ∀ n < N, r n < r (n + 1) → Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1))
    (hrev : ∀ n < N, r (n + 1) < r n → Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n) :
    |rise N - fall N - rankFlux r N K| ≤ rankTies r N := by
  have hh := ranked_bias_bound Nat.maxPrimeFac r N K hr hmono hrev
  have hhreal :
      ((|(∑ n ∈ Finset.range N,
          (((if Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) then 1 else 0) : ℤ) -
            (if Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n then 1 else 0))) -
      (∑ j ∈ Finset.range K, ∑ n ∈ Finset.range N,
          (((if r n < j ∧ j = r (n + 1) then 1 else 0) : ℤ) -
            (if r (n + 1) < j ∧ j = r n then 1 else 0)))| : ℤ) : ℝ) ≤
      ((∑ n ∈ Finset.range N, if r n = r (n + 1) then (1 : ℤ) else 0) : ℝ) := by
    exact_mod_cast hh
  have hrise : (∑ n ∈ Finset.range N,
        if Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) then (1 : ℝ) else 0) = rise N := by
    simp only [rise, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hfall : (∑ n ∈ Finset.range N,
        if Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n then (1 : ℝ) else 0) = fall N := by
    simp only [fall, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [Int.cast_abs, Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero,
    Finset.sum_sub_distrib, hrise, hfall] at hhreal
  simpa only [rankFlux, rankTies, Finset.sum_sub_distrib] using hhreal

/--
It suffices to find ordered finite ranks whose normalized signed cut flux tends
to zero for each fixed number of bins, and whose same-bin proportion can
be made arbitrarily small. Both limiting hypotheses remain to be proved
for the ranks associated with largest prime factors.
-/
lemma hasDensity_of_rank_limits (r : ℕ → ℕ → ℕ → ℕ)
    (hvalid : ∀ K > 0, ∀ N n, n ≤ N → r K N n < K)
    (hmono : ∀ K > 0, ∀ N n, n < N → r K N n < r K N (n + 1) →
      Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1))
    (hrev : ∀ K > 0, ∀ N n, n < N → r K N (n + 1) < r K N n →
      Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n)
    (hflux : ∀ K > 0, Filter.Tendsto (fun N : ℕ => rankFlux (r K N) N K / N)
      Filter.atTop (nhds 0))
    (hties : ∀ ε > 0, ∃ K > 0, ∀ᶠ N : ℕ in Filter.atTop, rankTies (r K N) N / N < ε) :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) := by
  apply hasDensity_of_zero_bias
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, hKties⟩ := hties (ε / 2) (by positivity)
  have hKflux := (Metric.tendsto_nhds.mp (hflux K hK)) (ε / 2) (by positivity)
  filter_upwards [hKties, hKflux, Filter.eventually_ge_atTop (1 : ℕ)] with N hnT hnF hnN
  have hnNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb := ranked_bias_bound_real (r K N) N K
    (hvalid K hK N) (hmono K hK N) (hrev K hK N)
  have hquot : |(rise N - fall N - rankFlux (r K N) N K) / N| ≤
      rankTies (r K N) N / N := by
    rw [abs_div, abs_of_pos hnNpos]
    exact div_le_div_of_nonneg_right hb (le_of_lt hnNpos)
  have hquotF : |rankFlux (r K N) N K / N| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hnF
  have hdecomp : (rise N - fall N) / N =
      (rise N - fall N - rankFlux (r K N) N K) / N + rankFlux (r K N) N K / N := by
    ring
  rw [Real.dist_eq, sub_zero, hdecomp]
  calc
    _ ≤ |(rise N - fall N - rankFlux (r K N) N K) / N| +
        |rankFlux (r K N) N K / N| := abs_add_le _ _
    _ < ε := by linarith

/-- Bin index obtained by counting the power thresholds below `P(n)`. -/
noncomputable def smoothRank (K N n : ℕ) : ℕ :=
  ((Finset.range (K - 1)).filter fun i =>
    Real.rpow (N : ℝ) (((i + 1 : ℕ) : ℝ) / (K : ℝ)) < (Nat.maxPrimeFac n : ℝ)).card

/-- The bin index always fits in `K` bins when `K` is positive. -/
lemma smoothRank_lt (K N n : ℕ) (hK : 0 < K) : smoothRank K N n < K := by
  unfold smoothRank
  have hh := Finset.card_filter_le (Finset.range (K - 1))
    (fun i => Real.rpow (N : ℝ) (((i + 1 : ℕ) : ℝ) / (K : ℝ)) < (Nat.maxPrimeFac n : ℝ))
  simp only [Finset.card_range] at hh
  omega

/-- Threshold ranks are monotone in the largest prime factor. -/
lemma smoothRank_mono (K N n m : ℕ) (h : Nat.maxPrimeFac n ≤ Nat.maxPrimeFac m) :
    smoothRank K N n ≤ smoothRank K N m := by
  unfold smoothRank
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2 (by exact_mod_cast h)⟩

lemma smoothRank_lt_imp_maxPrimeFac_lt (K N n m : ℕ)
    (h : smoothRank K N n < smoothRank K N m) :
    Nat.maxPrimeFac n < Nat.maxPrimeFac m := by
  apply Nat.lt_of_not_ge
  intro hh
  have hs := smoothRank_mono K N m n hh
  omega

/--
For the explicit power-smooth bins, the only remaining inputs are the two
stated limiting estimates: signed cut-flux cancellation and small bin ties.
This lemma does not prove either analytic estimate.
-/
lemma hasDensity_of_smoothRank_limits
    (hflux : ∀ K > 0, Filter.Tendsto (fun N : ℕ => rankFlux (smoothRank K N) N K / N)
      Filter.atTop (nhds 0))
    (hties : ∀ ε > 0, ∃ K > 0, ∀ᶠ N : ℕ in Filter.atTop,
      rankTies (smoothRank K N) N / N < ε) :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) := by
  apply hasDensity_of_rank_limits smoothRank
  · intro K hK N n hn
    exact smoothRank_lt K N n hK
  · intro K hK N n hn h
    exact smoothRank_lt_imp_maxPrimeFac_lt K N n (n + 1) h
  · intro K hK N n hn h
    exact smoothRank_lt_imp_maxPrimeFac_lt K N (n + 1) n h
  · exact hflux
  · exact hties

end Erdos371Aux

