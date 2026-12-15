import Mathlib

/-!
# Periodic counting and harmonic weights

Elementary estimates for a periodic predicate on the positive integers.
These give both uniform residue-class counting errors and the logarithmic
mean of coprimality, without assuming a divisor-sum asymptotic.
-/

open Filter Real Finset Function Asymptotics
open scoped Topology

namespace Erdos975Periodic

variable (p : ℕ → Prop) [DecidablePred p]

/-- The number of positive integers at most `N` satisfying `p`. -/
def count (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, if p n then 1 else 0

/-- Their reciprocal sum. -/
noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, if p n then (n : ℝ)⁻¹ else 0

/-- Every interval of one period contains the same number of selected terms. -/
theorem card_period_block (a t : ℕ) (hp : Function.Periodic p a) :
    ((Ioc t (t + a)).filter p).card = ((Ioc 0 a).filter p).card := by
  have heq (t : ℕ) : Ioc t (t + a) = Ico (t + 1) (t + 1 + a) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  have heq0 : Ioc 0 a = Ico 1 (1 + a) := by simpa using heq 0
  rw [heq t, heq0, Nat.filter_Ico_card_eq_of_periodic _ _ _ hp,
    Nat.filter_Ico_card_eq_of_periodic _ _ _ hp]

/-- A block sum of indicator functions is its filtered cardinality. -/
theorem sum_indicator (s : Finset ℕ) :
    (∑ n ∈ s, if p n then (1 : ℝ) else 0) = ((s.filter p).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

/-- Counts and reciprocal sums are monotone in the endpoint. -/
theorem count_mono {M N : ℕ} (hMN : M ≤ N) : count p M ≤ count p N := by
  unfold count
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hMN)
  intro i hi his
  split_ifs <;> positivity

theorem reciprocalSum_mono {M N : ℕ} (hMN : M ≤ N) :
    reciprocalSum p M ≤ reciprocalSum p N := by
  unfold reciprocalSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hMN)
  intro i hi his
  split_ifs <;> positivity

/-- Exact count on any integral number of full periods. -/
theorem count_full_periods (a M : ℕ) (hp : Function.Periodic p a) :
    count p (a * M) = (M : ℝ) * (((Ioc 0 a).filter p).card : ℝ) := by
  induction M with
  | zero => simp [count]
  | succ M ih =>
      have hsplit := Finset.sum_Ioc_consecutive
        (fun n : ℕ ↦ if p n then (1 : ℝ) else 0)
        (show 0 ≤ a * M by omega) (show a * M ≤ a * (M + 1) by nlinarith)
      have hblock : (∑ n ∈ Ioc (a * M) (a * (M + 1)),
          if p n then (1 : ℝ) else 0) = (((Ioc 0 a).filter p).card : ℝ) := by
        rw [sum_indicator]
        congr 1
        simpa [Nat.mul_add] using card_period_block p a (a * M) hp
      change count p (a * M) +
        (∑ n ∈ Ioc (a * M) (a * (M + 1)), if p n then (1 : ℝ) else 0) =
        count p (a * (M + 1)) at hsplit
      rw [hblock, ih] at hsplit
      rw [← hsplit]
      push_cast
      ring

/-- Periodic counts differ from their density prediction by at most one
period's worth of selected residues. -/
theorem count_error_bounds (a N : ℕ) (ha : 0 < a)
    (hp : Function.Periodic p a) :
    (((Ioc 0 a).filter p).card : ℝ) * ((N : ℝ) / a - 1) ≤ count p N ∧
    count p N ≤ (((Ioc 0 a).filter p).card : ℝ) * ((N : ℝ) / a + 1) := by
  let M := N / a
  let C : ℝ := ((Ioc 0 a).filter p).card
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hlo : a * M ≤ N := Nat.mul_div_le N a
  have hhi : N ≤ a * (M + 1) := by
    have h := (Nat.div_lt_iff_lt_mul ha).mp (show N / a < N / a + 1 by omega)
    dsimp [M]
    nlinarith
  have hleft := count_mono p hlo
  have hright := count_mono p hhi
  rw [count_full_periods p a M hp] at hleft
  rw [count_full_periods p a (M + 1) hp] at hright
  change (M : ℝ) * C ≤ count p N at hleft
  change count p N ≤ ((M + 1 : ℕ) : ℝ) * C at hright
  have hMlo : (M : ℝ) ≤ (N : ℝ) / a := by
    apply (le_div_iff₀ haR).2
    exact_mod_cast (by simpa [Nat.mul_comm] using hlo)
  have hMhi : (N : ℝ) / a ≤ (M : ℝ) + 1 := by
    apply (div_le_iff₀ haR).2
    exact_mod_cast (by simpa [Nat.mul_comm, Nat.mul_add] using hhi)
  constructor
  · calc
      C * ((N : ℝ) / a - 1) ≤ C * M := by gcongr; linarith
      _ = M * C := by ring
      _ ≤ count p N := hleft
  · calc
      count p N ≤ ((M + 1 : ℕ) : ℝ) * C := hright
      _ = C * ((M : ℝ) + 1) := by push_cast; ring
      _ ≤ C * ((N : ℝ) / a + 1) := by gcongr

/-- In a period block of positive indices, the reciprocal sum lies between
its cardinality divided by the block's two endpoints. -/
theorem reciprocal_block_bounds (a M : ℕ) (ha : 0 < a)
    (hp : Function.Periodic p a) (hM : 0 < M) :
    (((Ioc 0 a).filter p).card : ℝ) * ((a * (M + 1) : ℕ) : ℝ)⁻¹ ≤
      (∑ n ∈ Ioc (a * M) (a * (M + 1)), if p n then (n : ℝ)⁻¹ else 0) ∧
    (∑ n ∈ Ioc (a * M) (a * (M + 1)), if p n then (n : ℝ)⁻¹ else 0) ≤
      (((Ioc 0 a).filter p).card : ℝ) * ((a * M : ℕ) : ℝ)⁻¹ := by
  let s := (Ioc (a * M) (a * (M + 1))).filter p
  have hs : s.card = ((Ioc 0 a).filter p).card := by
    dsimp [s]
    simpa [Nat.mul_add] using card_period_block p a (a * M) hp
  have hs' : (∑ n ∈ Ioc (a * M) (a * (M + 1)),
      if p n then (n : ℝ)⁻¹ else 0) = ∑ n ∈ s, (n : ℝ)⁻¹ := by
    dsimp [s]
    rw [Finset.sum_filter]
  rw [hs']
  have hA : (0 : ℝ) < (a * M : ℕ) := by exact_mod_cast Nat.mul_pos ha hM
  have hB : (0 : ℝ) < (a * (M + 1) : ℕ) := by positivity
  constructor
  · calc
      _ = ∑ _n ∈ s, ((a * (M + 1) : ℕ) : ℝ)⁻¹ := by simp [hs]
      _ ≤ ∑ n ∈ s, (n : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1)
        have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        exact (inv_le_inv₀ hB hnR).mpr (by exact_mod_cast hn'.2)
  · calc
      _ ≤ ∑ _n ∈ s, ((a * M : ℕ) : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1)
        have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        exact (inv_le_inv₀ hnR hA).mpr (by exact_mod_cast hn'.1.le)
      _ = (((Ioc 0 a).filter p).card : ℝ) * ((a * M : ℕ) : ℝ)⁻¹ := by simp [hs]

/-- The lower block bound also applies to the first block. -/
theorem reciprocal_block_lower (a M : ℕ) (ha : 0 < a)
    (hp : Function.Periodic p a) :
    (((Ioc 0 a).filter p).card : ℝ) * ((a * (M + 1) : ℕ) : ℝ)⁻¹ ≤
      (∑ n ∈ Ioc (a * M) (a * (M + 1)), if p n then (n : ℝ)⁻¹ else 0) := by
  let s := (Ioc (a * M) (a * (M + 1))).filter p
  have hs : s.card = ((Ioc 0 a).filter p).card := by
    dsimp [s]
    simpa [Nat.mul_add] using card_period_block p a (a * M) hp
  have hs' : (∑ n ∈ Ioc (a * M) (a * (M + 1)),
      if p n then (n : ℝ)⁻¹ else 0) = ∑ n ∈ s, (n : ℝ)⁻¹ := by
    dsimp [s]
    rw [Finset.sum_filter]
  rw [hs']
  have hB : (0 : ℝ) < (a * (M + 1) : ℕ) := by positivity
  calc
    _ = ∑ _n ∈ s, ((a * (M + 1) : ℕ) : ℝ)⁻¹ := by simp [hs]
    _ ≤ ∑ n ∈ s, (n : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1)
      have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      exact (inv_le_inv₀ hB hnR).mpr (by exact_mod_cast hn'.2)

/-- The first period contributes at most one for each selected residue. -/
theorem reciprocal_first_period_le (a : ℕ) :
    reciprocalSum p a ≤ (((Ioc 0 a).filter p).card : ℝ) := by
  unfold reciprocalSum
  rw [← Finset.sum_filter]
  calc
    (∑ n ∈ (Ioc 0 a).filter p, (n : ℝ)⁻¹) ≤
        ∑ _n ∈ (Ioc 0 a).filter p, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : (0 : ℝ) < n := by
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
      apply (inv_le_one₀ hn0).2
      exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    _ = (((Ioc 0 a).filter p).card : ℝ) := by simp

theorem reciprocalSum_split (a M : ℕ) :
    reciprocalSum p (a * (M + 1)) = reciprocalSum p (a * M) +
      ∑ n ∈ Ioc (a * M) (a * (M + 1)), if p n then (n : ℝ)⁻¹ else 0 := by
  exact (Finset.sum_Ioc_consecutive
    (fun n : ℕ ↦ if p n then (n : ℝ)⁻¹ else 0)
    (show 0 ≤ a * M by omega) (show a * M ≤ a * (M + 1) by nlinarith)).symm

theorem harmonic_succ_real (M : ℕ) :
    ((harmonic (M + 1) : ℚ) : ℝ) = ((harmonic M : ℚ) : ℝ) + ((M + 1 : ℕ) : ℝ)⁻¹ := by
  rw [harmonic_succ]
  simp

/-- Every complete collection of periods contributes at least its density
multiple of an ordinary harmonic number. -/
theorem reciprocal_full_periods_lower (a M : ℕ) (ha : 0 < a)
    (hp : Function.Periodic p a) :
    ((((Ioc 0 a).filter p).card : ℝ) / a) * ((harmonic M : ℚ) : ℝ) ≤
      reciprocalSum p (a * M) := by
  let C : ℝ := ((Ioc 0 a).filter p).card
  induction M with
  | zero => simp [reciprocalSum]
  | succ M ih =>
      rw [reciprocalSum_split, harmonic_succ_real]
      have hb := reciprocal_block_lower p a M ha hp
      change C * ((a * (M + 1) : ℕ) : ℝ)⁻¹ ≤ _ at hb
      have heq : C * ((a * (M + 1) : ℕ) : ℝ)⁻¹ =
          (C / (a : ℝ)) * ((M + 1 : ℕ) : ℝ)⁻¹ := by
        simp only [Nat.cast_mul, mul_inv_rev, div_eq_mul_inv]
        ring
      rw [heq] at hb
      change (C / (a : ℝ)) * _ ≤ _
      change (C / (a : ℝ)) * _ ≤ _ at ih
      nlinarith

/-- The matching upper bound, with an absolute first-period error. -/
theorem reciprocal_full_periods_upper (a M : ℕ) (ha : 0 < a)
    (hp : Function.Periodic p a) :
    reciprocalSum p (a * (M + 1)) ≤
      (((Ioc 0 a).filter p).card : ℝ) +
        ((((Ioc 0 a).filter p).card : ℝ) / a) * ((harmonic M : ℚ) : ℝ) := by
  let C : ℝ := ((Ioc 0 a).filter p).card
  induction M with
  | zero =>
      simpa using reciprocal_first_period_le p a
  | succ M ih =>
      rw [reciprocalSum_split, harmonic_succ_real]
      have hb := (reciprocal_block_bounds p a (M + 1) ha hp (by omega)).2
      change _ ≤ C * ((a * (M + 1) : ℕ) : ℝ)⁻¹ at hb
      have heq : C * ((a * (M + 1) : ℕ) : ℝ)⁻¹ =
          (C / (a : ℝ)) * ((M + 1 : ℕ) : ℝ)⁻¹ := by
        simp only [Nat.cast_mul, mul_inv_rev, div_eq_mul_inv]
        ring
      rw [heq] at hb
      change _ ≤ C + (C / (a : ℝ)) * _
      change _ ≤ C + (C / (a : ℝ)) * _ at ih
      nlinarith

/-- The logarithmically weighted mean of any periodic predicate is controlled
by the ordinary harmonic number at `N / a`, with a fixed additive error. -/
theorem reciprocal_bounds (a N : ℕ) (ha : 0 < a)
    (hp : Function.Periodic p a) :
    ((((Ioc 0 a).filter p).card : ℝ) / a) * ((harmonic (N / a) : ℚ) : ℝ) ≤
      reciprocalSum p N ∧
    reciprocalSum p N ≤ (((Ioc 0 a).filter p).card : ℝ) +
      ((((Ioc 0 a).filter p).card : ℝ) / a) * ((harmonic (N / a) : ℚ) : ℝ) := by
  have hlo : a * (N / a) ≤ N := Nat.mul_div_le N a
  have hhi : N ≤ a * (N / a + 1) := by
    have h := (Nat.div_lt_iff_lt_mul ha).mp (show N / a < N / a + 1 by omega)
    nlinarith
  exact ⟨(reciprocal_full_periods_lower p a (N / a) ha hp).trans (reciprocalSum_mono p hlo),
    (reciprocalSum_mono p hhi).trans (reciprocal_full_periods_upper p a (N / a) ha hp)⟩

/-- A fixed rescaling of the cutoff does not change the leading harmonic
logarithm. -/
theorem harmonic_rescaled_tendsto (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ ((harmonic ⌊x / a⌋₊ : ℚ) : ℝ) / log x)
      atTop (𝓝 1) := by
  have he₁ : Tendsto (fun x : ℝ ↦ log a / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have he₂ : Tendsto (fun x : ℝ ↦ (1 - log a) / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hl : Tendsto (fun x : ℝ ↦ 1 - log a / log x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub he₁
  have hu : Tendsto (fun x : ℝ ↦ 1 + (1 - log a) / log x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add he₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop (max a 2)] with x hx
    have hxa : a ≤ x := (le_max_left _ _).trans hx
    have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
    have hx0 : 0 < x := by linarith
    have hlog : 0 < log x := Real.log_pos (by linarith)
    have hdiv : 1 ≤ x / a := (le_div_iff₀ ha).2 (by linarith)
    have hlower := log_le_harmonic_floor (x / a) (by positivity)
    have hupper := harmonic_floor_le_one_add_log (x / a) hdiv
    rw [Real.log_div hx0.ne' ha.ne'] at hlower hupper
    have hleft : 1 - log a / log x = (log x - log a) / log x := by
      field_simp
    have hright : 1 + (1 - log a) / log x = (1 + log x - log a) / log x := by
      field_simp
      ring
    have hupper' : ((harmonic ⌊x / a⌋₊ : ℚ) : ℝ) ≤ 1 + log x - log a := by linarith
    first
    | rw [hleft]; exact div_le_div_of_nonneg_right hlower hlog.le
    | rw [hright]; exact div_le_div_of_nonneg_right hupper' hlog.le

/-- Logarithmic density of any fixed periodic predicate. -/
theorem reciprocalSum_tendsto (a : ℕ) (ha : 0 < a)
    (hp : Function.Periodic p a) :
    Tendsto (fun x : ℝ ↦ reciprocalSum p ⌊x⌋₊ / log x) atTop
      (𝓝 ((((Ioc 0 a).filter p).card : ℝ) / a)) := by
  let C : ℝ := ((Ioc 0 a).filter p).card
  let ρ : ℝ := C / a
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hh := harmonic_rescaled_tendsto (a : ℝ) (by exact_mod_cast ha)
  have hmain : Tendsto (fun x : ℝ ↦
      ρ * (((harmonic ⌊x / (a : ℝ)⌋₊ : ℚ) : ℝ) / log x)) atTop (𝓝 ρ) := by
    simpa using tendsto_const_nhds.mul hh
  have herr : Tendsto (fun x : ℝ ↦ C / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hupper : Tendsto (fun x : ℝ ↦ C / log x +
      ρ * (((harmonic ⌊x / (a : ℝ)⌋₊ : ℚ) : ℝ) / log x)) atTop (𝓝 ρ) := by
    simpa using herr.add hmain
  change Tendsto _ _ (𝓝 ρ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hupper ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlog : 0 < log x := Real.log_pos (by linarith)
    have hb := reciprocal_bounds p a ⌊x⌋₊ ha hp
    rw [← Nat.floor_div_natCast x a] at hb
    change ρ * ((harmonic ⌊x / (a : ℝ)⌋₊ : ℚ) : ℝ) ≤ reciprocalSum p ⌊x⌋₊ ∧
      reciprocalSum p ⌊x⌋₊ ≤ C + ρ * ((harmonic ⌊x / (a : ℝ)⌋₊ : ℚ) : ℝ) at hb
    first
    | simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hb.1 hlog.le
    | simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hb.2 hlog.le

/-- A positive period contains `φ(a)` integers coprime to `a`. -/
theorem coprime_period_card (a : ℕ) :
    ((Ioc 0 a).filter (Nat.Coprime a)).card = a.totient := by
  have hset : Ioc 0 a = Ico 1 (1 + a) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hset]
  exact Nat.filter_coprime_Ico_eq_totient a 1

/-- The harmonic sum over integers coprime to `a` has coefficient `φ(a)/a`. -/
theorem coprime_harmonic_tendsto (a : ℕ) (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ reciprocalSum (Nat.Coprime a) ⌊x⌋₊ / log x)
      atTop (𝓝 ((a.totient : ℝ) / a)) := by
  simpa only [coprime_period_card] using
    reciprocalSum_tendsto (Nat.Coprime a) a ha (Nat.periodic_coprime a)

#print axioms count_error_bounds
#print axioms coprime_harmonic_tendsto

end Erdos975Periodic
