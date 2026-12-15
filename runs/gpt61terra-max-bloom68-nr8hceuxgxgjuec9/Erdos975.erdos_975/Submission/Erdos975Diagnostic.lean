import Submission.Spec

/-!
# Diagnostics for Erdős problem 975

The theorems in this file are independent of the two admitted assertions in the
specification. They make the meanings of the floor and divisor function explicit,
and provide admissible irreducible polynomials of arbitrarily high degree.
-/

open Filter Real Polynomial Asymptotics
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975Diagnostic

/-- The summand really is the number of natural divisors of the integer value,
truncated at zero, cast to the reals. -/
theorem sum_as_divisor_card (f : ℤ[X]) (x : ℝ) :
    Erdos975.Erdos975Sum f x =
      ∑ n ≤ ⌊x⌋₊, ((f.eval (n : ℤ)).toNat.divisors.card : ℝ) := by
  simp [Erdos975.Erdos975Sum, Nat.floor_int, ArithmeticFunction.sigma_zero_apply]

/-- Thus negative evaluations contribute zero, not the divisor count of the
absolute value. -/
theorem divisor_term_of_nonpos (z : ℤ) (hz : z ≤ 0) : (σ 0) ⌊z⌋₊ = 0 := by
  simp [Nat.floor_int, Int.toNat_of_nonpos hz]

/-- Positive integer inputs survive the natural floor exactly. -/
theorem integer_floor_recovers (z : ℤ) (hz : 0 ≤ z) : ((⌊z⌋₊ : ℕ) : ℤ) = z := by
  simpa [Nat.floor_int] using Int.toNat_of_nonneg hz

/-- Every Selmer polynomial of degree at least two has the claimed degree. -/
theorem selmer_natDegree (d : ℕ) (hd : 2 ≤ d) :
    (X ^ d - X - 1 : ℤ[X]).natDegree = d := by
  have h₁ : (X : ℤ[X]).natDegree < ((X : ℤ[X]) ^ d).natDegree := by
    simp only [natDegree_X, natDegree_X_pow]
    omega
  have heq : ((X : ℤ[X]) ^ d - X).natDegree = d := by
    rw [natDegree_sub_eq_left_of_natDegree_lt h₁, natDegree_X_pow]
  have h₂ : (1 : ℤ[X]).natDegree < ((X : ℤ[X]) ^ d - X).natDegree := by
    rw [natDegree_one, heq]
    omega
  rw [natDegree_sub_eq_left_of_natDegree_lt h₂, heq]

/-- The higher-degree cases in the specification are not excluded by its
irreducibility or eventual-positivity hypotheses. -/
theorem selmer_admissible (d : ℕ) (hd : 2 ≤ d) :
    (X ^ d - X - 1 : ℤ[X]).natDegree ≠ 0 ∧
    Irreducible (X ^ d - X - 1 : ℤ[X]) ∧
    (∀ᶠ n : ℤ in atTop, 1 ≤ (X ^ d - X - 1 : ℤ[X]).eval n) := by
  refine ⟨by rw [selmer_natDegree d hd]; omega,
    Polynomial.X_pow_sub_X_sub_one_irreducible (by omega), ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℤ)] with n hn
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  have hp : n ^ 2 ≤ n ^ d := pow_le_pow_right₀ (by omega) hd
  nlinarith [sq_nonneg (n - 2)]

/-- Integer and natural eventuality coincide after casting, for any predicate. -/
theorem eventually_int_iff_nat (p : ℤ → Prop) :
    (∀ᶠ z : ℤ in atTop, p z) ↔ (∀ᶠ n : ℕ in atTop, p n) := by
  constructor
  · intro h
    exact h.natCast_atTop
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    apply eventually_atTop.mpr
    refine ⟨(N : ℤ), ?_⟩
    intro z hz
    have hz0 : 0 ≤ z := le_trans (Int.natCast_nonneg N) hz
    have hNz : N ≤ z.toNat := by omega
    have hp := hN z.toNat hNz
    simpa only [Int.toNat_of_nonneg hz0] using hp

/-- Real-parameter convergence is exactly natural-index convergence. -/
theorem real_tendsto_iff_nat (f : ℤ[X]) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f x / (x * log x)) atTop (𝓝 c) ↔
    Tendsto (fun n : ℕ ↦ Erdos975.Erdos975Sum f n / ((n : ℝ) * log n)) atTop (𝓝 c) := by
  constructor
  · intro h
    simpa only [Function.comp_def] using h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  · intro h
    have hs (x : ℝ) : Erdos975.Erdos975Sum f (⌊x⌋₊ : ℝ) = Erdos975.Erdos975Sum f x := by
      simp [Erdos975.Erdos975Sum]
    have hnat := h.comp (tendsto_nat_floor_atTop (α := ℝ))
    have hfloor : (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) ~[atTop] (fun x : ℝ ↦ x) :=
      Asymptotics.isEquivalent_nat_floor
    have hden := hfloor.mul (hfloor.log (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop))
    have hnorm := (Asymptotics.IsEquivalent.refl (u := fun x : ℝ ↦ Erdos975.Erdos975Sum f (⌊x⌋₊ : ℝ))).div hden
    have hreal := hnorm.tendsto_nhds hnat
    change Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f (⌊x⌋₊ : ℝ) / (x * log x)) atTop (𝓝 c) at hreal
    simpa only [hs] using hreal

/-- Negative `X` is annihilated by the natural floor in every summand. -/
theorem neg_X_sum_zero (x : ℝ) : Erdos975.Erdos975Sum (-X : ℤ[X]) x = 0 := by
  simp [Erdos975.Erdos975Sum, Nat.floor_int]

/-- The positivity assumption rules out the tempting `-X` counterexample. -/
theorem neg_X_not_eventual_positive : ¬ (∀ᶠ n : ℤ in atTop, 1 ≤ (-X : ℤ[X]).eval n) := by
  intro h
  have h' : ∀ᶠ n : ℤ in atTop, 1 ≤ -n := by simpa using h
  obtain ⟨n, hn, hn'⟩ := (h'.and (eventually_ge_atTop (1 : ℤ))).exists
  omega

/-- The quartic integer value truncates to the corresponding natural subtraction. -/
theorem nat_quartic_toNat (n : ℕ) :
    (((n : ℤ) ^ 4 - n - 1).toNat) = n ^ 4 - n - 1 := by
  have hp : n ≤ n ^ 4 := by
    obtain rfl | hn := n.eq_zero_or_pos
    · simp
    · simpa using (pow_le_pow_right₀ (by omega : (1 : ℕ) ≤ n) (show 1 ≤ 4 by omega))
  have hcast : (n : ℤ) ^ 4 - n = ((n ^ 4 - n : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hp]
    simp
  rw [hcast]
  simp

/-- Under the stated positivity hypothesis, every sufficiently late summand
is strictly positive; flooring does not annihilate the tail. -/
theorem eventually_summand_pos (f : ℤ[X])
    (hf : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop, 0 < (σ 0) ⌊f.eval (n : ℤ)⌋₊ := by
  filter_upwards [hf.natCast_atTop] with n hn
  rw [ArithmeticFunction.sigma_pos_iff, Nat.floor_int]
  omega

/-- A nonconstant integer polynomial which is eventually positive diverges to `+∞`. -/
theorem eval_tendsto_atTop (f : ℤ[X]) (hdeg : f.natDegree ≠ 0)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    Tendsto (fun n : ℤ ↦ f.eval n) atTop atTop := by
  have hcofin : Filter.TendstoCofinite f.eval :=
    Polynomial.tendstoCofinite_of_natDegree_ne_zero f hdeg
  have hc : Tendsto f.eval atTop cofinite :=
    hcofin.tendsto_cofinite.mono_left atTop_le_cofinite
  refine tendsto_atTop.2 ?_
  intro b
  have hb : ∀ᶠ n : ℤ in atTop, f.eval n ∉ Set.Icc 1 b :=
    hc.eventually (Set.finite_Icc 1 b).compl_mem_cofinite
  filter_upwards [hpos, hb] with n h1 h2
  by_contra hnot
  exact h2 ⟨h1, (not_le.mp hnot).le⟩

/-- If positivity were omitted, `-X` would be an actual counterexample:
all its summands vanish, while it is nonconstant and irreducible. -/
theorem neg_X_fails_without_positivity :
    (-X : ℤ[X]).natDegree ≠ 0 ∧ Irreducible (-X : ℤ[X]) ∧
    ¬ (∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975.Erdos975Sum (-X : ℤ[X]) x /
      (x * log x)) atTop (𝓝 c)) := by
  have hi : Irreducible (-X : ℤ[X]) :=
    Associated.irreducible ⟨-1, mul_neg_one X⟩ Polynomial.irreducible_X
  refine ⟨by simp, hi, ?_⟩
  rintro ⟨c, hc, ht⟩
  have hz : Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (-X : ℤ[X]) x /
      (x * log x)) atTop (𝓝 0) := by
    simp [neg_X_sum_zero]
  have heq : 0 = c := tendsto_nhds_unique hz ht
  linarith

/-- Exact integer-index form of the quartic Selmer example. -/
theorem quartic_sum_nat (N : ℕ) :
    Erdos975.Erdos975Sum (X ^ 4 - X - 1 : ℤ[X]) N =
      ∑ n ≤ N, ((n ^ 4 - n - 1).divisors.card : ℝ) := by
  rw [sum_as_divisor_card]
  simp only [Nat.floor_natCast, eval_sub, eval_pow, eval_X, eval_one,
    nat_quartic_toNat]

/-- For the eligible quartic, the real limit is precisely the ordinary
natural-index divisor-counting asymptotic. -/
theorem quartic_limit_iff (c : ℝ) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum (X ^ 4 - X - 1 : ℤ[X]) x /
      (x * log x)) atTop (𝓝 c) ↔
    Tendsto (fun N : ℕ ↦ (∑ n ≤ N, ((n ^ 4 - n - 1).divisors.card : ℝ)) /
      ((N : ℝ) * log N)) atTop (𝓝 c) := by
  rw [real_tendsto_iff_nat]
  simp only [quartic_sum_nat]

/-- A proof of the full specification would in particular settle this explicit
quartic divisor asymptotic. This theorem *assumes* the full statement; it does
not use either admitted theorem as an axiom. -/
theorem quartic_necessary_condition (h : type_of% @Erdos975.erdos_975) :
    ∃ c > (0 : ℝ), Tendsto
      (fun N : ℕ ↦ (∑ n ≤ N, ((n ^ 4 - n - 1).divisors.card : ℝ)) /
        ((N : ℝ) * log N)) atTop (𝓝 c) := by
  have ha := selmer_admissible 4 (by omega)
  obtain ⟨c, hc, ht⟩ := h _ ha.1 ha.2.1 ha.2.2
  exact ⟨c, hc, (quartic_limit_iff c).mp ht⟩

/-- A finite change to summands cannot affect an `N log N`-normalized limit. -/
theorem finite_changes_limit_iff (u v : ℕ → ℝ) (c : ℝ)
    (huv : ∀ᶠ n : ℕ in atTop, u n = v n) :
    Tendsto (fun N : ℕ ↦ (∑ n ≤ N, u n) / ((N : ℝ) * log N)) atTop (𝓝 c) ↔
    Tendsto (fun N : ℕ ↦ (∑ n ≤ N, v n) / ((N : ℝ) * log N)) atTop (𝓝 c) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp huv
  let D : ℝ := ∑ n ≤ m, (u n - v n)
  have hdiff : ∀ᶠ N : ℕ in atTop, (∑ n ≤ N, u n) - (∑ n ≤ N, v n) = D := by
    filter_upwards [eventually_ge_atTop m] with N hN
    dsimp [D]
    rw [← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.Iic_subset_Iic.mpr hN)
    intro n hn hnnot
    have hnm : m ≤ n := by simp only [Finset.mem_Iic] at hnnot; omega
    rw [hm n hnm, sub_self]
  have hstable : Tendsto (fun N : ℕ ↦ (∑ n ≤ N, u n) - (∑ n ≤ N, v n))
      atTop (𝓝 D) := (tendsto_const_nhds).congr' (hdiff.mono (fun _ h ↦ h.symm))
  have hcast : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ ↦ log N) atTop atTop := by
    simpa only [Function.comp_def] using Real.tendsto_log_atTop.comp hcast
  have hden := hcast.atTop_mul_atTop₀ hlog
  have hnorm : Tendsto (fun N : ℕ ↦ ((∑ n ≤ N, u n) - (∑ n ≤ N, v n)) /
      ((N : ℝ) * log N)) atTop (𝓝 0) := hstable.div_atTop hden
  constructor
  · intro hu
    have ht : Tendsto (fun N : ℕ ↦ (∑ n ≤ N, v n) / ((N : ℝ) * log N))
        atTop (𝓝 (c - 0)) := (hu.sub hnorm).congr (fun N ↦ by ring)
    simpa only [sub_zero] using ht
  · intro hv
    have ht : Tendsto (fun N : ℕ ↦ (∑ n ≤ N, u n) / ((N : ℝ) * log N))
        atTop (𝓝 (c + 0)) := (hv.add hnorm).congr (fun N ↦ by ring)
    simpa only [add_zero] using ht

/-- Under the specified eventual positivity, replacing truncated values with
absolute values only changes a finite prefix, hence leaves the limit unchanged. -/
theorem toNat_vs_natAbs_limit_iff (f : ℤ[X]) (c : ℝ)
    (hf : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    Tendsto (fun N : ℕ ↦ (∑ n ≤ N, ((f.eval (n : ℤ)).toNat.divisors.card : ℝ)) /
      ((N : ℝ) * log N)) atTop (𝓝 c) ↔
    Tendsto (fun N : ℕ ↦ (∑ n ≤ N, ((f.eval (n : ℤ)).natAbs.divisors.card : ℝ)) /
      ((N : ℝ) * log N)) atTop (𝓝 c) := by
  apply finite_changes_limit_iff
  filter_upwards [hf.natCast_atTop] with n hn
  have hval : 0 ≤ f.eval (n : ℤ) := by omega
  have heq : (f.eval (n : ℤ)).toNat = (f.eval (n : ℤ)).natAbs := by
    apply Int.natCast_inj.mp
    rw [Int.toNat_of_nonneg hval, Int.natAbs_of_nonneg hval]
  rw [heq]

/-- The entire specification is equivalent to the usual natural-index version,
with the same real limit and the integer values truncated at zero. In particular,
the real parameter and the integer filter do not weaken the arithmetic content. -/
theorem spec_iff_natural :
    (type_of% @Erdos975.erdos_975) ↔
    (∀ f : ℤ[X], f.natDegree ≠ 0 → Irreducible f →
      (∀ᶠ n : ℕ in atTop, 1 ≤ f.eval (n : ℤ)) →
      ∃ c > (0 : ℝ), Tendsto
        (fun N : ℕ ↦ (∑ n ≤ N, ((f.eval (n : ℤ)).toNat.divisors.card : ℝ)) /
          ((N : ℝ) * log N)) atTop (𝓝 c)) := by
  constructor
  · intro h f hd hi hp
    obtain ⟨c, hc, ht⟩ := h f hd hi ((eventually_int_iff_nat _).2 hp)
    refine ⟨c, hc, ?_⟩
    have ht' := (real_tendsto_iff_nat f c).1 ht
    simpa only [sum_as_divisor_card, Nat.floor_natCast] using ht'
  · intro h f hd hi hp
    obtain ⟨c, hc, ht⟩ := h f hd hi ((eventually_int_iff_nat _).1 hp)
    refine ⟨c, hc, (real_tendsto_iff_nat f c).2 ?_⟩
    simpa only [sum_as_divisor_card, Nat.floor_natCast] using ht

/-- Equivalently, the whole statement can be expressed using the usual
absolute-value divisor count: natural truncation can affect only finitely
many summands under the positivity hypothesis. -/
theorem spec_iff_natAbs :
    (type_of% @Erdos975.erdos_975) ↔
    (∀ f : ℤ[X], f.natDegree ≠ 0 → Irreducible f →
      (∀ᶠ n : ℕ in atTop, 1 ≤ f.eval (n : ℤ)) →
      ∃ c > (0 : ℝ), Tendsto
        (fun N : ℕ ↦ (∑ n ≤ N, ((f.eval (n : ℤ)).natAbs.divisors.card : ℝ)) /
          ((N : ℝ) * log N)) atTop (𝓝 c)) := by
  rw [spec_iff_natural]
  constructor
  · intro h f hd hi hp
    obtain ⟨c, hc, ht⟩ := h f hd hi hp
    have hpos := (eventually_int_iff_nat (fun z : ℤ ↦ 1 ≤ f.eval z)).2 hp
    exact ⟨c, hc, (toNat_vs_natAbs_limit_iff f c hpos).1 ht⟩
  · intro h f hd hi hp
    obtain ⟨c, hc, ht⟩ := h f hd hi hp
    have hpos := (eventually_int_iff_nat (fun z : ℤ ↦ 1 ≤ f.eval z)).2 hp
    exact ⟨c, hc, (toNat_vs_natAbs_limit_iff f c hpos).2 ht⟩

#print axioms sum_as_divisor_card
#print axioms divisor_term_of_nonpos
#print axioms integer_floor_recovers
#print axioms selmer_natDegree
#print axioms selmer_admissible
#print axioms eventually_int_iff_nat
#print axioms real_tendsto_iff_nat
#print axioms neg_X_sum_zero
#print axioms neg_X_not_eventual_positive
#print axioms nat_quartic_toNat
#print axioms eventually_summand_pos
#print axioms eval_tendsto_atTop
#print axioms neg_X_fails_without_positivity
#print axioms quartic_sum_nat
#print axioms quartic_limit_iff
#print axioms quartic_necessary_condition
#print axioms finite_changes_limit_iff
#print axioms toNat_vs_natAbs_limit_iff
#print axioms spec_iff_natural
#print axioms spec_iff_natAbs

end Erdos975Diagnostic
