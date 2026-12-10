import Submission.LinearModel

/-!
# Primitive linear polynomials and divisor sums in arithmetic progressions

Independent of `Submission/Spec.lean`. All sums use the same zero and natural-floor
conventions as `Linear975.S`.

Main results:
* `tendsto_divisorProgression`: the primitive residue-class divisor asymptotic,
  with explicit inequalities in `divisorProgression_log_bounds`.
* `tendsto_S_primitive_linear`: the limit for every integer `a > 0` with `gcd(a,b)=1`,
  with leading constant `Nat.totient a.toNat / a.toNat`.
* `erdos_975_degree_one`: the exact positive-constant statement for irreducible,
  eventually positive degree-one polynomials. No claim about higher degrees is made.

The proof uses elementary residue counts, hyperbola symmetry, and complete-block
bounds for coprime harmonic sums. The polynomial bridge is an exact reindexing even
when the constant coefficient is negative.
-/

set_option autoImplicit false

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace GeneralLinear975

/- ## Coprime harmonic sums -/

/-- The harmonic sum restricted to integers coprime to the modulus. -/
noncomputable def coprimeHarmonic (q N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 N).filter (Nat.Coprime q), (n : ℝ)⁻¹

lemma coprimeHarmonic_nonneg (q N : ℕ) : 0 ≤ coprimeHarmonic q N := by
  exact Finset.sum_nonneg fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)

lemma coprimeHarmonic_mono (q : ℕ) : Monotone (coprimeHarmonic q) := by
  intro M N hMN
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hMN)
  · intro n _ _
    positivity

lemma card_coprime_block (q k : ℕ) :
    ((Finset.Ioc (q * k) (q * (k + 1))).filter (Nat.Coprime q)).card =
      Nat.totient q := by
  have h : Finset.Ioc (q * k) (q * (k + 1)) =
      Finset.Ico (q * k + 1) (q * k + 1 + q) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico, Nat.mul_add, Nat.mul_one]
    omega
  rw [h]
  exact Nat.filter_coprime_Ico_eq_totient q (q * k + 1)

lemma coprimeHarmonic_block (q k : ℕ) :
    coprimeHarmonic q (q * (k + 1)) = coprimeHarmonic q (q * k) +
      ∑ n ∈ (Finset.Ioc (q * k) (q * (k + 1))).filter (Nat.Coprime q),
        (n : ℝ)⁻¹ := by
  simp only [coprimeHarmonic, Finset.sum_filter]
  exact (Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (by nlinarith)).symm

lemma coprimeHarmonic_blocks_lower (q : ℕ) (hq : 0 < q) (k : ℕ) :
    (q.totient : ℝ) / q * (harmonic k : ℝ) ≤ coprimeHarmonic q (q * k) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  induction k with
  | zero => simp [coprimeHarmonic]
  | succ k ih =>
    rw [coprimeHarmonic_block, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, mul_add (q.totient / q : ℝ)]
    apply add_le_add ih
    calc
      (q.totient : ℝ) / q * (↑(k + 1))⁻¹ =
          ∑ n ∈ (Finset.Ioc (q * k) (q * (k + 1))).filter (Nat.Coprime q),
            (↑(q * (k + 1)) : ℝ)⁻¹ := by
        simp only [Finset.sum_const, nsmul_eq_mul, card_coprime_block, Nat.cast_mul,
          mul_inv_rev, div_eq_mul_inv]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1)
        apply inv_anti₀
        · exact_mod_cast (show 0 < n by omega)
        · exact_mod_cast hn'.2

lemma coprimeHarmonic_blocks_upper (q : ℕ) (hq : 0 < q) (k : ℕ) :
    coprimeHarmonic q (q * (k + 1)) ≤
      coprimeHarmonic q q + (q.totient : ℝ) / q * (harmonic k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [coprimeHarmonic_block, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, mul_add (q.totient / q : ℝ), ← add_assoc]
    apply add_le_add ih
    calc
      (∑ n ∈ (Finset.Ioc (q * (k + 1)) (q * (k + 1 + 1))).filter (Nat.Coprime q),
          (n : ℝ)⁻¹) ≤
          ∑ n ∈ (Finset.Ioc (q * (k + 1)) (q * (k + 1 + 1))).filter (Nat.Coprime q),
            (↑(q * (k + 1)) : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1)
        apply inv_anti₀
        · exact_mod_cast (Nat.mul_pos hq (Nat.succ_pos k))
        · exact_mod_cast hn'.1.le
      _ = (q.totient : ℝ) / q * (↑(k + 1))⁻¹ := by
        simp only [Finset.sum_const, nsmul_eq_mul, card_coprime_block, Nat.cast_mul,
          mul_inv_rev, div_eq_mul_inv]
        ring

/-- Complete residue blocks leave a uniformly bounded remainder in the harmonic sum. -/
lemma coprimeHarmonic_bounds (q N : ℕ) (hq : 0 < q) :
    (q.totient : ℝ) / q * (harmonic (N / q) : ℝ) ≤ coprimeHarmonic q N ∧
      coprimeHarmonic q N ≤ coprimeHarmonic q q +
        (q.totient : ℝ) / q * (harmonic (N / q) : ℝ) := by
  constructor
  · exact (coprimeHarmonic_blocks_lower q hq (N / q)).trans
      (coprimeHarmonic_mono q (Nat.mul_div_le N q))
  · exact (coprimeHarmonic_mono q (Nat.lt_mul_div_succ N hq).le).trans
      (coprimeHarmonic_blocks_upper q hq (N / q))

/-- Logarithmic bounds, including the quotient floor in the residue-block argument. -/
lemma coprimeHarmonic_log_bounds (q N : ℕ) (hq : 0 < q) (hN : q ≤ N) :
    (q.totient : ℝ) / q * (log N - log q) ≤ coprimeHarmonic q N ∧
      coprimeHarmonic q N ≤ coprimeHarmonic q q +
        (q.totient : ℝ) / q * (1 + log N) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (0 : ℝ) < N := by exact_mod_cast (hq.trans_le hN)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht1 : 1 ≤ (N : ℝ) / q := (one_le_div hqR).mpr (by exact_mod_cast hN)
  have hl := log_le_harmonic_floor ((N : ℝ) / q) (by positivity)
  have hu := harmonic_floor_le_one_add_log ((N : ℝ) / q) ht1
  rw [Nat.floor_div_eq_div, Real.log_div hNR.ne' hqR.ne'] at hl hu
  have hu' : (harmonic (N / q) : ℝ) ≤ 1 + log N := by
    have := Real.log_nonneg hq1
    linarith
  constructor
  · exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
      (coprimeHarmonic_bounds q N hq).1
  · exact (coprimeHarmonic_bounds q N hq).2.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hu'
        (show 0 ≤ (q.totient : ℝ) / q by positivity)) _)

/-- The density of reduced residue classes is the coefficient of the logarithm. -/
theorem tendsto_coprimeHarmonic (q : ℕ) (hq : 0 < q) :
    Tendsto (fun N : ℕ => coprimeHarmonic q N / log N) atTop
      (𝓝 ((q.totient : ℝ) / q)) := by
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hi (c : ℝ) : Tendsto (fun N : ℕ => c / log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hl : Tendsto (fun N : ℕ => (q.totient : ℝ) / q * (1 - log q / log N))
      atTop (𝓝 ((q.totient : ℝ) / q)) := by
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (q.totient : ℝ) / q) atTop
        (𝓝 ((q.totient : ℝ) / q))).mul
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (hi (log q)))
  have hu : Tendsto (fun N : ℕ => (q.totient : ℝ) / q +
      (coprimeHarmonic q q + (q.totient : ℝ) / q) / log N)
      atTop (𝓝 ((q.totient : ℝ) / q)) := by
    simpa using tendsto_const_nhds.add (hi (coprimeHarmonic q q + (q.totient : ℝ) / q))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop q, eventually_gt_atTop (1 : ℕ)] with N hN hN1
    have hlogN : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
    calc
      (q.totient : ℝ) / q * (1 - log q / log N) =
          ((q.totient : ℝ) / q * (log N - log q)) / log N := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (coprimeHarmonic_log_bounds q N hq hN).1 hlogN.le
  · filter_upwards [eventually_ge_atTop q, eventually_gt_atTop (1 : ℕ)] with N hN hN1
    have hlogN : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
    calc
      coprimeHarmonic q N / log N ≤
          (coprimeHarmonic q q + (q.totient : ℝ) / q * (1 + log N)) / log N :=
        div_le_div_of_nonneg_right (coprimeHarmonic_log_bounds q N hq hN).2 hlogN.le
      _ = _ := by field_simp; ring

/- ## Residue classes and factor pairs -/

/-- Number of positive integers up to `V` in a fixed residue class. -/
def residueCount (q r V : ℕ) : ℕ :=
  ((Finset.Ioc 0 V).filter (fun v => Nat.ModEq q v r)).card

/-- Uniform, elementary discrepancy bound for a residue class. -/
lemma residueCount_bounds (q r V : ℕ) (hq : 0 < q) :
    (V : ℝ) / q - 2 ≤ residueCount q r V ∧
      (residueCount q r V : ℝ) ≤ (V : ℝ) / q + 2 := by
  have hset : Finset.range (V + 1) = insert 0 (Finset.Ioc 0 V) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hc : Nat.count (fun v => Nat.ModEq q v r) (V + 1) ≤ residueCount q r V + 1 ∧
      residueCount q r V ≤ Nat.count (fun v => Nat.ModEq q v r) (V + 1) := by
    rw [Nat.count_eq_card_filter_range, hset, Finset.filter_insert]
    by_cases h0 : Nat.ModEq q 0 r <;> simp [h0, residueCount]
  rw [Nat.count_modEq_card (V + 1) hq r] at hc
  have hc' : (V + 1) / q ≤ residueCount q r V + 1 ∧
      residueCount q r V ≤ (V + 1) / q + 1 := by
    split_ifs at hc <;> omega
  have hfloor := Nat.lt_floor_add_one ((↑(V + 1) : ℝ) / q)
  rw [Nat.floor_div_eq_div] at hfloor
  have hdiv : (↑((V + 1) / q) : ℝ) ≤ (↑(V + 1) : ℝ) / q := Nat.cast_div_le
  have hlow : (↑((V + 1) / q) : ℝ) ≤ (residueCount q r V : ℝ) + 1 := by
    exact_mod_cast hc'.1
  have hupp : (residueCount q r V : ℝ) ≤ (↑((V + 1) / q) : ℝ) + 1 := by
    exact_mod_cast hc'.2
  have hinv : 0 ≤ 1 / (q : ℝ) ∧ 1 / (q : ℝ) ≤ 1 := by
    constructor
    · positivity
    · exact (div_le_one (by exact_mod_cast hq)).mpr (by exact_mod_cast hq)
  simp only [Nat.cast_add, Nat.cast_one, add_div] at hfloor hdiv
  constructor <;> linarith

/-- The divisor summatory function restricted to one natural residue class. -/
noncomputable def divisorProgression (q r Y : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 Y).filter (fun n => Nat.ModEq q n r), (σ 0 n : ℝ)

/-- Positive factor pairs in the progression, with product at most `Y`. -/
def factorPairs (q r Y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioc 0 Y) ×ˢ (Finset.Ioc 0 Y)).filter
    (fun p => p.1 * p.2 ≤ Y ∧ Nat.ModEq q (p.1 * p.2) r)

/-- One row of the factor-pair count. -/
def rowCount (q r u V : ℕ) : ℕ :=
  ((Finset.Ioc 0 V).filter (fun v => Nat.ModEq q (u * v) r)).card

lemma mul_modEq_residue (q r u : ℕ) (hq : 0 < q) (hu : q.Coprime u) :
    ∃ t : ℕ, ∀ v : ℕ, Nat.ModEq q (u * v) r ↔ Nat.ModEq q v t := by
  let : NeZero q := ⟨hq.ne'⟩
  let t := (((u : ZMod q)⁻¹) * (r : ZMod q)).val
  have ht : Nat.ModEq q (u * t) r := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, show (t : ZMod q) = (u : ZMod q)⁻¹ * (r : ZMod q) from
      ZMod.natCast_zmod_val _, ← mul_assoc, ZMod.coe_mul_inv_eq_one u hu.symm, one_mul]
  refine ⟨t, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · exact (hv.trans ht.symm).cancel_left_of_coprime hu
  · exact (hv.mul_left u).trans ht

lemma rowCount_zero (q r u V : ℕ) (hr : q.Coprime r) (hu : ¬q.Coprime u) :
    rowCount q r u V = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hmod := (Finset.mem_filter.mp hv).2
  have hcop : (u * v).Coprime q := by
    show Nat.gcd (u * v) q = 1
    rw [hmod.gcd_eq]
    exact hr.symm
  exact hu (Nat.coprime_mul_iff_left.mp hcop).1.symm

lemma rowCount_bounds (q r u Y : ℕ) (hq : 0 < q) (hu : q.Coprime u) :
    (Y : ℝ) / q * (u : ℝ)⁻¹ - 3 ≤ rowCount q r u (Y / u) ∧
      (rowCount q r u (Y / u) : ℝ) ≤ (Y : ℝ) / q * (u : ℝ)⁻¹ + 3 := by
  obtain ⟨t, ht⟩ := mul_modEq_residue q r u hq hu
  have heq : rowCount q r u (Y / u) = residueCount q t (Y / u) := by
    simp only [rowCount, residueCount, ht]
  rw [heq]
  have h := residueCount_bounds q t (Y / u) hq
  have hfl := Nat.lt_floor_add_one ((Y : ℝ) / u)
  rw [Nat.floor_div_eq_div] at hfl
  have hfloor : (Y : ℝ) / u - 1 ≤ (↑(Y / u) : ℝ) := by linarith
  have hlo := div_le_div_of_nonneg_right hfloor (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have hhi := div_le_div_of_nonneg_right (Nat.cast_div_le (m := Y) (n := u) (α := ℝ))
    (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have hinv : 1 / (q : ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast hq)).mpr (by exact_mod_cast hq)
  have he : (Y : ℝ) / u / q = (Y : ℝ) / q * (u : ℝ)⁻¹ := by ring
  rw [sub_div, he] at hlo
  rw [he] at hhi
  constructor <;> linarith [h.1, h.2]

/-- Divisor counting is exactly positive factor-pair counting; zero is not counted. -/
lemma divisorProgression_eq_card (q r Y : ℕ) :
    divisorProgression q r Y = (factorPairs q r Y).card := by
  have hcard : (factorPairs q r Y).card =
      ∑ n ∈ (Finset.Ioc 0 Y).filter (fun n => Nat.ModEq q n r), σ 0 n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 * p.2)
      (t := (Finset.Ioc 0 Y).filter (fun n => Nat.ModEq q n r)) (by
        intro p hp
        change p ∈ factorPairs q r Y at hp
        change p.1 * p.2 ∈ (Finset.Ioc 0 Y).filter (fun n => Nat.ModEq q n r)
        simp only [factorPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp ⊢
        exact ⟨⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2.1⟩, hp.2.2⟩)]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Ioc.mp hn'.1
    have heq : (factorPairs q r Y).filter (fun p => p.1 * p.2 = n) =
        n.divisorsAntidiagonal := by
      rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le hnI.1.ne' hnI.2]
      ext p
      simp only [factorPairs, Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · intro h
        exact ⟨⟨h.1, by simpa only [h.2] using And.intro hnI.2 hn'.2⟩, h.2⟩
    rw [heq, ArithmeticFunction.sigma_zero_apply]
    simpa using (Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℕ)))
  unfold divisorProgression
  exact_mod_cast hcard.symm

/- ## Hyperbola estimates and the natural progression limit -/

/-- The part of the hyperbola with its first coordinate at most `K`. -/
def smallPairs (q r Y K : ℕ) : Finset (ℕ × ℕ) :=
  (factorPairs q r Y).filter (fun p => p.1 ≤ K)

lemma card_smallPairs (q r Y K : ℕ) (hK : K ≤ Y) :
    (smallPairs q r Y K).card =
      ∑ u ∈ Finset.Ioc 0 K, rowCount q r u (Y / u) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.Ioc 0 K) (by
    intro p hp
    change p ∈ smallPairs q r Y K at hp
    change p.1 ∈ Finset.Ioc 0 K
    simp only [smallPairs, factorPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Ioc] at hp ⊢
    exact ⟨hp.1.1.1.1, hp.2⟩)]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' := Finset.mem_Ioc.mp hu
  symm
  unfold rowCount
  apply Finset.card_bij (fun v _ => (u, v))
  · intro v hv
    have hv' := Finset.mem_filter.mp hv
    have hvI := Finset.mem_Ioc.mp hv'.1
    have huv : u * v ≤ Y := by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hu'.1).mp hvI.2
    simp only [smallPairs, factorPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Ioc, and_true]
    exact ⟨⟨⟨⟨hu'.1, hu'.2.trans hK⟩, ⟨hvI.1, hvI.2.trans (Nat.div_le_self _ _)⟩⟩,
      ⟨huv, hv'.2⟩⟩, hu'.2⟩
  · intro v hv w hw h
    exact (Prod.mk.inj h).2
  · intro p hp
    have hp' : p ∈ smallPairs q r Y K ∧ p.1 = u := Finset.mem_filter.mp hp
    have hpI := Finset.mem_filter.mp (Finset.mem_filter.mp hp'.1).1
    have hpPos := Finset.mem_product.mp hpI.1
    refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨
      (Finset.mem_Ioc.mp hpPos.2).1, ?_⟩, ?_⟩, ?_⟩
    · apply (Nat.le_div_iff_mul_le hu'.1).mpr
      simpa only [← hp'.2, Nat.mul_comm] using hpI.2.1
    · simpa only [← hp'.2] using hpI.2.2
    · exact Prod.ext hp'.2.symm rfl

lemma card_smallPairs_bounds (q r Y K : ℕ) (hq : 0 < q) (hr : q.Coprime r)
    (hK : K ≤ Y) :
    (Y : ℝ) / q * coprimeHarmonic q K - 3 * K ≤ (smallPairs q r Y K).card ∧
      ((smallPairs q r Y K).card : ℝ) ≤ (Y : ℝ) / q * coprimeHarmonic q K + 3 * K := by
  have heq : ((smallPairs q r Y K).card : ℝ) =
      ∑ u ∈ (Finset.Ioc 0 K).filter (Nat.Coprime q), (rowCount q r u (Y / u) : ℝ) := by
    rw [card_smallPairs q r Y K hK, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : q.Coprime u
    · simp [hu]
    · simp [hu, rowCount_zero q r u (Y / u) hr hu]
  rw [heq]
  have hc : (((Finset.Ioc 0 K).filter (Nat.Coprime q)).card : ℝ) ≤ K := by
    exact_mod_cast (Finset.card_filter_le (Finset.Ioc 0 K) (Nat.Coprime q)).trans_eq
      (by simp)
  constructor
  · calc
      (Y : ℝ) / q * coprimeHarmonic q K - 3 * K ≤
          (Y : ℝ) / q * coprimeHarmonic q K -
            3 * ((Finset.Ioc 0 K).filter (Nat.Coprime q)).card := by linarith
      _ = ∑ u ∈ (Finset.Ioc 0 K).filter (Nat.Coprime q),
          ((Y : ℝ) / q * (u : ℝ)⁻¹ - 3) := by
        simp [coprimeHarmonic, Finset.sum_sub_distrib, Finset.mul_sum, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun u hu =>
        (rowCount_bounds q r u Y hq (Finset.mem_filter.mp hu).2).1
  · calc
      (∑ u ∈ (Finset.Ioc 0 K).filter (Nat.Coprime q), (rowCount q r u (Y / u) : ℝ)) ≤
          ∑ u ∈ (Finset.Ioc 0 K).filter (Nat.Coprime q),
            ((Y : ℝ) / q * (u : ℝ)⁻¹ + 3) :=
        Finset.sum_le_sum fun u hu => (rowCount_bounds q r u Y hq (Finset.mem_filter.mp hu).2).2
      _ = (Y : ℝ) / q * coprimeHarmonic q K +
          3 * ((Finset.Ioc 0 K).filter (Nat.Coprime q)).card := by
        simp [coprimeHarmonic, Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
      _ ≤ _ := by linarith

/-- Hyperbola symmetry, with the entire overlap bounded by the `K` by `K` square. -/
lemma hyperbola_bounds (q r Y K : ℕ) (hY : Y < (K + 1) ^ 2) :
    2 * ((smallPairs q r Y K).card : ℝ) - (K : ℝ) ^ 2 ≤ divisorProgression q r Y ∧
      divisorProgression q r Y ≤ 2 * ((smallPairs q r Y K).card : ℝ) := by
  let R := (factorPairs q r Y).filter (fun p => p.2 ≤ K)
  have hswap : (smallPairs q r Y K).card = R.card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp
      simpa [R, smallPairs, factorPairs, Nat.mul_comm, and_left_comm, and_comm,
        and_assoc] using hp
    · intro p hp p' hp' h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simpa [R, smallPairs, factorPairs, Nat.mul_comm, and_left_comm, and_comm,
        and_assoc] using hp
  have hunion : smallPairs q r Y K ∪ R = factorPairs q r Y := by
    ext p
    simp only [smallPairs, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      by_cases h : p.1 ≤ K
      · exact Or.inl ⟨hp, h⟩
      · right
        refine ⟨hp, ?_⟩
        have hp' := (Finset.mem_filter.mp hp).2.1
        by_contra h'
        have h1 : K + 1 ≤ p.1 := by omega
        have h2 : K + 1 ≤ p.2 := by omega
        have hm := Nat.mul_le_mul h1 h2
        nlinarith
  have hinter : (smallPairs q r Y K ∩ R).card ≤ K ^ 2 := by
    calc
      _ ≤ ((Finset.Ioc 0 K) ×ˢ (Finset.Ioc 0 K)).card := by
        apply Finset.card_le_card
        intro p hp
        have hp' := Finset.mem_inter.mp hp
        have hL := Finset.mem_filter.mp hp'.1
        have hR := Finset.mem_filter.mp hp'.2
        have hpos := Finset.mem_product.mp (Finset.mem_filter.mp hL.1).1
        exact Finset.mem_product.mpr ⟨
          Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hpos.1).1, hL.2⟩,
          Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hpos.2).1, hR.2⟩⟩
      _ = _ := by simp [pow_two]
  have heq := Finset.card_union_add_card_inter (smallPairs q r Y K) R
  rw [hunion, ← hswap] at heq
  have heqR : ((factorPairs q r Y).card : ℝ) + (smallPairs q r Y K ∩ R).card =
      2 * ((smallPairs q r Y K).card : ℝ) := by exact_mod_cast (by omega :
        (factorPairs q r Y).card + (smallPairs q r Y K ∩ R).card =
          2 * (smallPairs q r Y K).card)
  have hinterR : ((smallPairs q r Y K ∩ R).card : ℝ) ≤ (K : ℝ) ^ 2 := by
    exact_mod_cast hinter
  rw [divisorProgression_eq_card]
  constructor
  · linarith
  · have := Nat.cast_nonneg (α := ℝ) (smallPairs q r Y K ∩ R).card
    linarith

/-- An explicit uniform error bound for primitive progression divisor sums.
The integer square root and both floor divisions have already been accounted for. -/
theorem divisorProgression_hyperbola_bounds (q r Y : ℕ) (hq : 0 < q) (hr : q.Coprime r) :
    2 * (Y : ℝ) / q * coprimeHarmonic q Y.sqrt - 7 * Y ≤ divisorProgression q r Y ∧
      divisorProgression q r Y ≤ 2 * (Y : ℝ) / q * coprimeHarmonic q Y.sqrt + 6 * Y := by
  have hs := card_smallPairs_bounds q r Y Y.sqrt hq hr (Nat.sqrt_le_self Y)
  have hh := hyperbola_bounds q r Y Y.sqrt (Nat.lt_succ_sqrt' Y)
  have hk : (Y.sqrt : ℝ) ≤ Y := by exact_mod_cast Nat.sqrt_le_self Y
  have hk2 : (Y.sqrt : ℝ) ^ 2 ≤ Y := by exact_mod_cast Nat.sqrt_le' Y
  simp only [div_eq_mul_inv] at hs ⊢
  constructor <;> nlinarith [hs.1, hs.2, hh.1, hh.2]

lemma log_natSqrt_bounds (Y : ℕ) (hY : 0 < Y) :
    log (Y : ℝ) / 2 - log 2 ≤ log (Y.sqrt : ℝ) ∧
      log (Y.sqrt : ℝ) ≤ log (Y : ℝ) / 2 := by
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hK : (0 : ℝ) < Y.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr hY
  have hK1 : (1 : ℝ) ≤ Y.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr hY
  have hsq : (Y.sqrt : ℝ) ^ 2 ≤ Y := by exact_mod_cast Nat.sqrt_le' Y
  have hsucc : (Y : ℝ) < (Y.sqrt + 1 : ℝ) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' Y
  have hu := Real.log_le_log (by positivity : 0 < (Y.sqrt : ℝ) ^ 2) hsq
  rw [Real.log_pow] at hu
  have hl := Real.log_le_log hYR (show (Y : ℝ) ≤ (2 * (Y.sqrt : ℝ)) ^ 2 by nlinarith)
  rw [Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hK.ne'] at hl
  norm_num only [Nat.cast_ofNat] at hl hu
  constructor <;> linarith

/-- Explicit `O_q(Y)` inequalities with the exact leading coefficient. -/
theorem divisorProgression_log_bounds (q r Y : ℕ) (hq : 0 < q) (hr : q.Coprime r)
    (hY : q ^ 2 ≤ Y) :
    (q.totient : ℝ) / (q : ℝ) ^ 2 * Y * log Y -
        (7 + 2 * ((q.totient : ℝ) / (q : ℝ) ^ 2) * (log 2 + log q)) * Y ≤
      divisorProgression q r Y ∧
    divisorProgression q r Y ≤
      (q.totient : ℝ) / (q : ℝ) ^ 2 * Y * log Y +
        (6 + 2 / (q : ℝ) * (coprimeHarmonic q q + (q.totient : ℝ) / q)) * Y := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hYpos : 0 < Y := (pow_pos hq 2).trans_le hY
  have hK : q ≤ Y.sqrt := Nat.le_sqrt'.mpr hY
  have hc := coprimeHarmonic_log_bounds q Y.sqrt hq hK
  have hl := log_natSqrt_bounds Y hYpos
  have hd : 0 ≤ (q.totient : ℝ) / q := by positivity
  have hlow : (q.totient : ℝ) / q * (log Y / 2 - log 2 - log q) ≤
      coprimeHarmonic q Y.sqrt :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hl.1 _) hd).trans hc.1
  have hupp : coprimeHarmonic q Y.sqrt ≤ coprimeHarmonic q q +
      (q.totient : ℝ) / q * (1 + log Y / 2) :=
    hc.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hl.2 _) hd) _)
  have hh := divisorProgression_hyperbola_bounds q r Y hq hr
  constructor
  · calc
      _ = 2 * (Y : ℝ) / q * ((q.totient : ℝ) / q *
          (log Y / 2 - log 2 - log q)) - 7 * Y := by field_simp; ring
      _ ≤ 2 * (Y : ℝ) / q * coprimeHarmonic q Y.sqrt - 7 * Y :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hlow (by positivity)) _
      _ ≤ _ := hh.1
  · calc
      divisorProgression q r Y ≤ 2 * (Y : ℝ) / q * coprimeHarmonic q Y.sqrt + 6 * Y := hh.2
      _ ≤ 2 * (Y : ℝ) / q * (coprimeHarmonic q q +
          (q.totient : ℝ) / q * (1 + log Y / 2)) + 6 * Y :=
        add_le_add_left (mul_le_mul_of_nonneg_left hupp (by positivity)) _
      _ = _ := by field_simp; ring

/-- Natural progression divisor asymptotic, with no unproved analytic input. -/
theorem tendsto_divisorProgression (q r : ℕ) (hq : 0 < q) (hr : q.Coprime r) :
    Tendsto (fun Y : ℕ => divisorProgression q r Y / ((Y : ℝ) * log Y)) atTop
      (𝓝 ((q.totient : ℝ) / (q : ℝ) ^ 2)) := by
  let c : ℝ := (q.totient : ℝ) / (q : ℝ) ^ 2
  let L : ℝ := 7 + 2 * c * (log 2 + log q)
  let U : ℝ := 6 + 2 / (q : ℝ) * (coprimeHarmonic q q + (q.totient : ℝ) / q)
  have hi (d : ℝ) : Tendsto (fun Y : ℕ => d / log Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hl : Tendsto (fun Y : ℕ => c - L / log Y) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub (hi L)
  have hu : Tendsto (fun Y : ℕ => c + U / log Y) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (hi U)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (q ^ 2), eventually_gt_atTop (1 : ℕ)] with Y hY hY1
    have hYR : (0 : ℝ) < Y := by exact_mod_cast (zero_lt_one.trans hY1)
    have hlog : 0 < log (Y : ℝ) := Real.log_pos (by exact_mod_cast hY1)
    calc
      c - L / log Y = (c * Y * log Y - L * Y) / ((Y : ℝ) * log Y) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (divisorProgression_log_bounds q r Y hq hr hY).1
        (mul_nonneg hYR.le hlog.le)
  · filter_upwards [eventually_ge_atTop (q ^ 2), eventually_gt_atTop (1 : ℕ)] with Y hY hY1
    have hYR : (0 : ℝ) < Y := by exact_mod_cast (zero_lt_one.trans hY1)
    have hlog : 0 < log (Y : ℝ) := Real.log_pos (by exact_mod_cast hY1)
    calc
      divisorProgression q r Y / ((Y : ℝ) * log Y) ≤
          (c * Y * log Y + U * Y) / ((Y : ℝ) * log Y) :=
        div_le_div_of_nonneg_right (divisorProgression_log_bounds q r Y hq hr hY).2
          (mul_nonneg hYR.le hlog.le)
      _ = c + U / log Y := by field_simp

/- ## Exact integer and natural-floor reindexing -/

lemma divisorProgression_sub (q r K T : ℕ) (hKT : K ≤ T) :
    divisorProgression q r T - divisorProgression q r K =
      ∑ m ∈ (Finset.Ioc K T).filter (fun m => Nat.ModEq q m r), (σ 0 m : ℝ) := by
  simp only [divisorProgression, Finset.sum_filter]
  have h := Finset.sum_Ioc_consecutive
    (fun m => if Nat.ModEq q m r then (σ 0 m : ℝ) else 0) (Nat.zero_le K) hKT
  linarith

lemma coprime_int_residue (q : ℕ) (b : ℤ) (hq : 0 < q) (hg : Int.gcd (q : ℤ) b = 1) :
    q.Coprime ((b % (q : ℤ)).toNat) := by
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  show Nat.gcd q ((b % (q : ℤ)).toNat) = 1
  rw [← Int.gcd_natCast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ),
    Int.gcd_comm, Int.gcd_emod, Int.gcd_comm]
  exact hg

/-- Exact reindexing, including all nonpositive values and the fixed initial segment.
No positivity assumption on the top value or on the constant coefficient is needed. -/
lemma sum_linear_eq_progression (q : ℕ) (b : ℤ) (N : ℕ) (hq : 0 < q) :
    (∑ n ∈ Finset.Iic N, (σ 0 (((q : ℤ) * n + b).toNat) : ℝ)) =
      divisorProgression q (b % (q : ℤ)).toNat (((q : ℤ) * N + b).toNat) -
        divisorProgression q (b % (q : ℤ)).toNat ((b - 1).toNat) := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hr : (((b % (q : ℤ)).toNat : ℕ) : ℤ) = b % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hKT : (b - 1).toNat ≤ ((q : ℤ) * N + b).toNat :=
    Int.toNat_le_toNat (by nlinarith [Int.natCast_nonneg N])
  rw [divisorProgression_sub _ _ _ _ hKT]
  have hpos (n : ℕ) (hn : (σ 0 (((q : ℤ) * n + b).toNat) : ℝ) ≠ 0) :
      0 < (q : ℤ) * n + b := by
    by_contra h
    have hz : ((q : ℤ) * n + b).toNat = 0 := Int.toNat_of_nonpos (by omega)
    simp [hz] at hn
  apply Finset.sum_bij_ne_zero (fun (n : ℕ) _ _ => ((q : ℤ) * (n : ℤ) + b).toNat)
  · intro n hn hnz
    have hnN := Finset.mem_Iic.mp hn
    have hnp := hpos n hnz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
    · apply (Int.toNat_lt_toNat hnp).mpr
      nlinarith [Int.natCast_nonneg n]
    · apply Int.toNat_le_toNat
      have hnNZ : (n : ℤ) ≤ N := by exact_mod_cast hnN
      nlinarith
    · apply Int.natCast_modEq_iff.mp
      rw [Int.toNat_of_nonneg hnp.le, hr]
      simp [Int.ModEq]
  · intro n hn hnz m hm hmz heq
    have hcast := congrArg (fun k : ℕ => (k : ℤ)) heq
    rw [Int.toNat_of_nonneg (hpos n hnz).le,
      Int.toNat_of_nonneg (hpos m hmz).le] at hcast
    exact Int.natCast_inj.mp (mul_left_cancel₀ hqZ.ne' (add_right_cancel hcast))
  · intro m hm hmz
    have hm' := Finset.mem_filter.mp hm
    have hmI := Finset.mem_Ioc.mp hm'.1
    have hmb : b ≤ (m : ℤ) := by omega
    have hmTop : (m : ℤ) ≤ (q : ℤ) * N + b := by omega
    have hmMod : Int.ModEq (q : ℤ) (m : ℤ) b := by
      have h := Int.natCast_modEq_iff.mpr hm'.2
      rw [hr] at h
      exact h.trans (Int.mod_modEq b (q : ℤ))
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hmMod.symm
    have hz0 : 0 ≤ z := by nlinarith
    have hzN : z ≤ (N : ℤ) := by nlinarith
    have heval : (q : ℤ) * (z.toNat : ℤ) + b = m := by
      rw [Int.toNat_of_nonneg hz0]
      linarith
    have hevalNat : ((q : ℤ) * (z.toNat : ℤ) + b).toNat = m := by
      rw [heval, Int.toNat_natCast]
    refine ⟨z.toNat, Finset.mem_Iic.mpr (Int.toNat_le.mpr hzN), ?_, hevalNat⟩
    simpa only [hevalNat] using hmz
  · intro n hn hnz
    rfl

/-- The exact polynomial/real-floor bridge to the natural progression sum. -/
lemma S_linear_eq_progression (q : ℕ) (b : ℤ) (x : ℝ) (hq : 0 < q) :
    Linear975.S (C (q : ℤ) * X + C b) x =
      divisorProgression q (b % (q : ℤ)).toNat (((q : ℤ) * (⌊x⌋₊ : ℤ) + b).toNat) -
        divisorProgression q (b % (q : ℤ)).toNat ((b - 1).toNat) := by
  simpa only [Linear975.S, eval_add, eval_mul, eval_C, eval_X, Nat.floor_int] using
    sum_linear_eq_progression q b ⌊x⌋₊ hq

/- ## Rescaling and the positive-slope linear limit -/

/-- Positive asymptotically linear changes of variable preserve the logarithmic factor. -/
lemma tendsto_log_ratio (g : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hg : Tendsto g atTop atTop)
    (hdiv : Tendsto (fun x : ℝ => g x / x) atTop (𝓝 a)) :
    Tendsto (fun x : ℝ => log (g x) / log x) atTop (𝓝 1) := by
  have hc : Tendsto (fun x : ℝ => log (g x / x) / log x) atTop (𝓝 0) :=
    (hdiv.log ha.ne').div_atTop Real.tendsto_log_atTop
  have ht : Tendsto (fun x : ℝ => 1 + log (g x / x) / log x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hc
  refine ht.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with x hgx hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl : 0 < log x := Real.log_pos hx
  rw [Real.log_div hgx.ne' hx0.ne']
  field_simp
  ring

/-- Transfer a natural-cutoff asymptotic along an asymptotically linear real cutoff. -/
lemma tendsto_normalized_comp (F : ℕ → ℝ) (c a : ℝ) (k : ℝ → ℕ) (ha : 0 < a)
    (hF : Tendsto (fun N : ℕ => F N / ((N : ℝ) * log N)) atTop (𝓝 c))
    (hk : Tendsto k atTop atTop)
    (hdiv : Tendsto (fun x : ℝ => (k x : ℝ) / x) atTop (𝓝 a)) :
    Tendsto (fun x : ℝ => F (k x) / (x * log x)) atTop (𝓝 (c * a)) := by
  have hkr : Tendsto (fun x => (k x : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
  have hl := tendsto_log_ratio (fun x => (k x : ℝ)) a ha hkr hdiv
  have ht : Tendsto (fun x : ℝ => F (k x) / ((k x : ℝ) * log (k x)) *
      ((k x : ℝ) / x * (log (k x) / log x))) atTop (𝓝 (c * a)) := by
    simpa using (hF.comp hk).mul (hdiv.mul hl)
  refine ht.congr' ?_
  filter_upwards [hkr.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with x hkx hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hk0 : (0 : ℝ) < k x := zero_lt_one.trans hkx
  have hlx : 0 < log x := Real.log_pos hx
  have hlk : 0 < log (k x : ℝ) := Real.log_pos hkx
  field_simp

/-- Natural cutoff in the values of a positive-slope integer linear polynomial. -/
noncomputable def linearCutoff (q : ℕ) (b : ℤ) (x : ℝ) : ℕ :=
  ((q : ℤ) * (⌊x⌋₊ : ℤ) + b).toNat

lemma linearCutoff_eq_floor (q : ℕ) (b : ℤ) (x : ℝ) :
    linearCutoff q b x = ⌊(q : ℝ) * (⌊x⌋₊ : ℝ) + b⌋₊ := by
  have h : (q : ℝ) * (⌊x⌋₊ : ℝ) + b = (((q : ℤ) * (⌊x⌋₊ : ℤ) + b : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [h, ← Int.floor_toNat, Int.floor_intCast]
  rfl

lemma linearCutoff_limits (q : ℕ) (b : ℤ) (hq : 0 < q) :
    Tendsto (linearCutoff q b) atTop atTop ∧
      Tendsto (fun x : ℝ => (linearCutoff q b x : ℝ) / x) atTop (𝓝 (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hfloor : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_nat_floor_atTop
  have hs : Tendsto (fun x : ℝ => (q : ℝ) * (⌊x⌋₊ : ℝ) + b) atTop atTop :=
    (hfloor.const_mul_atTop hqR).atTop_add tendsto_const_nhds
  have hk : Tendsto (linearCutoff q b) atTop atTop := by
    simpa only [Function.comp_def, ← linearCutoff_eq_floor] using tendsto_nat_floor_atTop.comp hs
  refine ⟨hk, ?_⟩
  have hb : Tendsto (fun x : ℝ => (b : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hratio : Tendsto (fun x : ℝ => ((q : ℝ) * (⌊x⌋₊ : ℝ) + b) / x)
      atTop (𝓝 (q : ℝ)) := by
    simpa only [mul_one, add_zero, add_div, mul_div_assoc] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (q : ℝ)) atTop (𝓝 (q : ℝ))).mul
        tendsto_nat_floor_div_atTop).add hb
  have ht : Tendsto (fun x : ℝ =>
      ((⌊(q : ℝ) * (⌊x⌋₊ : ℝ) + b⌋₊ : ℕ) : ℝ) / ((q : ℝ) * (⌊x⌋₊ : ℝ) + b) *
        (((q : ℝ) * (⌊x⌋₊ : ℝ) + b) / x)) atTop (𝓝 (q : ℝ)) := by
    simpa using (tendsto_nat_floor_div_atTop.comp hs).mul hratio
  refine ht.congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  rw [linearCutoff_eq_floor]
  field_simp

/-- The full primitive positive-slope linear limit, with a natural slope and an
arbitrary integer constant coefficient. -/
theorem tendsto_S_primitive_linear_nat (q : ℕ) (b : ℤ) (hq : 0 < q)
    (hg : Int.gcd (q : ℤ) b = 1) :
    Tendsto (fun x : ℝ => Linear975.S (C (q : ℤ) * X + C b) x / (x * log x)) atTop
      (𝓝 ((q.totient : ℝ) / q)) := by
  let r := (b % (q : ℤ)).toNat
  have hr : q.Coprime r := coprime_int_residue q b hq hg
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hk := linearCutoff_limits q b hq
  have ht := tendsto_normalized_comp (divisorProgression q r)
    ((q.totient : ℝ) / (q : ℝ) ^ 2) (q : ℝ) (linearCutoff q b) hqR
    (tendsto_divisorProgression q r hq hr) hk.1 hk.2
  have heq : (q.totient : ℝ) / (q : ℝ) ^ 2 * q = (q.totient : ℝ) / q := by
    field_simp
  rw [heq] at ht
  have hc : Tendsto (fun x : ℝ => divisorProgression q r (b - 1).toNat / (x * log x))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop)
  have hs : Tendsto (fun x : ℝ =>
      (divisorProgression q r (linearCutoff q b x) - divisorProgression q r (b - 1).toNat) /
        (x * log x)) atTop (𝓝 ((q.totient : ℝ) / q)) := by
    simpa only [sub_div, sub_zero] using ht.sub hc
  refine hs.congr' (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [S_linear_eq_progression q b x hq]
  rfl

/-- The requested explicit constant for every primitive integer linear polynomial
of positive slope. -/
theorem tendsto_S_primitive_linear (a b : ℤ) (ha : 0 < a) (hg : Int.gcd a b = 1) :
    Tendsto (fun x : ℝ => Linear975.S (C a * X + C b) x / (x * log x)) atTop
      (𝓝 ((Nat.totient a.toNat : ℝ) / a.toNat)) := by
  have hcast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hapos : 0 < a.toNat := by omega
  have hg' : Int.gcd (a.toNat : ℤ) b = 1 := by simpa only [hcast] using hg
  simpa only [hcast] using tendsto_S_primitive_linear_nat a.toNat b hapos hg'

lemma gcd_eq_one_of_primitive_linear (a b : ℤ)
    (hp : (C a * X + C b : ℤ[X]).IsPrimitive) : Int.gcd a b = 1 := by
  have hd : C (Int.gcd a b : ℤ) ∣ (C a * X + C b : ℤ[X]) := by
    obtain ⟨u, hu⟩ := Int.gcd_dvd_left a b
    obtain ⟨v, hv⟩ := Int.gcd_dvd_right a b
    refine ⟨C u * X + C v, ?_⟩
    calc
      C a * X + C b = C ((Int.gcd a b : ℤ) * u) * X + C ((Int.gcd a b : ℤ) * v) :=
        congrArg₂ (fun a b : ℤ => (C a * X + C b : ℤ[X])) hu hv
      _ = _ := by simp only [map_mul]; ring
  simpa only [Int.natAbs_natCast] using Int.isUnit_iff_natAbs_eq.mp (hp _ hd)

lemma slope_pos_of_eventually_positive (a b : ℤ) (ha : a ≠ 0)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ a * n + b) : 0 < a := by
  by_contra h
  have ha' : a ≤ -1 := by omega
  obtain ⟨n, hn, hn1, hnb⟩ :=
    (hpos.and ((eventually_ge_atTop (1 : ℤ)).and (eventually_ge_atTop (b + 1)))).exists
  have hm := mul_le_mul_of_nonneg_right ha' (show 0 ≤ n by omega)
  nlinarith

lemma primitive_positive_linear_representation (f : ℤ[X]) (hdeg : f.natDegree = 1)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ a b : ℤ, 0 < a ∧ Int.gcd a b = 1 ∧ f = C a * X + C b := by
  obtain ⟨a, ha, b, hf⟩ := Polynomial.natDegree_eq_one.mp hdeg
  have hprim := hirr.isPrimitive (by omega : f.natDegree ≠ 0)
  rw [← hf] at hprim hpos
  have hapos := slope_pos_of_eventually_positive a b ha (by simpa using hpos)
  exact ⟨a, b, hapos, gcd_eq_one_of_primitive_linear a b hprim, hf.symm⟩

/-- An intrinsic formulation of the primitive degree-one asymptotic. -/
theorem tendsto_S_irreducible_linear (f : ℤ[X]) (hdeg : f.natDegree = 1)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    Tendsto (fun x : ℝ => Linear975.S f x / (x * log x)) atTop
      (𝓝 ((Nat.totient f.leadingCoeff.toNat : ℝ) / f.leadingCoeff.toNat)) := by
  obtain ⟨a, b, ha, hg, rfl⟩ := primitive_positive_linear_representation f hdeg hirr hpos
  rw [Polynomial.leadingCoeff_linear ha.ne']
  exact tendsto_S_primitive_linear a b ha hg

/-- The positive-constant conjecture for every irreducible, eventually positive
integer polynomial of degree one, without a monicity assumption. -/
theorem exists_pos_tendsto_S_of_natDegree_eq_one (f : ℤ[X]) (hdeg : f.natDegree = 1)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ => Linear975.S f x / (x * log x)) atTop (𝓝 c) := by
  obtain ⟨a, b, ha, hg, rfl⟩ := primitive_positive_linear_representation f hdeg hirr hpos
  have haN : 0 < a.toNat := by omega
  have hphi : 0 < (Nat.totient a.toNat : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr haN
  exact ⟨(Nat.totient a.toNat : ℝ) / a.toNat,
    div_pos hphi (by exact_mod_cast haN), tendsto_S_primitive_linear a b ha hg⟩

/-- The degree-one case with the summand and both natural floors written literally
as in `Spec.lean`.  The file does not import that specification or its declarations.
This is only the linear case, not the conjecture in arbitrary degree. -/
theorem erdos_975_degree_one (f : ℤ[X]) (hdeg : f.natDegree = 1)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ),
      Tendsto (fun x : ℝ => (∑ n ≤ ⌊x⌋₊, (σ 0 ⌊f.eval ↑n⌋₊ : ℝ)) / (x * log x))
        atTop (𝓝 c) := by
  exact exists_pos_tendsto_S_of_natDegree_eq_one f hdeg hirr hpos

end GeneralLinear975
