import Mathlib

/-!
# Sampling a finite subset subject to many weight constraints

Sample vertices independently with probability `1/16`. The sub-Gaussian parameter for a
weighted sum is at most the sum of the squared weights, hence at most the weight cap times
the total weight. This allows a union bound over a polynomial number of tests.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace EGDense

noncomputable section

private abbrev coin : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 16, by constructor <;> norm_num⟩

private def centeredCoin (x : Bool) : ℝ := (if x then 1 else 0) - 1 / 16

private lemma centeredCoin_subG : HasSubgaussianMGF centeredCoin 1 coin := by
  have h : HasSubgaussianMGF centeredCoin ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2) coin := by
    apply hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (measurable_of_finite _).aemeasurable
    · apply Filter.Eventually.of_forall
      intro x
      cases x <;> norm_num [centeredCoin, Set.mem_Icc]
    · rw [integral_bernoulliMeasure]
      norm_num [centeredCoin, smul_eq_mul]
  convert h using 1
  apply NNReal.eq
  norm_num

private abbrev draws (V : Type*) [Fintype V] : Measure (V → Bool) :=
  Measure.pi fun _ : V ↦ coin

private def chosen {V : Type*} [Fintype V] (ω : V → Bool) : Finset V :=
  univ.filter fun v ↦ ω v

variable {V : Type*} [Fintype V]

private def fluctuation (w : V → ℕ) (ω : V → Bool) : ℝ :=
  ((∑ v ∈ chosen ω, w v : ℕ) : ℝ) - ((∑ v, w v : ℕ) : ℝ) / 16

/-- The parameter adds over independent vertices; scaling a summand scales its
parameter by the square of its weight. -/
private lemma fluctuation_subG (w : V → ℕ) :
    HasSubgaussianMGF (fluctuation w) (↑(∑ v, (w v) ^ 2) : ℝ≥0) (draws V) := by
  let X (v : V) (x : Bool) : ℝ := (w v : ℝ) * centeredCoin x
  have hX (v : V) : HasSubgaussianMGF (X v) ((w v : ℝ≥0) ^ 2) coin := by
    convert centeredCoin_subG.const_mul (w v : ℝ) using 1
    apply NNReal.eq
    change (w v : ℝ) ^ 2 = (w v : ℝ) ^ 2 * 1
    rw [mul_one]
  have hcoord (v : V) : HasSubgaussianMGF (fun ω : V → Bool ↦ X v (ω v))
      ((w v : ℝ≥0) ^ 2) (draws V) := by
    have hm := measurePreserving_eval (fun _ : V ↦ coin) v
    apply HasSubgaussianMGF.of_map (X := X v) hm.measurable.aemeasurable
    rw [hm.map_eq]
    exact hX v
  have hi : iIndepFun (fun v (ω : V → Bool) ↦ X v (ω v)) (draws V) :=
    iIndepFun_pi (μ := fun _ : V ↦ coin) (X := X) (fun _ ↦ (measurable_of_finite _).aemeasurable)
  have hs := HasSubgaussianMGF.sum_of_iIndepFun (s := univ) hi (fun v _ ↦ hcoord v)
  convert hs using 1
  · funext ω
    simp only [fluctuation, chosen, sum_filter, Nat.cast_sum, X, centeredCoin, mul_sub,
      sum_sub_distrib, ← sum_mul]
    congr 1
    · apply sum_congr rfl
      intro v _
      cases ω v <;> simp
    · ring
  · push_cast
    rfl

private def upperBad (w : V → ℕ) : Set (V → Bool) :=
  {ω | (∑ v, w v) < 4 * ∑ v ∈ chosen ω, w v}

private def lowerBad (w : V → ℕ) : Set (V → Bool) :=
  {ω | 64 * (∑ v ∈ chosen ω, w v) < ∑ v, w v}

/-- The two bad events both deviate from the mean by at least `f/32`, where `f`
is the total weight. If the total weight dominates the cap by a factor `2048*t`,
each individual failure probability is at most `exp (-t)`. -/
private lemma failure_le (w : V → ℕ) (L t : ℕ) (hpos : 0 < ∑ v, w v)
    (hcap : ∀ v, w v ≤ L) (hbig : 2048 * t * L ≤ ∑ v, w v) :
    (draws V).real (upperBad w) ≤ Real.exp (-(t : ℝ)) ∧
      (draws V).real (lowerBad w) ≤ Real.exp (-(t : ℝ)) := by
  let f := ∑ v, w v
  let q := ∑ v, (w v) ^ 2
  have hq : 0 < q := hpos.trans_le <|
    sum_le_sum (fun v _ ↦ Nat.le_self_pow (by decide : 2 ≠ 0) (w v))
  have hqle : q ≤ L * f := by
    unfold q f
    rw [mul_sum]
    exact sum_le_sum fun v _ ↦ by simpa [sq] using Nat.mul_le_mul_right (w v) (hcap v)
  have hnum : 2048 * t * q ≤ f ^ 2 := calc
    2048 * t * q ≤ 2048 * t * (L * f) := Nat.mul_le_mul_left _ hqle
    _ = (2048 * t * L) * f := (mul_assoc _ _ _).symm
    _ ≤ f ^ 2 := by simpa [sq] using Nat.mul_le_mul_right f hbig
  have hnum' : (2048 : ℝ) * t * q ≤ (f : ℝ) ^ 2 := by exact_mod_cast hnum
  have hexp : -((f : ℝ) / 32) ^ 2 / (2 * q) ≤ -(t : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ))).2
    linarith
  have hε : 0 ≤ (f : ℝ) / 32 := by positivity
  have hf : 0 ≤ (f : ℝ) := by positivity
  have hu := ((fluctuation_subG w).measure_ge_le hε).trans (Real.exp_le_exp.mpr hexp)
  have hl := ((fluctuation_subG w).neg.measure_ge_le hε).trans (Real.exp_le_exp.mpr hexp)
  constructor
  · apply (measureReal_mono ?_).trans hu
    intro ω hω
    change f < 4 * ∑ v ∈ chosen ω, w v at hω
    have hh : (f : ℝ) < 4 * ((∑ v ∈ chosen ω, w v : ℕ) : ℝ) := by exact_mod_cast hω
    change (f : ℝ) / 32 ≤ ((∑ v ∈ chosen ω, w v : ℕ) : ℝ) - (f : ℝ) / 16
    linarith
  · apply (measureReal_mono ?_).trans hl
    intro ω hω
    change 64 * (∑ v ∈ chosen ω, w v) < f at hω
    have hh : 64 * ((∑ v ∈ chosen ω, w v : ℕ) : ℝ) < (f : ℝ) := by exact_mod_cast hω
    change (f : ℝ) / 32 ≤ -(((∑ v ∈ chosen ω, w v : ℕ) : ℝ) - (f : ℝ) / 16)
    linarith

open Classical in
private def markedWeight (T : Finset V) (v : V) : ℕ := if v ∈ T then 1 else 0

open Classical in
omit [Fintype V] in
private lemma sum_markedWeight (s T : Finset V) :
    (∑ v ∈ s, markedWeight T v) = (s ∩ T).card := by
  rw [← filter_mem_eq_inter, card_filter]
  rfl

private lemma test_budget {b : ℕ} (hb : 2 ≤ b) :
    2048 * (203 * b) * b ^ 40 ≤ b ^ 88 := by
  have h : 2048 * 203 ≤ b ^ 47 :=
    (show 2048 * 203 ≤ (2 : ℕ) ^ 47 by decide).trans (Nat.pow_le_pow_left hb _)
  calc 2048 * (203 * b) * b ^ 40 = (2048 * 203) * (b ^ 40 * b) := by ac_rfl
       _ ≤ b ^ 47 * (b ^ 40 * b) := Nat.mul_le_mul_right _ h
       _ = b ^ 88 := by rw [← pow_succ, ← pow_add]

private lemma marked_budget {b : ℕ} (hb : 2 ≤ b) :
    8 * (2048 * (203 * b) * 1) ≤ b ^ 99 := by
  have h : 8 * (2048 * 203) ≤ b ^ 98 :=
    (show 8 * (2048 * 203) ≤ (2 : ℕ) ^ 98 by decide).trans (Nat.pow_le_pow_left hb _)
  calc 8 * (2048 * (203 * b) * 1) = (8 * (2048 * 203)) * b := by simp only [mul_one, mul_assoc]
       _ ≤ b ^ 98 * b := Nat.mul_le_mul_right b h
       _ = b ^ 99 := (pow_succ b 98).symm

private lemma union_budget {b k : ℕ} (hb : 2 ≤ b) (hk : k ≤ b ^ 202) :
    ((k : ℝ) + 1) * Real.exp (-(↑(203 * b : ℕ) : ℝ)) < 1 := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have h₁ := Real.add_one_le_exp (b : ℝ)
  have he : 2 < Real.exp b := by linarith
  have hx : (b : ℝ) ≤ Real.exp b := by linarith
  have hk' : (k : ℝ) ≤ (b : ℝ) ^ 202 := by exact_mod_cast hk
  have h₂ : 1 ≤ (b : ℝ) ^ 202 := one_le_pow₀ hb'.le
  have h₃ := pow_le_pow_left₀ (show 0 ≤ (b : ℝ) by positivity) hx 202
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  calc (k : ℝ) + 1 ≤ Real.exp b ^ 202 * 2 := by linarith
       _ < Real.exp b ^ 202 * Real.exp b := mul_lt_mul_of_pos_left he (pow_pos (Real.exp_pos _) _)
       _ = Real.exp (↑(203 * b : ℕ) : ℝ) := by rw [← pow_succ, Nat.cast_mul, ← Real.exp_nat_mul]

open Classical in
/-- A slightly stronger form: the marked set need only cover an eighth of the vertex count,
and no upper bound on that count is needed. -/
theorem exists_sample_subset_of_card_le_eight {I : Type*} [Fintype I] {b : ℕ} (hb : 2 ≤ b)
    (hlo : b ^ 99 ≤ Fintype.card V)
    (hI : Fintype.card I ≤ b ^ 202) (T : Finset V) (hT : Fintype.card V ≤ 8 * T.card)
    (w : I → V → ℕ) (hbig : ∀ i, b ^ 88 ≤ ∑ v, w i v) (hcap : ∀ i v, w i v ≤ b ^ 40) :
    ∃ S₀ : Finset V, T.card ≤ 64 * (S₀ ∩ T).card ∧
      ∀ i, 4 * (∑ v ∈ S₀, w i v) ≤ ∑ v, w i v := by
  let t := 203 * b
  let bad : Set (V → Bool) := lowerBad (markedWeight T) ∪ ⋃ i, upperBad (w i)
  have hbpos : 0 < b := by omega
  have hmw : ∑ v, markedWeight T v = T.card := by simpa using sum_markedWeight univ T
  have hmt : 2048 * t * 1 ≤ T.card := by
    exact Nat.le_of_mul_le_mul_left ((marked_budget hb).trans (hlo.trans hT)) (by decide)
  have hmpos : 0 < T.card := lt_of_lt_of_le (by dsimp [t]; positivity) hmt
  have hmcap (v : V) : markedWeight T v ≤ 1 := by unfold markedWeight; split <;> decide
  have hmark := (failure_le (markedWeight T) 1 t (hmw ▸ hmpos) hmcap (hmw ▸ hmt)).2
  have hup (i : I) := (failure_le (w i) (b ^ 40) t ((pow_pos hbpos _).trans_le (hbig i))
    (hcap i) ((test_budget hb).trans (hbig i))).1
  have hbad : (draws V).real bad < 1 := calc
    _ ≤ (draws V).real (lowerBad (markedWeight T)) + (draws V).real (⋃ i, upperBad (w i)) :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-(t : ℝ)) + ∑ i, (draws V).real (upperBad (w i)) :=
      add_le_add hmark (measureReal_iUnion_fintype_le _)
    _ ≤ Real.exp (-(t : ℝ)) + ∑ _i : I, Real.exp (-(t : ℝ)) :=
      add_le_add (le_refl _) (sum_le_sum fun i _ ↦ hup i)
    _ = ((Fintype.card I : ℝ) + 1) * Real.exp (-(t : ℝ)) := by simp [add_mul, add_comm]
    _ < 1 := union_budget hb hI
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem bad).mp (by
    intro h
    simp [h] at hbad)
  refine ⟨chosen ω, ?_, ?_⟩
  · have h : ω ∉ lowerBad (markedWeight T) := fun H ↦ hω (Or.inl H)
    simpa [lowerBad, sum_markedWeight] using h
  · intro i
    have h : ω ∉ upperBad (w i) := fun H ↦ hω (Or.inr (Set.mem_iUnion.mpr ⟨i, H⟩))
    exact le_of_not_gt h

open Classical in
/-- Finite subset sampling with bounded integer weights. The absolute threshold `2` works
in the specified size window. No independence or other compatibility between tests is needed. -/
theorem exists_sample_subset_of_two_le {I : Type*} [Fintype I] {b : ℕ} (hb : 2 ≤ b)
    (hlo : b ^ 99 ≤ Fintype.card V) (_hhi : Fintype.card V ≤ b ^ 100)
    (hI : Fintype.card I ≤ b ^ 202) (T : Finset V) (hT : Fintype.card V ≤ 6 * T.card)
    (w : I → V → ℕ) (hbig : ∀ i, b ^ 88 ≤ ∑ v, w i v) (hcap : ∀ i v, w i v ≤ b ^ 40) :
    ∃ S₀ : Finset V, T.card ≤ 64 * (S₀ ∩ T).card ∧
      ∀ i, 4 * (∑ v ∈ S₀, w i v) ≤ ∑ v, w i v := by
  apply exists_sample_subset_of_card_le_eight hb hlo hI T _ w hbig hcap
  exact hT.trans (Nat.mul_le_mul_right T.card (by decide : 6 ≤ 8))

universe u v

open Classical in
/-- Reusable sampling in the dense size window, with an absolute choice of `B`
before the vertex type, test type, marked set, and weights. -/
theorem exists_sample_subset :
    ∃ B : ℕ, ∀ b ≥ B, ∀ {V : Type u} [Fintype V] {I : Type v} [Fintype I],
      b ^ 99 ≤ Fintype.card V → Fintype.card V ≤ b ^ 100 → Fintype.card I ≤ b ^ 202 →
      ∀ T : Finset V, Fintype.card V ≤ 6 * T.card → ∀ w : I → V → ℕ,
        (∀ i, b ^ 88 ≤ (∑ v, w i v) ∧ ∀ v, w i v ≤ b ^ 40) →
        ∃ S₀ : Finset V, T.card ≤ 64 * (S₀ ∩ T).card ∧
          ∀ i, 4 * (∑ v ∈ S₀, w i v) ≤ ∑ v, w i v := by
  refine ⟨2, ?_⟩
  intro b hb V _ I _ hlo hhi hI T hT w hw
  exact exists_sample_subset_of_two_le hb hlo hhi hI T hT w (fun i ↦ (hw i).1) (fun i ↦ (hw i).2)

end

end EGDense
