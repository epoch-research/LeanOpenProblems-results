import Submission.SpectralHeight
import Submission.Partial

/-!
# Fermat Euler products and uniform tails

Every selection of Fermat Euler factors has a positive limit. The estimates
below are uniform in the selection and make no primality assumption on the
Fermat numbers. They are intended as ingredients for the spectral argument.
-/

namespace Erdos1003.Spectral

open scoped Nat Topology
open Finset Filter
open Erdos1003.Partial

/-- The power of two preceding a Fermat number. -/
def fermatPower (j : ℕ) : ℕ := 2 ^ (2 ^ j)

/-- The (formal) Euler factor `(F_j-1)/F_j`, even when `F_j` is composite. -/
noncomputable def fermatFactor (j : ℕ) : ℝ :=
  (fermatPower j : ℝ) / (Nat.fermatNumber j : ℝ)

/-- A finite product selected by a Boolean sequence. -/
noncomputable def fermatPartial (s : ℕ → Bool) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, if s i then fermatFactor i else 1

/-- The full finite product, including composite Fermat numbers. -/
noncomputable def fermatFull (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, fermatFactor i

lemma fermatNumber_eq_power_add_one (j : ℕ) :
    Nat.fermatNumber j = fermatPower j + 1 := by
  rfl

lemma fermatPower_ge_two_nat (j : ℕ) : 2 ≤ fermatPower j := by
  exact Nat.le_pow (Nat.two_pow_pos j)

lemma fermatPower_pos_nat (j : ℕ) : 0 < fermatPower j := by
  have := fermatPower_ge_two_nat j
  omega

lemma fermatPower_ge_two (j : ℕ) : (2 : ℝ) ≤ fermatPower j := by
  exact_mod_cast fermatPower_ge_two_nat j

lemma fermatPower_succ (j : ℕ) : fermatPower (j+1) = fermatPower j ^ 2 := by
  simp only [fermatPower, pow_succ, pow_mul]

lemma fermatFactor_eq (j : ℕ) :
    fermatFactor j = (fermatPower j : ℝ) / ((fermatPower j : ℝ) + 1) := by
  simp [fermatFactor, fermatNumber_eq_power_add_one]

lemma fermatFactor_pos (j : ℕ) : 0 < fermatFactor j := by
  rw [fermatFactor_eq]
  have h := fermatPower_ge_two j
  positivity

lemma fermatFactor_lt_one (j : ℕ) : fermatFactor j < 1 := by
  rw [fermatFactor_eq]
  have h := fermatPower_ge_two j
  exact (div_lt_one (by linarith : (0:ℝ) < (fermatPower j : ℝ) + 1)).mpr (by linarith)

lemma fermatFull_pos (j : ℕ) : 0 < fermatFull j := by
  apply Finset.prod_pos
  intro i hi
  exact fermatFactor_pos i

lemma fermatPartial_pos (s : ℕ → Bool) (j : ℕ) : 0 < fermatPartial s j := by
  apply Finset.prod_pos
  intro i hi
  split_ifs
  · exact fermatFactor_pos i
  · norm_num

lemma fermatPartial_le_one (s : ℕ → Bool) (j : ℕ) : fermatPartial s j ≤ 1 := by
  apply Finset.prod_le_one
  · intro i hi
    split_ifs
    · exact (fermatFactor_pos i).le
    · norm_num
  · intro i hi
    split_ifs
    · exact (fermatFactor_lt_one i).le
    · norm_num

lemma fermatFull_le_partial (s : ℕ → Bool) (j : ℕ) : fermatFull j ≤ fermatPartial s j := by
  apply Finset.prod_le_prod
  · intro i hi
    exact (fermatFactor_pos i).le
  · intro i hi
    split_ifs
    · rfl
    · exact (fermatFactor_lt_one i).le

/-- The exact finite product identity, expressed without division. -/
theorem fermatFull_balance (j : ℕ) :
    fermatFull j * (2 * ((fermatPower j : ℝ) - 1)) = fermatPower j := by
  let A : ℕ := ∏ i ∈ Finset.range j, fermatPower i
  let B : ℕ := ∏ i ∈ Finset.range j, Nat.fermatNumber i
  have hA : 2 * A = fermatPower j := by
    simpa [A, fermatPower, Nat.fermatNumber] using fermat_pred_product j
  have hB : B + 1 = fermatPower j := by
    dsimp [B]
    rw [Nat.prod_fermatNumber]
    simp only [fermatPower, Nat.fermatNumber]
    have hpos := Nat.two_pow_pos (2^j)
    omega
  have hBpos : 0 < B := by
    dsimp [B]
    apply Finset.prod_pos
    intro i hi
    have := Nat.two_lt_fermatNumber i
    omega
  have hprod : fermatFull j = (A : ℝ) / B := by
    dsimp [fermatFull, fermatFactor, A, B]
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  have hA' : (2 : ℝ) * A = fermatPower j := by exact_mod_cast hA
  have hB' : (B : ℝ) + 1 = fermatPower j := by exact_mod_cast hB
  have hB'pos : (0 : ℝ) < B := by exact_mod_cast hBpos
  rw [hprod]
  field_simp
  nlinarith

lemma fermatFull_gt_half (j : ℕ) : (1 / 2 : ℝ) < fermatFull j := by
  have hbal := fermatFull_balance j
  have hp := fermatPower_ge_two j
  have hpos := fermatFull_pos j
  nlinarith

lemma fermatPartial_gt_half (s : ℕ → Bool) (j : ℕ) :
    (1 / 2 : ℝ) < fermatPartial s j :=
  lt_of_lt_of_le (fermatFull_gt_half j) (fermatFull_le_partial s j)

lemma fermatPartial_antitone (s : ℕ → Bool) : Antitone (fermatPartial s) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [fermatPartial, Finset.prod_range_succ]
  change fermatPartial s j * (if s j then fermatFactor j else 1) ≤ fermatPartial s j
  by_cases h : s j
  · simp only [h, ↓reduceIte]
    nlinarith [fermatPartial_pos s j, fermatFactor_lt_one j]
  · simp [h]

/-- The limiting product of an arbitrary selected subset of the Fermat factors. -/
noncomputable def fermatLimit (s : ℕ → Bool) : ℝ := ⨅ j, fermatPartial s j

theorem fermatPartial_tendsto (s : ℕ → Bool) :
    Tendsto (fermatPartial s) atTop (𝓝 (fermatLimit s)) := by
  apply tendsto_atTop_ciInf (fermatPartial_antitone s)
  refine ⟨0, ?_⟩
  rintro x ⟨j, rfl⟩
  exact (fermatPartial_pos s j).le

lemma fermatLimit_le_partial (s : ℕ → Bool) (j : ℕ) :
    fermatLimit s ≤ fermatPartial s j :=
  (fermatPartial_antitone s).le_of_tendsto (fermatPartial_tendsto s) j

lemma half_le_fermatLimit (s : ℕ → Bool) : (1 / 2 : ℝ) ≤ fermatLimit s := by
  apply ge_of_tendsto (fermatPartial_tendsto s)
  exact Eventually.of_forall (fun j => (fermatPartial_gt_half s j).le)

lemma fermatLimit_pos (s : ℕ → Bool) : 0 < fermatLimit s := by
  have := half_le_fermatLimit s
  linarith

lemma fermatLimit_le_one (s : ℕ → Bool) : fermatLimit s ≤ 1 := by
  exact (fermatLimit_le_partial s 0).trans (fermatPartial_le_one s 0)

/-- The full Fermat product from index `j` to any finite later index is strictly
larger than `1 - 1/t_j`, where `t_j=2^(2^j)`. -/
theorem fermatFull_tail_lower {j k : ℕ} (hjk : j ≤ k) :
    ((fermatPower j : ℝ) - 1) / (fermatPower j : ℝ) <
      ∏ i ∈ Finset.Ico j k, fermatFactor i := by
  let T : ℝ := fermatPower j
  let C : ℝ := fermatFull j
  let Q : ℝ := ∏ i ∈ Finset.Ico j k, fermatFactor i
  have ht : (2:ℝ) ≤ T := fermatPower_ge_two j
  have hC : 0 < C := fermatFull_pos j
  have hbal : C * (2*(T-1)) = T := fermatFull_balance j
  have hsplit : C * Q = fermatFull k := by
    exact Finset.prod_range_mul_prod_Ico fermatFactor hjk
  have hhalf : (1/2:ℝ) < C*Q := by rw [hsplit]; exact fermatFull_gt_half k
  have hmul := mul_lt_mul_of_pos_right hhalf (show (0:ℝ) < 2*(T-1) by linarith)
  have hbalQ := congrArg (fun x : ℝ => x*Q) hbal
  change (T-1)/T < Q
  apply (div_lt_iff₀ (by linarith : (0:ℝ) < T)).mpr
  nlinarith

/-- A uniform relative tail bound for every subset of the Fermat factors. -/
theorem fermatLimit_relative_lower (s : ℕ → Bool) (j : ℕ) :
    fermatPartial s j * (((fermatPower j : ℝ) - 1) / (fermatPower j : ℝ)) ≤
      fermatLimit s := by
  apply ge_of_tendsto (fermatPartial_tendsto s)
  refine (eventually_ge_atTop j).mono ?_
  intro k hjk
  let g : ℕ → ℝ := fun i => if s i then fermatFactor i else 1
  have htail : (∏ i ∈ Finset.Ico j k, fermatFactor i) ≤
      ∏ i ∈ Finset.Ico j k, g i := by
    apply Finset.prod_le_prod
    · intro i hi
      exact (fermatFactor_pos i).le
    · intro i hi
      dsimp [g]
      split_ifs
      · rfl
      · exact (fermatFactor_lt_one i).le
  have hsplit : fermatPartial s j * (∏ i ∈ Finset.Ico j k, g i) = fermatPartial s k := by
    exact Finset.prod_range_mul_prod_Ico g hjk
  have hprod : ((fermatPower j : ℝ) - 1) / (fermatPower j : ℝ) ≤
      ∏ i ∈ Finset.Ico j k, g i := (fermatFull_tail_lower hjk).le.trans htail
  rw [← hsplit]
  exact mul_le_mul_of_nonneg_left hprod (fermatPartial_pos s j).le

/-- Uniform absolute tail bound, independent of the subset. -/
theorem fermatLimit_tail_bound (s : ℕ → Bool) (j : ℕ) :
    0 ≤ fermatPartial s j - fermatLimit s ∧
      fermatPartial s j - fermatLimit s ≤ 1 / (fermatPower j : ℝ) := by
  have hle := fermatLimit_le_partial s j
  have hrel := fermatLimit_relative_lower s j
  have hp : (0:ℝ) < fermatPower j := by have := fermatPower_ge_two j; linarith
  have heq : (((fermatPower j : ℝ) - 1) / (fermatPower j : ℝ)) =
      1 - 1 / (fermatPower j : ℝ) := by field_simp
  rw [heq] at hrel
  have hone := fermatPartial_le_one s j
  have hinv : (0:ℝ) ≤ 1 / (fermatPower j : ℝ) := by positivity
  constructor
  · linarith
  · nlinarith

lemma fermatPower_tendsto_atTop :
    Tendsto (fun j : ℕ => (fermatPower j : ℝ)) atTop atTop := by
  apply Filter.tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ))
  · intro j
    have hj : j ≤ fermatPower j := by
      have h1 : j ≤ 2^j := (Nat.lt_two_pow_self (n := j)).le
      have h2 : (2:ℕ)^j ≤ 2^(2^j) := Nat.pow_le_pow_right (by omega) h1
      exact h1.trans h2
    exact_mod_cast hj
  · exact tendsto_natCast_atTop_atTop

lemma fermatPower_inv_tendsto_zero :
    Tendsto (fun j : ℕ => 1 / (fermatPower j : ℝ)) atTop (𝓝 0) := by
  have h : (fun j : ℕ => 1 / (fermatPower j : ℝ)) =
      (fun j : ℕ => (fermatPower j : ℝ))⁻¹ := by
    funext j
    simp
  rw [h]
  exact fermatPower_tendsto_atTop.inv_tendsto_atTop

/-- The full infinite product of all Fermat Euler factors is exactly one half. -/
theorem fermatFull_limit : fermatLimit (fun _ => true) = (1 / 2 : ℝ) := by
  have hlow := half_le_fermatLimit (fun _ => true)
  have hupp (j : ℕ) : fermatFull j ≤ (1 / 2 : ℝ) + 1 / (fermatPower j : ℝ) := by
    let t : ℝ := fermatPower j
    let c : ℝ := fermatFull j
    have ht : 2 ≤ t := fermatPower_ge_two j
    have hc : 0 < c := fermatFull_pos j
    have hb : c * (2*(t-1)) = t := fermatFull_balance j
    have htpos : 0 < t := by linarith
    have hmul : t * (1/t) = 1 := by field_simp
    have hpos : 0 ≤ 1/t := by positivity
    change c ≤ 1/2 + 1/t
    nlinarith
  have hlim : Tendsto (fun j : ℕ => (1/2 : ℝ) + 1 / (fermatPower j : ℝ))
      atTop (𝓝 (1/2 : ℝ)) := by
    simpa using tendsto_const_nhds.add fermatPower_inv_tendsto_zero
  have hhigh : fermatLimit (fun _ => true) ≤ (1/2 : ℝ) := by
    apply ge_of_tendsto hlim
    apply Eventually.of_forall
    intro j
    have h := (fermatLimit_le_partial (fun _ => true) j)
    have heq : fermatPartial (fun _ => true) j = fermatFull j := by
      simp [fermatPartial, fermatFull]
    rw [heq] at h
    exact h.trans (hupp j)
  linarith

lemma fermatPartial_succ (s : ℕ → Bool) (j : ℕ) :
    fermatPartial s (j+1) = fermatPartial s j * (if s j then fermatFactor j else 1) := by
  simp only [fermatPartial, Finset.prod_range_succ]

lemma fermatPartial_congr {s t : ℕ → Bool} {j : ℕ} (h : ∀ i < j, s i = t i) :
    fermatPartial s j = fermatPartial t j := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

/-- A single Fermat factor dominates the whole later unsigned tail. -/
theorem fermatFactor_head_lt_tail (j : ℕ) :
    fermatFactor j < (((fermatPower (j+1) : ℝ) - 1) / (fermatPower (j+1) : ℝ)) := by
  let t : ℝ := fermatPower j
  have ht : 2 ≤ t := fermatPower_ge_two j
  have htpos : 0 < t := by linarith
  rw [fermatFactor_eq, fermatPower_succ]
  push_cast
  change t / (t+1) < (t^2-1) / t^2
  apply (div_lt_div_iff₀ (by linarith : (0:ℝ) < t+1) (sq_pos_of_pos htpos)).mpr
  nlinarith [sq_nonneg (t-2)]

/-- At the first different index, selecting the factor makes the full product
strictly smaller. This works without assuming that any Fermat number is prime. -/
theorem fermatLimit_lt_of_first_difference {s t : ℕ → Bool} {j : ℕ}
    (hprefix : ∀ i < j, s i = t i) (hs : s j = true) (ht : t j = false) :
    fermatLimit s < fermatLimit t := by
  let P := fermatPartial s j
  have hP : 0 < P := fermatPartial_pos s j
  have heq : fermatPartial t j = P := (fermatPartial_congr hprefix).symm
  have hupper : fermatLimit s ≤ P * fermatFactor j := by
    simpa [fermatPartial_succ, hs, P] using fermatLimit_le_partial s (j+1)
  have hlower : P * (((fermatPower (j+1) : ℝ)-1) / (fermatPower (j+1) : ℝ)) ≤
      fermatLimit t := by
    simpa [fermatPartial_succ, ht, heq] using fermatLimit_relative_lower t (j+1)
  exact hupper.trans_lt ((mul_lt_mul_of_pos_left (fermatFactor_head_lt_tail j) hP).trans_le hlower)

/-- Different selections have different infinite products. -/
theorem fermatLimit_injective : Function.Injective fermatLimit := by
  intro s t hst
  by_contra hne
  have hex : ∃ j, s j ≠ t j := by
    by_contra hh
    apply hne
    funext j
    by_contra h
    exact hh ⟨j, h⟩
  let j := Nat.find hex
  have hdiff : s j ≠ t j := Nat.find_spec hex
  have hprefix : ∀ i < j, s i = t i := by
    intro i hi
    by_contra hh
    have hmin : j ≤ i := Nat.find_min' hex hh
    omega
  cases hs : s j <;> cases ht : t j
  · simp_all
  · have hlt := fermatLimit_lt_of_first_difference (s := t) (t := s)
      (fun i hi => (hprefix i hi).symm) ht hs
    exact hlt.ne hst.symm
  · have hlt := fermatLimit_lt_of_first_difference hprefix hs ht
    exact hlt.ne hst
  · simp_all

/-- Natural numerators and denominators of a finite selected product. -/
def fermatNumerator (s : ℕ → Bool) (j : ℕ) : ℕ :=
  ∏ i ∈ Finset.range j, if s i then fermatPower i else 1

def fermatDenominator (s : ℕ → Bool) (j : ℕ) : ℕ :=
  ∏ i ∈ Finset.range j, if s i then Nat.fermatNumber i else 1

lemma fermatNumerator_pos (s : ℕ → Bool) (j : ℕ) : 0 < fermatNumerator s j := by
  apply Finset.prod_pos
  intro i hi
  split_ifs
  · exact fermatPower_pos_nat i
  · norm_num

lemma fermatDenominator_pos (s : ℕ → Bool) (j : ℕ) : 0 < fermatDenominator s j := by
  apply Finset.prod_pos
  intro i hi
  split_ifs
  · have := Nat.two_lt_fermatNumber i
    omega
  · norm_num

lemma fermatPartial_eq_num_div_den (s : ℕ → Bool) (j : ℕ) :
    fermatPartial s j = (fermatNumerator s j : ℝ) / (fermatDenominator s j : ℝ) := by
  dsimp only [fermatPartial, fermatNumerator, fermatDenominator]
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  cases h : s i <;> simp [h, fermatFactor]

lemma fermatDenominator_complement_balance (s : ℕ → Bool) (j : ℕ) :
    fermatDenominator s j * fermatDenominator (fun i => !(s i)) j + 1 = fermatPower j := by
  have hprod : fermatDenominator s j * fermatDenominator (fun i => !(s i)) j =
      ∏ i ∈ Finset.range j, Nat.fermatNumber i := by
    simp only [fermatDenominator, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : s i = true
    · simp [h]
    · have hf := Bool.eq_false_of_not_eq_true h
      simp [hf]
  rw [hprod, Nat.prod_fermatNumber]
  simp only [fermatPower, Nat.fermatNumber]
  have hp := Nat.two_pow_pos (2^j)
  omega

lemma fermatPartial_complement_mul (s : ℕ → Bool) (j : ℕ) :
    fermatPartial s j * fermatPartial (fun i => !(s i)) j = fermatFull j := by
  simp only [fermatPartial, fermatFull, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : s i = true
  · simp [h]
  · have hf := Bool.eq_false_of_not_eq_true h
    simp [hf]

/-- A Fermat product and the product of its complement multiply to one half. -/
theorem fermatLimit_complement_mul (s : ℕ → Bool) :
    fermatLimit s * fermatLimit (fun i => !(s i)) = (1/2 : ℝ) := by
  have hfull : Tendsto fermatFull atTop (𝓝 (1/2 : ℝ)) := by
    have h := fermatPartial_tendsto (fun _ => true)
    rw [fermatFull_limit] at h
    have heq : fermatPartial (fun _ => true) = fermatFull := by
      funext j
      simp [fermatPartial, fermatFull]
    rw [heq] at h
    exact h
  have hm := (fermatPartial_tendsto s).mul (fermatPartial_tendsto (fun i => !(s i)))
  have heq : (fun j => fermatPartial s j * fermatPartial (fun i => !(s i)) j) = fermatFull := by
    funext j
    exact fermatPartial_complement_mul s j
  rw [heq] at hm
  exact tendsto_nhds_unique hm hfull

/-- Once the selection is constantly false, the infinite product is the
corresponding finite prefix. -/
theorem fermatLimit_eq_partial_of_eventually_false {s : ℕ → Bool} {J : ℕ}
    (h : ∀ i ≥ J, s i = false) : fermatLimit s = fermatPartial s J := by
  have hp (k : ℕ) (hk : J ≤ k) : fermatPartial s k = fermatPartial s J := by
    let g : ℕ → ℝ := fun i => if s i then fermatFactor i else 1
    have htail : (∏ i ∈ Finset.Ico J k, g i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hiJ := (Finset.mem_Ico.mp hi).1
      simp [g, h i hiJ]
    have hsplit := Finset.prod_range_mul_prod_Ico g hk
    change fermatPartial s J * (∏ i ∈ Finset.Ico J k, g i) = fermatPartial s k at hsplit
    rw [htail, mul_one] at hsplit
    exact hsplit.symm
  have hev : (fun _ : ℕ => fermatPartial s J) =ᶠ[atTop] fermatPartial s := by
    apply (eventually_ge_atTop J).mono
    intro k hk
    exact (hp k hk).symm
  have hc : Tendsto (fermatPartial s) atTop (𝓝 (fermatPartial s J)) :=
    Filter.Tendsto.congr' hev tendsto_const_nhds
  exact tendsto_nhds_unique (fermatPartial_tendsto s) hc

/-- A finite-support Fermat product is a rational real. -/
theorem fermatLimit_rational_of_eventually_false {s : ℕ → Bool} {J : ℕ}
    (h : ∀ i ≥ J, s i = false) : ∃ q : ℚ, (q : ℝ) = fermatLimit s := by
  refine ⟨(fermatNumerator s J : ℚ) / (fermatDenominator s J : ℚ), ?_⟩
  rw [fermatLimit_eq_partial_of_eventually_false h, fermatPartial_eq_num_div_den]
  simp

/-- A cofinite-support Fermat product is rational as well. -/
theorem fermatLimit_rational_of_eventually_true {s : ℕ → Bool} {J : ℕ}
    (h : ∀ i ≥ J, s i = true) : ∃ q : ℚ, (q : ℝ) = fermatLimit s := by
  let t : ℕ → Bool := fun i => !(s i)
  have ht : ∀ i ≥ J, t i = false := by
    intro i hi
    simp [t, h i hi]
  obtain ⟨q, hq⟩ := fermatLimit_rational_of_eventually_false ht
  refine ⟨(1/2 : ℚ) / q, ?_⟩
  have hp : 0 < fermatLimit t := fermatLimit_pos t
  have heq : fermatLimit s * fermatLimit t = (1/2 : ℝ) := fermatLimit_complement_mul s
  have hform : fermatLimit s = (1/2 : ℝ) / fermatLimit t := by
    apply (eq_div_iff (ne_of_gt hp)).mpr
    exact heq
  rw [hform, ← hq]
  simp

/-- Retain only indices at or above a cutoff. -/
def fermatTail (s : ℕ → Bool) (J : ℕ) : ℕ → Bool :=
  fun i => if i < J then false else s i

lemma fermatPartial_tail_prefix_one (s : ℕ → Bool) (J : ℕ) :
    fermatPartial (fermatTail s J) J = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  simp [fermatTail, Finset.mem_range.mp hi]

lemma fermatPartial_tail_split (s : ℕ → Bool) {J k : ℕ} (hJk : J ≤ k) :
    fermatPartial s J * fermatPartial (fermatTail s J) k = fermatPartial s k := by
  let g : ℕ → ℝ := fun i => if s i then fermatFactor i else 1
  let gtail : ℕ → ℝ := fun i => if fermatTail s J i then fermatFactor i else 1
  have heqtail : (∏ i ∈ Finset.Ico J k, gtail i) = ∏ i ∈ Finset.Ico J k, g i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [gtail, g, fermatTail, (Finset.mem_Ico.mp hi).1]
  have hsplit := Finset.prod_range_mul_prod_Ico g hJk
  change fermatPartial s J * (∏ i ∈ Finset.Ico J k, g i) = fermatPartial s k at hsplit
  have htsplit := Finset.prod_range_mul_prod_Ico gtail hJk
  change fermatPartial (fermatTail s J) J * (∏ i ∈ Finset.Ico J k, gtail i) =
    fermatPartial (fermatTail s J) k at htsplit
  rw [fermatPartial_tail_prefix_one, one_mul, heqtail] at htsplit
  rw [← htsplit]
  exact hsplit

/-- Exact prefix-times-tail factorization for the infinite product. -/
theorem fermatLimit_tail_split (s : ℕ → Bool) (J : ℕ) :
    fermatPartial s J * fermatLimit (fermatTail s J) = fermatLimit s := by
  have hc : Tendsto (fun k => fermatPartial s J * fermatPartial (fermatTail s J) k)
      atTop (𝓝 (fermatPartial s J * fermatLimit (fermatTail s J))) :=
    tendsto_const_nhds.mul (fermatPartial_tendsto (fermatTail s J))
  have hevent : (fun k => fermatPartial s J * fermatPartial (fermatTail s J) k) =ᶠ[atTop]
      fermatPartial s := by
    apply (eventually_ge_atTop J).mono
    intro k hk
    exact fermatPartial_tail_split s hk
  exact tendsto_nhds_unique (Filter.Tendsto.congr' hevent hc) (fermatPartial_tendsto s)

/-- Two signed tails are unequal to the prefix ratio as soon as their selections
differ at or beyond the cutoff. -/
theorem fermatLimit_div_ne_partial_div {s t : ℕ → Bool} {J : ℕ}
    (h : ∃ i, J ≤ i ∧ s i ≠ t i) :
    fermatLimit s / fermatLimit t ≠ fermatPartial s J / fermatPartial t J := by
  intro heq
  have htp := fermatLimit_pos t
  have htjp := fermatPartial_pos t J
  have hsp := fermatPartial_pos s J
  have hcross : fermatLimit s * fermatPartial t J =
      fermatPartial s J * fermatLimit t :=
    (div_eq_div_iff (ne_of_gt htp) (ne_of_gt htjp)).mp heq
  rw [← fermatLimit_tail_split s J, ← fermatLimit_tail_split t J] at hcross
  have hc : (fermatPartial s J * fermatPartial t J) * fermatLimit (fermatTail s J) =
      (fermatPartial s J * fermatPartial t J) * fermatLimit (fermatTail t J) := by
    nlinarith [hcross]
  have htails : fermatLimit (fermatTail s J) = fermatLimit (fermatTail t J) :=
    mul_left_cancel₀ (mul_ne_zero (ne_of_gt hsp) (ne_of_gt htjp)) hc
  have hfun : fermatTail s J = fermatTail t J := fermatLimit_injective htails
  obtain ⟨i, hi, hne⟩ := h
  have he := congrFun hfun i
  simp [fermatTail, not_lt.mpr hi] at he
  exact hne he

/-- The third Boolean sequence records the zero coefficients of a signed
Fermat product. -/
def fermatZeros (s t : ℕ → Bool) : ℕ → Bool := fun i => !(s i || t i)

/-- For disjoint selections, the positive, negative, and zero supports partition
the full Fermat product. -/
theorem fermatLimit_signed_partition (s t : ℕ → Bool)
    (hdis : ∀ i, s i = true → t i = false) :
    fermatLimit s * fermatLimit t * fermatLimit (fermatZeros s t) = (1/2 : ℝ) := by
  have hprod (j : ℕ) : fermatPartial s j * fermatPartial t j *
      fermatPartial (fermatZeros s t) j = fermatFull j := by
    simp only [fermatPartial, fermatFull, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases hs : s i = true
    · have ht := hdis i hs
      simp [hs, ht, fermatZeros]
    · have hs' := Bool.eq_false_of_not_eq_true hs
      by_cases ht : t i = true
      · simp [hs', ht, fermatZeros]
      · have ht' := Bool.eq_false_of_not_eq_true ht
        simp [hs', ht', fermatZeros]
  have hm := ((fermatPartial_tendsto s).mul (fermatPartial_tendsto t)).mul
    (fermatPartial_tendsto (fermatZeros s t))
  have heq : (fun j => fermatPartial s j * fermatPartial t j *
      fermatPartial (fermatZeros s t) j) = fermatFull := funext hprod
  rw [heq] at hm
  have hf : Tendsto fermatFull atTop (𝓝 (1/2 : ℝ)) := by
    have h := fermatPartial_tendsto (fun _ => true)
    rw [fermatFull_limit] at h
    have he : fermatPartial (fun _ => true) = fermatFull := by
      funext j
      simp [fermatPartial, fermatFull]
    rw [he] at h
    exact h
  exact tendsto_nhds_unique hm hf

end Erdos1003.Spectral
