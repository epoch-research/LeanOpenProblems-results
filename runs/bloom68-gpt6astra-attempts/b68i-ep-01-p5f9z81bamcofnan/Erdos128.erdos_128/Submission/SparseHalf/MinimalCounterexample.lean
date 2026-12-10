import Submission.SparseHalf.AnalyticReduction

/-!
# Minimum-support counterexamples and justified recursion

All capacities live on one fixed finite graph. Minimizing their positive
support avoids any need to identify different vertex types or to count
artificial twins as induction vertices. This file proves reductions only;
it does not assert the impossibility of a minimum-support counterexample.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SparseHalf
open Finset SparseHalfLocal
variable {V : Type*} [Fintype V]

noncomputable def positiveSupport (w : V → ℝ) : Finset V := by
  classical
  exact univ.filter (fun v ↦ 0 < w v)

/-- Strict failure of the weighted sparse-half conclusion at a normalized capacity. -/
def Counterweight (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ mass w = 1 ∧
    ∀ x : V → ℝ, Half w x → 1/50 < energy G x

/-- Minimality is over all real capacities on the fixed original graph. -/
def MinimumSupportCounterweight (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  Counterweight G w ∧ ∀ u : V → ℝ, Counterweight G u →
    (positiveSupport w).card ≤ (positiveSupport u).card

/-- A finite counterexample supplies a minimum-support weighted counterexample. -/
theorem dense_halves_minimum_support (G : SimpleGraph V) (hdense : DenseHalves G) :
    ∃ w : V → ℝ, MinimumSupportCounterweight G w := by
  classical
  have hn := card_pos_of_dense_halves G hdense
  have hnR : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  let w₀ := fun _ : V ↦ 1/(Fintype.card V : ℝ)
  have hw₀ : Counterweight G w₀ :=
    ⟨fun _ ↦ div_nonneg (by norm_num) hnR.le, uniform_mass hn,
      fun x hx ↦ uniform_half_dense G hdense x hx⟩
  have hex : ∃ k : ℕ, ∃ w : V → ℝ, Counterweight G w ∧
      (positiveSupport w).card = k := ⟨_, w₀, hw₀, rfl⟩
  obtain ⟨w, hw, hcard⟩ := Nat.find_spec hex
  refine ⟨w, hw, ?_⟩
  intro u hu
  rw [hcard]
  exact Nat.find_min' hex ⟨u, hu, rfl⟩

/-- A smaller positive support satisfies the scaled sparse-half conclusion.
This proves the induction premise, rather than assuming an arbitrary child
half to be sparse. -/
theorem sparse_child_of_minimum_support (G : SimpleGraph V) (w v : V → ℝ)
    (hmin : MinimumSupportCounterweight G w)
    (hv : ∀ a, 0 ≤ v a) (hm : 0 < mass v)
    (hcard : (positiveSupport v).card < (positiveSupport w).card) :
    ∃ y : V → ℝ, (∀ a, 0 ≤ y a ∧ y a ≤ v a) ∧
      mass y = mass v/2 ∧ energy G y ≤ (mass v)^2/50 := by
  classical
  let u := fun a ↦ v a / mass v
  have hu : ∀ a, 0 ≤ u a := fun a ↦ div_nonneg (hv a) hm.le
  have hum : mass u = 1 := by
    dsimp [u]
    rw [show (fun a ↦ v a / mass v) = (fun a ↦ (1/mass v)*v a) by ext a; ring,
      mass_smul]
    exact one_div_mul_cancel (ne_of_gt hm)
  have hsupport : positiveSupport u = positiveSupport v := by
    ext a
    simp only [positiveSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    exact div_pos_iff_of_pos_right hm
  have hgood : ∃ x : V → ℝ, Half u x ∧ energy G x ≤ 1/50 := by
    by_contra hn
    push Not at hn
    have hc : Counterweight G u := ⟨hu, hum, hn⟩
    have hh := hmin.2 u hc
    rw [hsupport] at hh
    omega
  obtain ⟨x, hx, he⟩ := hgood
  let y := fun a ↦ mass v * x a
  refine ⟨y, ?_, ?_, ?_⟩
  · intro a
    refine ⟨mul_nonneg hm.le (hx.1 a).1, ?_⟩
    have hh := mul_le_mul_of_nonneg_left (hx.1 a).2 hm.le
    have hc : mass v * u a = v a := by dsimp [u]; field_simp
    change mass v*x a ≤ v a
    rwa [hc] at hh
  · dsimp [y]
    rw [mass_smul]
    have hxm : mass x = 1/2 := hx.2
    rw [hxm]
    ring
  · dsimp [y]
    rw [energy_smul]
    have hh := mul_le_mul_of_nonneg_left he (sq_nonneg (mass v))
    nlinarith

/-- Every subcapacity of an extreme positive-energy residual has strictly smaller
positive support than the original capacity. -/
theorem residual_support_strict (G : SimpleGraph V) (w s v : V → ℝ)
    (hs : ∀ a, 0 ≤ s a ∧ s a ≤ w a)
    (hf : (fractional w s).card ≤ 1) (he : 0 < energy G s)
    (hv : ∀ a, 0 ≤ v a ∧ v a ≤ w a-s a) :
    (positiveSupport v).card < (positiveSupport w).card := by
  classical
  have hsub : positiveSupport v ⊆ positiveSupport w := by
    intro a ha
    simp only [positiveSupport, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    linarith [(hv a).2, (hs a).1]
  obtain ⟨a, ha, hsa⟩ := extreme_positive_saturates G w s hs hf he
  have hva : v a = 0 := by have hh := (hv a).2; rw [hsa] at hh; linarith [(hv a).1]
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset hsub).mpr
  exact ⟨a, by simp [positiveSupport, ha], by simp [positiveSupport, hva]⟩

/-- Scaled half property, without a total-mass-one restriction. -/
def HasSparseScaledHalf (G : SimpleGraph V) (v : V → ℝ) : Prop :=
  ∃ y : V → ℝ, (∀ a, 0 ≤ y a ∧ y a ≤ v a) ∧
    mass y = mass v/2 ∧ energy G y ≤ (mass v)^2/50

/-- The full child-half property follows from minimum support for every blue
subcapacity, including mass zero. No inductive child hypothesis remains. -/
theorem minimum_support_residuals_sparse (G : SimpleGraph V) (w : V → ℝ)
    (hmin : MinimumSupportCounterweight G w) :
    ∃ s : V → ℝ, IsMinimumHalf G w s ∧ (fractional w s).card ≤ 1 ∧
      1/50 < energy G s ∧
      ∀ v : V → ℝ, (∀ a, 0 ≤ v a ∧ v a ≤ w a-s a) → HasSparseScaledHalf G v := by
  obtain ⟨s, hs, hf⟩ := exists_extreme_minimum_half G w hmin.1.1 hmin.1.2.1
  have he := hmin.1.2.2 s hs.1
  refine ⟨s, hs, hf, he, ?_⟩
  intro v hv
  by_cases hm : 0 < mass v
  · exact sparse_child_of_minimum_support G w v hmin (fun a ↦ (hv a).1) hm
      (residual_support_strict G w s v hs.1.1 hf (by linarith) hv)
  · have hzero : mass v = 0 := le_antisymm (le_of_not_gt hm)
      (mass_nonneg (fun a ↦ (hv a).1))
    refine ⟨fun _ ↦ 0, (fun a ↦ ⟨le_rfl, (hv a).1⟩), ?_, ?_⟩
    · rw [hzero]; simp [mass]
    · simp [energy, bilin, hzero]

/-- Minimum support also justifies recursive bin packing for every independent
removal and every residual low-cost blue capacity. -/
theorem minimum_support_recursive_obstruction (G : SimpleGraph V) (w : V → ℝ)
    (hmin : MinimumSupportCounterweight G w) :
    ∃ s : V → ℝ, IsMinimumHalf G w s ∧ 1/50 < energy G s ∧
      ∀ (x v : V → ℝ),
        (∀ a, 0 ≤ x a ∧ x a ≤ s a) → energy G x = 0 →
        (∀ a, 0 ≤ v a ∧ v a ≤ w a-s a) → 0 < mass x →
        ∀ τ η : ℝ, η+(2:ℝ)/25*mass x < τ →
          τ*mass x ≤ bilin G s x →
          (∀ a, v a ≠ 0 → degree G (fun b ↦ s b-x b) a ≤ η) →
          mass v < 2*mass x := by
  obtain ⟨s, hs, _, he, hchildren⟩ := minimum_support_residuals_sparse G w hmin
  refine ⟨s, hs, he, ?_⟩
  intro x v hx hex hv ht τ η hgap hP hdeg
  exact recursive_bin_mass_lt G w s x v hs hx hex hv ht τ η hgap hP hdeg
    (hchildren v hv)

/-- An original triangle-free counterexample supplies the minimum-support
configuration, all its sparse residual children, and the strict independence cap. -/
theorem dense_halves_minimal_configuration (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hdense : DenseHalves G) :
    ∃ w s : V → ℝ, MinimumSupportCounterweight G w ∧ IsMinimumHalf G w s ∧
      (fractional w s).card ≤ 1 ∧ 1/50 < energy G s ∧
      (∀ I : Finset V, G.IsIndepSet (I : Set V) → mass (restrict w I) < 2/5) ∧
      (∀ v : V → ℝ, (∀ a, 0 ≤ v a ∧ v a ≤ w a-s a) → HasSparseScaledHalf G v) := by
  obtain ⟨w, hw⟩ := dense_halves_minimum_support G hdense
  obtain ⟨s, hs, hf, he, hchildren⟩ := minimum_support_residuals_sparse G w hw
  refine ⟨w, s, hw, hs, hf, he, ?_, hchildren⟩
  intro I hI
  by_contra hn
  have hi : (2:ℝ)/5 ≤ mass (restrict w I) := le_of_not_gt hn
  obtain ⟨x, hx, hxe⟩ := weighted_two_fifths G hG w hw.1.1 hw.1.2.1 ⟨I,hI,hi⟩
  exact (hw.1.2.2 x hx).not_ge hxe

/-- Two proper-support pieces of a minimum-support counterweight cannot have
an arbitrarily small cross term. This is a necessary condition, not a
contradiction for arbitrary triangle-free graphs. -/
theorem minimum_support_cut_bound (G : SimpleGraph V) (w a b : V → ℝ)
    (hmin : MinimumSupportCounterweight G w)
    (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (hsum : ∀ v, a v + b v = w v)
    (hpa : 0 < mass a) (hpb : 0 < mass b)
    (hca : (positiveSupport a).card < (positiveSupport w).card)
    (hcb : (positiveSupport b).card < (positiveSupport w).card) :
    mass a * mass b / 25 < bilin G a b := by
  obtain ⟨x, hx, hxm, hxe⟩ := sparse_child_of_minimum_support G w a hmin ha hpa hca
  obtain ⟨y, hy, hym, hye⟩ := sparse_child_of_minimum_support G w b hmin hb hpb hcb
  have hm : mass a + mass b = 1 := by
    rw [← mass_add, show (fun v ↦ a v + b v) = w from funext hsum]
    exact hmin.1.2.1
  have hh : Half w (fun v ↦ x v + y v) := by
    constructor
    · intro v
      exact ⟨add_nonneg (hx v).1 (hy v).1, by linarith [(hx v).2, (hy v).2, hsum v]⟩
    · change mass (fun v ↦ x v + y v) = 1/2
      rw [mass_add, hxm, hym]
      linarith
  have hd := hmin.1.2.2 _ hh
  rw [energy_add] at hd
  have hcross := bilin_mono G (fun v ↦ (hx v).1) (fun v ↦ (hy v).1)
    (fun v ↦ (hx v).2) (fun v ↦ (hy v).2)
  nlinarith [sq_nonneg (mass a + mass b - 1)]

/-- Filling an independent piece completely, then scaling a sparse child half,
gives a stronger necessary cross-term bound. -/
theorem minimum_support_independent_cut_bound (G : SimpleGraph V) (w a b : V → ℝ)
    (hmin : MinimumSupportCounterweight G w)
    (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (hsum : ∀ v, a v + b v = w v)
    (hea : energy G a = 0) (hpa : 0 < mass a) (hhalf : mass a < 1/2)
    (hcb : (positiveSupport b).card < (positiveSupport w).card) :
    4 * mass a * (1-mass a)^2 < 50 * (1-2*mass a) * bilin G a b := by
  have hm : mass a + mass b = 1 := by
    rw [← mass_add, show (fun v ↦ a v + b v) = w from funext hsum]
    exact hmin.1.2.1
  have hpb : 0 < mass b := by linarith
  obtain ⟨y, hy, hym, hye⟩ := sparse_child_of_minimum_support G w b hmin hb hpb hcb
  let t := (1-2*mass a) / mass b
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hpb.le
  have ht1 : t ≤ 1 := (div_le_one hpb).mpr (by linarith)
  have htm : t * mass b = 1-2*mass a := div_mul_cancel₀ _ hpb.ne'
  have hh : Half w (fun v ↦ a v + t*y v) := by
    constructor
    · intro v
      have hty : t*y v ≤ b v := by nlinarith [(hy v).1, (hy v).2]
      exact ⟨add_nonneg (ha v) (mul_nonneg ht0 (hy v).1), by linarith [hsum v]⟩
    · change mass (fun v ↦ a v + t*y v) = 1/2
      rw [mass_add, mass_smul, hym]
      nlinarith [htm]
  have hd := hmin.1.2.2 _ hh
  rw [energy_add, hea, energy_smul, bilin_smul_right] at hd
  have hcross : bilin G a y ≤ bilin G a b :=
    bilin_mono G ha (fun v ↦ (hy v).1) (fun _ ↦ le_rfl) (fun v ↦ (hy v).2)
  have he := mul_le_mul_of_nonneg_left hye (sq_nonneg t)
  have hc := mul_le_mul_of_nonneg_left hcross ht0
  have hsq : t^2 * (mass b)^2 = (1-2*mass a)^2 := by
    calc
      _ = (t*mass b)^2 := by ring
      _ = _ := by rw [htm]
  have hbound : (1:ℝ)/50 < (1-2*mass a)^2/50 + t*bilin G a b := by
    nlinarith [he, hc]
  have hscaled := mul_lt_mul_of_pos_right hbound hpb
  have hidentity : ((1-2*mass a)^2/50 + t*bilin G a b)*mass b =
      (1-2*mass a)^2*mass b/50 + (1-2*mass a)*bilin G a b := by
    calc
      _ = (1-2*mass a)^2*mass b/50 + (t*mass b)*bilin G a b := by ring
      _ = _ := by rw [htm]
  rw [hidentity, show mass b = 1-mass a by linarith] at hscaled
  nlinarith

/-- Pull a half back after moving all capacity at u to v. The degree condition
is evaluated at the actual half being pulled back; it is not a condition on
unweighted degrees or on the original capacity. -/
theorem merge_half_pullback (G : SimpleGraph V) (w y : V → ℝ) (u v : V)
    (hne : u ≠ v) (hw : ∀ z, 0 ≤ w z)
    (hy : Half (fun z ↦ w z + w u*(unit v z-unit u z)) y)
    (hcost : degree G y u ≤ degree G y v) :
    ∃ x : V → ℝ, Half w x ∧ energy G x ≤ energy G y := by
  classical
  have hyu : y u = 0 := by
    have hh := (hy.1 u).2
    simp [unit, hne] at hh
    exact le_antisymm hh (hy.1 u).1
  have hyv : y v ≤ w v+w u := by
    simpa [unit, hne.symm] using (hy.1 v).2
  let t := max 0 (y v-w v)
  have ht0 : 0 ≤ t := le_max_left _ _
  have htu : t ≤ w u := max_le (hw u) (by linarith)
  have htv : t ≤ y v := max_le (hy.1 v).1 (sub_le_self _ (hw v))
  have htlo : y v-w v ≤ t := le_max_right _ _
  let x := fun z ↦ y z + t*(unit u z-unit v z)
  have hxu : x u = t := by simp [x, unit, hne, hyu]
  have hxv : x v = y v-t := by simp [x, unit, hne.symm]; ring
  have hx : Half w x := by
    constructor
    · intro z
      by_cases hzu : z = u
      · subst z
        rw [hxu]
        exact ⟨ht0, htu⟩
      by_cases hzv : z = v
      · subst z
        rw [hxv]
        constructor <;> linarith
      have hyz : y z ≤ w z := by simpa [unit, hzu, hzv] using (hy.1 z).2
      simpa [x, unit, hzu, hzv] using And.intro (hy.1 z).1 hyz
    · change mass x = 1/2
      dsimp [x]
      rw [mass_add, mass_smul, mass_sub, mass_unit, mass_unit]
      have hym : mass y = 1/2 := hy.2
      rw [hym]
      ring
  refine ⟨x, hx, ?_⟩
  have hbilin : bilin G y (fun z ↦ unit u z-unit v z) = degree G y u-degree G y v := by
    rw [bilin_symm, bilin_sub_left, bilin_symm G (unit u), bilin_symm G (unit v),
      bilin_unit_right, bilin_unit_right]
  change energy G (fun z ↦ y z+t*(unit u z-unit v z)) ≤ energy G y
  rw [line_energy, exchange_energy, hbilin]
  have hlin := mul_nonpos_of_nonneg_of_nonpos ht0 (sub_nonpos.mpr hcost)
  have hquad := mul_nonneg (sq_nonneg t) (coeff_nonneg G u v)
  nlinarith

/-- On the positive support of a minimum counterweight, no vertex neighborhood
is contained in that of another positive vertex. Otherwise merge the first
capacity into the second and pull a sparse child half back. -/
theorem minimum_support_exclusive_neighbor (G : SimpleGraph V) (w : V → ℝ)
    (hmin : MinimumSupportCounterweight G w) (u v : V)
    (hu : 0 < w u) (hv : 0 < w v) (hne : u ≠ v) :
    ∃ z : V, 0 < w z ∧ G.Adj u z ∧ ¬ G.Adj v z := by
  classical
  by_contra! hdom
  let m := fun z ↦ w z+w u*(unit v z-unit u z)
  have hmu : m u = 0 := by simp [m, unit, hne]
  have hmv : m v = w v+w u := by simp [m, unit, hne.symm]
  have hmz (z : V) (hzu : z ≠ u) (hzv : z ≠ v) : m z = w z := by
    simp [m, unit, hzu, hzv]
  have hm0 : ∀ z, 0 ≤ m z := by
    intro z
    by_cases hzu : z = u
    · subst z; rw [hmu]
    by_cases hzv : z = v
    · subst z; rw [hmv]; positivity
    rw [hmz z hzu hzv]
    exact hmin.1.1 z
  have hmm : mass m = 1 := by
    dsimp [m]
    rw [mass_add, mass_smul, mass_sub, mass_unit, mass_unit, hmin.1.2.1]
    ring
  have hsupport : ∀ z, 0 < m z → 0 < w z := by
    intro z hz
    by_cases hzu : z = u
    · subst z; rw [hmu] at hz; linarith
    by_cases hzv : z = v
    · subst z; exact hv
    rwa [hmz z hzu hzv] at hz
  have hcard : (positiveSupport m).card < (positiveSupport w).card := by
    have hsub : positiveSupport m ⊆ positiveSupport w := by
      intro z hz
      simp only [positiveSupport, mem_filter, mem_univ, true_and] at hz ⊢
      exact hsupport z hz
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset hsub).mpr
    exact ⟨u, by simp [positiveSupport, hu], by simp [positiveSupport, hmu]⟩
  obtain ⟨y, hy, hym, hye⟩ := sparse_child_of_minimum_support G w m hmin hm0
    (by rw [hmm]; norm_num) hcard
  have hhalf : Half m y := by
    refine ⟨hy, ?_⟩
    change mass y = 1/2
    rwa [hmm] at hym
  have hcost : degree G y u ≤ degree G y v := by
    apply sum_le_sum
    intro z _
    by_cases hyz : y z = 0
    · simp [hyz]
    have hypos : 0 < y z := lt_of_le_of_ne (hy z).1 (Ne.symm hyz)
    have hwpos := hsupport z (hypos.trans_le (hy z).2)
    by_cases huz : G.Adj u z
    · have hvz := hdom z hwpos huz
      simp [coeff, huz, hvz]
    · simp only [coeff, huz, ↓reduceIte, zero_mul]
      split_ifs <;> simp [le_of_lt hypos]
  obtain ⟨x, hx, hxe⟩ := merge_half_pullback G w y u v hne hmin.1.1 hhalf hcost
  have hd := hmin.1.2.2 x hx
  rw [hmm] at hye
  norm_num at hye
  linarith

lemma bilin_sub_right (G : SimpleGraph V) (x y z : V → ℝ) :
    bilin G x (fun v ↦ y v-z v) = bilin G x y-bilin G x z := by
  rw [bilin_symm, bilin_sub_left, bilin_symm G y, bilin_symm G z]

/-- Exact sum over the four choices of a child half or its complement.
No assertion that the complement is sparse is used. -/
theorem four_completion_energy (G : SimpleGraph V) (a b x y : V → ℝ) :
    energy G (fun v ↦ x v+y v) +
      energy G (fun v ↦ x v+(b v-y v)) +
      energy G (fun v ↦ (a v-x v)+y v) +
      energy G (fun v ↦ (a v-x v)+(b v-y v)) =
    4*energy G x+4*energy G y+2*energy G a+2*energy G b-
      2*bilin G a x-2*bilin G b y+bilin G a b := by
  simp only [energy_add, energy_sub, bilin_sub_left, bilin_sub_right]
  ring

/-- Complement-aware recursive cut obstruction. The degree-imbalance penalties
da and db must bound the displayed linear deficits for all child halves;
they cannot simply be dropped for nonregular pieces. -/
theorem minimum_support_corrected_cut (G : SimpleGraph V) (w a b : V → ℝ)
    (hmin : MinimumSupportCounterweight G w)
    (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (hsum : ∀ v, a v+b v = w v)
    (hpa : 0 < mass a) (hpb : 0 < mass b)
    (hca : (positiveSupport a).card < (positiveSupport w).card)
    (hcb : (positiveSupport b).card < (positiveSupport w).card)
    (da db : ℝ)
    (hda : ∀ x : V → ℝ, (∀ v, 0 ≤ x v ∧ x v ≤ a v) →
      mass x = mass a/2 → energy G a-da ≤ bilin G a x)
    (hdb : ∀ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ b v) →
      mass y = mass b/2 → energy G b-db ≤ bilin G b y) :
    (4:ℝ)/25*mass a*mass b < bilin G a b+2*da+2*db := by
  obtain ⟨x, hx, hxm, hxe⟩ := sparse_child_of_minimum_support G w a hmin ha hpa hca
  obtain ⟨y, hy, hym, hye⟩ := sparse_child_of_minimum_support G w b hmin hb hpb hcb
  have hm : mass a+mass b = 1 := by
    rw [← mass_add, show (fun v ↦ a v+b v) = w from funext hsum]
    exact hmin.1.2.1
  have habox : ∀ v, 0 ≤ a v-x v ∧ a v-x v ≤ a v := by
    intro v; constructor <;> linarith [(hx v).1, (hx v).2]
  have hbbox : ∀ v, 0 ≤ b v-y v ∧ b v-y v ≤ b v := by
    intro v; constructor <;> linarith [(hy v).1, (hy v).2]
  have ham : mass (fun v ↦ a v-x v) = mass a/2 := by rw [mass_sub, hxm]; ring
  have hbm : mass (fun v ↦ b v-y v) = mass b/2 := by rw [mass_sub, hym]; ring
  have hf (r t : V → ℝ) (hr : ∀ v, 0 ≤ r v ∧ r v ≤ a v)
      (ht : ∀ v, 0 ≤ t v ∧ t v ≤ b v)
      (hrm : mass r = mass a/2) (htm : mass t = mass b/2) :
      Half w (fun v ↦ r v+t v) := by
    constructor
    · intro v
      exact ⟨add_nonneg (hr v).1 (ht v).1, by linarith [(hr v).2, (ht v).2, hsum v]⟩
    · change mass (fun v ↦ r v+t v) = 1/2
      rw [mass_add, hrm, htm]
      linarith
  have h1 := hmin.1.2.2 _ (hf x y hx hy hxm hym)
  have h2 := hmin.1.2.2 _ (hf x (fun v ↦ b v-y v) hx hbbox hxm hbm)
  have h3 := hmin.1.2.2 _ (hf (fun v ↦ a v-x v) y habox hy ham hym)
  have h4 := hmin.1.2.2 _ (hf (fun v ↦ a v-x v) (fun v ↦ b v-y v) habox hbbox ham hbm)
  have he := four_completion_energy G a b x y
  have hdx := hda x hx hxm
  have hdy := hdb y hy hym
  nlinarith [sq_nonneg (mass a+mass b-1)]

end SparseHalf
