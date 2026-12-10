import Mathlib

/-!
# A finite fair coarse table

The local lemma below uses sums of *individual* event probabilities around each
address. Thus a word with many repeated addresses need not be paid for at all
the addresses of the table. The tail bound treats each address as a single
independent bit, weighted by its number of occurrences in the word.
-/
namespace SC138

open Finset MeasureTheory ProbabilityTheory

/-- Both bits occupy at least an eighth of the positions (integer formulation). -/
def robust (k : ℕ) {ι : Type*} (G : ι → Bool) (w : Fin k → ι) : Prop :=
  ∀ b : Bool, k ≤ 8 * (univ.filter fun t => G (w t) = b).card

section Local

private def avoiding {Ω ε : Type*} (bad : ε → Set Ω) (S : Finset ε) : Set Ω :=
  {g | ∀ e ∈ S, g ∉ bad e}

private lemma avoiding_anti {Ω ε : Type*} (bad : ε → Set Ω) {T S : Finset ε} (h : T ⊆ S) :
    avoiding bad S ⊆ avoiding bad T := fun _ hg b hb => hg b (h hb)

/-- Charge a failure to extend avoidance from `T` to `S` to a test in `S \\ T`. -/
private lemma avoid_cover {Ω ε : Type*} [MeasurableSpace Ω] [DecidableEq ε]
    (μ : Measure Ω) [IsFiniteMeasure μ] (bad : ε → Set Ω) (S T : Finset ε) :
    μ.real (avoiding bad T) ≤ μ.real (avoiding bad S) +
      ∑ b ∈ S \ T, μ.real (bad b ∩ avoiding bad T) := by
  classical
  have h : avoiding bad T ⊆ avoiding bad S ∪ ⋃ b ∈ S \ T, (bad b ∩ avoiding bad T) := by
    intro g hg
    by_cases hs : g ∈ avoiding bad S
    · exact Or.inl hs
    simp only [avoiding, Set.mem_ofPred_eq, not_forall, not_not] at hs
    obtain ⟨b,hb,hg'⟩ := hs
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨b,mem_sdiff.mpr ⟨hb,fun hT => hg b hT hg'⟩,hg',hg⟩)
  exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_biUnion_finset_le _ _) _))

private lemma restrict_preimage {ι : Type*} (S : Finset ι) (B : Set (ι → Bool))
    (hB : ∀ g h : ι → Bool, (∀ i ∈ S, g i = h i) → (g ∈ B ↔ h ∈ B)) :
    S.restrict ⁻¹' (S.restrict '' B) = B := by
  ext g
  constructor
  · rintro ⟨h,hh,he⟩
    exact (hB h g (fun i hi => congrFun he ⟨i,hi⟩)).mp hh
  · intro hg; exact ⟨g,hg,rfl⟩

/-- Events read on disjoint address sets are independent, including events
on a whole collection of tests disjoint from the current test. -/
private lemma disjoint_bits {ι : Type*} [Fintype ι]
    (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (S T : Finset ι) (B C : Set (ι → Bool)) (hd : Disjoint S T)
    (hB : ∀ g h : ι → Bool, (∀ i ∈ S, g i = h i) → (g ∈ B ↔ h ∈ B))
    (hC : ∀ g h : ι → Bool, (∀ i ∈ T, g i = h i) → (g ∈ C ↔ h ∈ C)) :
    (Measure.pi ν).real (B ∩ C) = (Measure.pi ν).real B * (Measure.pi ν).real C := by
  classical
  have hi : iIndepFun (fun (i : ι) (g : ι → Bool) => g i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hi' : IndepFun S.restrict T.restrict (Measure.pi ν) :=
    hi.indepFun_finset S T hd (fun i => measurable_pi_apply i)
  have h := hi'.measure_inter_preimage_eq_mul (S.restrict '' B) (T.restrict '' C)
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
  rw [restrict_preimage S B hB, restrict_preimage T C hC] at h
  simp only [Measure.real, h, ENNReal.toReal_mul]

/-- A finite variable local lemma, in an additive neighborhood-budget form.
`p e` bounds the probability that test `e` fails. The coordinate measures can
be biased, even differently at each address. -/
theorem variable_local_lemma {ι ε : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ε]
    (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (E : Finset ε) (D : ε → Finset ι) (bad : ε → Set (ι → Bool)) (p : ε → ℝ)
    (hlocal : ∀ a ∈ E, ∀ g h : ι → Bool, (∀ i ∈ D a, g i = h i) → (g ∈ bad a ↔ h ∈ bad a))
    (hp : ∀ a ∈ E, (Measure.pi ν).real (bad a) ≤ p a)
    (hsmall : ∀ a ∈ E, 2 * p a < 1)
    (hbudget : ∀ a ∈ E, ∑ b ∈ E.filter (fun b => ¬ Disjoint (D a) (D b)), p b ≤ 1/4) :
    ∃ g : ι → Bool, ∀ a ∈ E, g ∉ bad a := by
  classical
  let μ := Measure.pi ν
  have hp0 (a : ε) (ha : a ∈ E) : 0 ≤ p a := measureReal_nonneg.trans (hp a ha)
  have hcond (S : Finset ε) : S ⊆ E → ∀ a ∈ E,
      μ.real (bad a ∩ avoiding bad S) ≤ 2 * p a * μ.real (avoiding bad S) := by
    induction S using Finset.strongInductionOn with | _ S ih =>
    intro hSE a ha
    let T := S.filter (fun b => Disjoint (D a) (D b))
    have hTS : T ⊆ S := filter_subset ..
    have hTE := hTS.trans hSE
    have hd : Disjoint (D a) (T.biUnion D) :=
      (disjoint_biUnion_right ..).mpr (fun _ hb => (mem_filter.mp hb).2)
    have hfactor : μ.real (bad a ∩ avoiding bad T) = μ.real (bad a) * μ.real (avoiding bad T) := by
      apply disjoint_bits ν (D a) (T.biUnion D) _ _ hd (hlocal a ha)
      intro g h he
      have hiff (b : ε) (hb : b ∈ T) := hlocal b (hTE hb) g h
        (fun i hi => he i (mem_biUnion.mpr ⟨b,hb,hi⟩))
      exact ⟨fun hh b hb => mt (hiff b hb).mpr (hh b hb),
        fun hh b hb => mt (hiff b hb).mp (hh b hb)⟩
    have hden : μ.real (avoiding bad T) ≤ 2 * μ.real (avoiding bad S) := by
      by_cases heq : T = S
      · rw [heq]; linarith only [measureReal_nonneg (μ := μ) (s := avoiding bad S)]
      have hproper : T ⊂ S := ssubset_of_subset_of_ne hTS heq
      have hsub : S \ T ⊆ E.filter (fun b => ¬ Disjoint (D a) (D b)) := by
        intro b hb
        obtain ⟨hs,ht⟩ := mem_sdiff.mp hb
        exact mem_filter.mpr ⟨hSE hs, fun hd => ht (mem_filter.mpr ⟨hs,hd⟩)⟩
      have hweight : ∑ b ∈ S \ T, p b ≤ 1/4 :=
        (sum_le_sum_of_subset_of_nonneg hsub (fun b hb _ => hp0 b (mem_filter.mp hb).1)).trans
          (hbudget a ha)
      have hsum : ∑ b ∈ S \ T, μ.real (bad b ∩ avoiding bad T) ≤ μ.real (avoiding bad T) / 2 := calc
        _ ≤ ∑ b ∈ S \ T, 2 * p b * μ.real (avoiding bad T) :=
          sum_le_sum fun b hb => ih T hproper hTE b (hSE (mem_sdiff.mp hb).1)
        _ = 2 * (∑ b ∈ S \ T, p b) * μ.real (avoiding bad T) := by rw [mul_sum, sum_mul]
        _ ≤ 2 * (1/4) * μ.real (avoiding bad T) := by gcongr
        _ = _ := by ring
      linarith only [hsum, avoid_cover μ bad S T]
    calc
      _ ≤ μ.real (bad a ∩ avoiding bad T) :=
        measureReal_mono (Set.inter_subset_inter_right _ (avoiding_anti bad hTS))
      _ = _ := hfactor
      _ ≤ p a * (2 * μ.real (avoiding bad S)) :=
        mul_le_mul (hp a ha) hden measureReal_nonneg (hp0 a ha)
      _ = _ := by ring
  have hpos (S : Finset ε) : S ⊆ E → 0 < μ.real (avoiding bad S) := by
    induction S using Finset.induction_on with
    | empty => simp [avoiding, μ]
    | insert a T ha ih =>
      intro hSE
      have hTE : T ⊆ E := (subset_insert ..).trans hSE
      have haE := hSE (mem_insert_self a T)
      have hrec := avoid_cover μ bad (insert a T) T
      have heq : insert a T \ T = {a} := by ext x; simp [ha]
      rw [heq, sum_singleton] at hrec
      have hlt := mul_lt_mul_of_pos_right (hsmall a haE) (ih hTE)
      linarith only [hrec, hcond T hTE a haE, hlt]
  exact nonempty_of_measureReal_ne_zero (hpos E Subset.rfl).ne'

/-- Per-address version: at most `k` addresses are read by a test, and the sum
of the bad-probability bounds at each address is at most `q`. -/
theorem variable_local_lemma_of_load {ι ε : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ε]
    (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (E : Finset ε) (D : ε → Finset ι) (bad : ε → Set (ι → Bool)) (p : ε → ℝ)
    (hlocal : ∀ a ∈ E, ∀ g h : ι → Bool, (∀ i ∈ D a, g i = h i) → (g ∈ bad a ↔ h ∈ bad a))
    (hp : ∀ a ∈ E, (Measure.pi ν).real (bad a) ≤ p a)
    (k : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (hsize : ∀ a ∈ E, (D a).Nonempty ∧ (D a).card ≤ k)
    (hload : ∀ i, ∑ b ∈ E.filter (fun b => i ∈ D b), p b ≤ q)
    (hbudget : (k : ℝ) * q ≤ 1/4) : ∃ g : ι → Bool, ∀ a ∈ E, g ∉ bad a := by
  classical
  have hp0 (b : ε) (hb : b ∈ E) : 0 ≤ p b := measureReal_nonneg.trans (hp b hb)
  have hN (a : ε) (ha : a ∈ E) : ∑ b ∈ E.filter (fun b => ¬ Disjoint (D a) (D b)), p b ≤ 1/4 := calc
    _ ≤ ∑ i ∈ D a, ∑ b ∈ E.filter (fun b => i ∈ D b), p b := by
      simp_rw [sum_filter]; rw [sum_comm (s := D a) (t := E)]
      apply sum_le_sum; intro b hb
      have hp' (i : ι) : 0 ≤ if i ∈ D b then p b else 0 := by split_ifs <;> first | exact hp0 b hb | exact le_rfl
      by_cases hd : Disjoint (D a) (D b)
      · simpa only [hd, not_true_eq_false, if_false] using sum_nonneg (s := D a) (fun i _ => hp' i)
      obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hd
      simpa only [hd, not_false_eq_true, if_true, hj] using single_le_sum (fun i _ => hp' i) hi
    _ ≤ ∑ _i ∈ D a, q := sum_le_sum (fun i _ => hload i)
    _ = ((D a).card : ℝ) * q := by simp
    _ ≤ (k : ℝ) * q := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsize a ha).2) hq
    _ ≤ _ := hbudget
  apply variable_local_lemma ν E D bad p hlocal hp _ hN
  intro a ha
  obtain ⟨i,hi⟩ := (hsize a ha).1
  have hm : a ∈ E.filter (fun b => ¬ Disjoint (D a) (D b)) :=
    mem_filter.mpr ⟨ha, not_disjoint_iff.mpr ⟨i,hi,hi⟩⟩
  have h := (single_le_sum (fun b hb => hp0 b (mem_filter.mp hb).1) hm).trans (hN a ha)
  linarith

/-- Two test libraries with distinct probability bounds. `J,H` bound the
number from each library reading one coordinate; either bound may of course
be replaced in applications by a bound on the *total* library size. The
libraries need not be disjoint. -/
theorem variable_local_lemma_two_families {ι ε : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ε]
    (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (A B : Finset ε) (D : ε → Finset ι) (bad : ε → Set (ι → Bool))
    {k J H : ℕ} {pA pB : ℝ} (hpA : 0 ≤ pA) (hpB : 0 ≤ pB)
    (hlocal : ∀ a ∈ A ∪ B, ∀ g h : ι → Bool, (∀ i ∈ D a, g i = h i) → (g ∈ bad a ↔ h ∈ bad a))
    (hA : ∀ a ∈ A, (Measure.pi ν).real (bad a) ≤ pA)
    (hB : ∀ a ∈ B, (Measure.pi ν).real (bad a) ≤ pB)
    (hsize : ∀ a ∈ A ∪ B, (D a).Nonempty ∧ (D a).card ≤ k)
    (hJ : ∀ i, (A.filter fun a => i ∈ D a).card ≤ J)
    (hH : ∀ i, (B.filter fun a => i ∈ D a).card ≤ H)
    (hbudget : (k:ℝ) * ((J:ℝ)*pA + (H:ℝ)*pB) ≤ 1/4) :
    ∃ g : ι → Bool, ∀ a ∈ A ∪ B, g ∉ bad a := by
  classical
  let p := fun a => if a ∈ A then pA else pB
  apply variable_local_lemma_of_load ν (A ∪ B) D bad p hlocal _ k _ (by positivity) hsize _ hbudget
  · intro a ha
    by_cases h : a ∈ A
    · simpa only [p, if_pos h] using hA a h
    · simpa only [p, if_neg h] using hB a ((mem_union.mp ha).resolve_left h)
  · intro i
    let T := (A ∪ B).filter (fun a => i ∈ D a)
    have hT₁ : T.filter (· ∈ A) ⊆ A.filter (fun a => i ∈ D a) := by
      intro a ha; obtain ⟨ht,ha⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha,(mem_filter.mp ht).2⟩
    have hT₂ : T.filter (· ∉ A) ⊆ B.filter (fun a => i ∈ D a) := by
      intro a ha; obtain ⟨ht,ha⟩ := mem_filter.mp ha; obtain ⟨hu,hi⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_union.mp hu).resolve_left ha,hi⟩
    change ∑ a ∈ T, (if a ∈ A then pA else pB) ≤ _
    rw [sum_ite]; simp only [sum_const, nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hT₁).trans (hJ i))) hpA)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hT₂).trans (hH i))) hpB)

end Local

section Fair
open scoped NNReal

/-- The fair one-bit law; a table uses its independent product. -/
noncomputable abbrev fairBit : Measure Bool :=
  bernoulliMeasure true false ⟨(1:ℝ)/2, by constructor <;> norm_num⟩

noncomputable abbrev fairTable (ι : Type*) [Fintype ι] : Measure (ι → Bool) :=
  Measure.pi (fun _ : ι => fairBit)

/-- Multiplicity refers to positions, not to distinct members of an image. -/
abbrev wordMultiplicity {ι : Type*} [DecidableEq ι] {k : ℕ} (w : Fin k → ι) (i : ι) : ℕ :=
  (univ.filter fun t => w t = i).card

private def signedBit (b c : Bool) : ℝ := if c = b then -1 else 1

private lemma signed_subG (b : Bool) : HasSubgaussianMGF (signedBit b) 1 fairBit := by
  have hb : ∀ᵐ c ∂fairBit, signedBit b c ∈ Set.Icc (-1:ℝ) 1 := by
    apply ae_of_all; intro c; cases c <;> cases b <;> norm_num [signedBit]
  have hc : ∫ c, signedBit b c ∂fairBit = 0 := by
    rw [integral_bernoulliMeasure]; cases b <;> norm_num [signedBit]
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero Measurable.of_discrete.aemeasurable hb hc
  convert h using 1; norm_num

private lemma signed_mul_subG (b : Bool) (n : ℕ) :
    HasSubgaussianMGF (fun c => (n:ℝ) * signedBit b c) ((n : ℝ≥0)^2) fairBit := by
  have h := (signed_subG b).const_mul (n:ℝ)
  change HasSubgaussianMGF _ (NNReal.mk ((n:ℝ)^2) (sq_nonneg _) * 1) fairBit at h
  have he : NNReal.mk ((n:ℝ)^2) (sq_nonneg _) = (n:ℝ≥0)^2 := NNReal.eq (by simp)
  simpa only [mul_one, he] using h

private lemma sum_wordMultiplicity {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (w : Fin k → ι) (f : ι → ℝ) :
    ∑ i, (wordMultiplicity w i : ℝ) * f i = ∑ t, f (w t) := calc
  _ = ∑ i, ∑ _t ∈ univ.filter (fun t => w t = i), f i := by simp [wordMultiplicity]
  _ = ∑ i, ∑ t ∈ univ.filter (fun t => w t = i), f (w t) := by
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro t ht; rw [(mem_filter.mp ht).2]
  _ = _ := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

private lemma weighted_sign_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (w : Fin k → ι) (g : ι → Bool) (b : Bool) :
    ∑ i, (wordMultiplicity w i : ℝ) * signedBit b (g i) =
      (k:ℝ) - 2 * ((univ.filter (fun t => g (w t) = b)).card : ℝ) := by
  rw [sum_wordMultiplicity w (fun i => signedBit b (g i))]
  have heq (c : Bool) : signedBit b c = 1 - 2 * (if c = b then (1:ℝ) else 0) := by
    by_cases he : c = b <;> norm_num [signedBit, he]
  simp_rw [heq]; rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp

private lemma exponent_bound {s u v : ℝ} (hv : 0 < v) (hl : v*u ≤ 2*s^2) :
    -(s/2)^2 / (2*v) ≤ -u/16 :=
  (div_le_iff₀ (mul_pos (by norm_num) hv)).mpr (by nlinarith only [hl])

private lemma sign_threshold {s n : ℝ} (hn : 0 ≤ n) (h : 8*n < s) : s/2 ≤ s-2*n := by linarith

/-- One-sided, multiplicity-weighted fair-coin bound. A coordinate of
multiplicity `n` contributes one sub-Gaussian of parameter `n²`, not `n`
independent signs. -/
theorem fair_word_bit_tail {ι : Type*} [Fintype ι] [DecidableEq ι] {k U : ℕ}
    (hk : 0 < k) (w : Fin k → ι) (hm : ∀ i, wordMultiplicity w i * U ≤ 2*k) (b : Bool) :
    (fairTable ι).real {g | ¬ k ≤ 8 * (univ.filter fun t => g (w t) = b).card} ≤
      Real.exp (-(U:ℝ)/16) := by
  classical
  let m := wordMultiplicity w
  let V := ∑ i, (m i : ℝ)^2
  let X := fun (i : ι) (g : ι → Bool) => (m i:ℝ) * signedBit b (g i)
  have hmSum : ∑ i, (m i:ℝ) = (k:ℝ) := by simpa [m] using sum_wordMultiplicity w (fun _ => 1)
  have hV : V * (U:ℝ) ≤ 2 * (k:ℝ)^2 := calc
    _ = ∑ i, (m i:ℝ) * ((m i:ℝ) * U) := by
      dsimp only [V]; rw [sum_mul]; apply sum_congr rfl; intro i _; ring
    _ ≤ ∑ i, (m i:ℝ) * (2 * (k:ℝ)) := by
      apply sum_le_sum; intro i _; apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hm i
    _ = _ := by rw [← sum_mul, hmSum]; ring
  let t₀ : Fin k := ⟨0,hk⟩
  have hmpos : 0 < m (w t₀) := card_pos.mpr ⟨t₀,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hVpos : 0 < V := (sq_pos_of_pos (Nat.cast_pos (α := ℝ).mpr hmpos)).trans_le
    (single_le_sum (fun i _ => sq_nonneg (m i:ℝ)) (mem_univ (w t₀)))
  have hi : iIndepFun X (fairTable ι) :=
    iIndepFun_pi (X := fun i c => (m i:ℝ) * signedBit b c) (fun _ => Measurable.of_discrete.aemeasurable)
  have hs (i : ι) : HasSubgaussianMGF (X i) ((m i : ℝ≥0)^2) (fairTable ι) := by
    apply HasSubgaussianMGF.of_map (Y := fun g : ι → Bool => g i) (X := fun c : Bool => (m i:ℝ) * signedBit b c)
      (measurable_pi_apply i).aemeasurable
    rw [(measurePreserving_eval (fun _ : ι => fairBit) i).map_eq]; exact signed_mul_subG b _
  have hcast : (↑(∑ i, (m i:ℝ≥0)^2) : ℝ) = V := by simp only [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_natCast, V]
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := univ) hi (fun i _ => hs i)
    (show 0 ≤ (k:ℝ)/2 by positivity)
  calc
    _ ≤ (fairTable ι).real {g | (k:ℝ)/2 ≤ ∑ i, X i g} := by
      refine measureReal_mono ?_; intro g hg
      have hlt : (8:ℝ) * (univ.filter (fun t => g (w t) = b)).card < (k:ℝ) := by
        exact_mod_cast lt_of_not_ge hg
      change (k:ℝ)/2 ≤ ∑ i, (wordMultiplicity w i:ℝ) * signedBit b (g i)
      rw [weighted_sign_sum]; exact sign_threshold (Nat.cast_nonneg _) hlt
    _ ≤ Real.exp (-((k:ℝ)/2)^2 / (2 * V)) := by rw [← hcast]; exact htail
    _ ≤ _ := Real.exp_le_exp.mpr (exponent_bound hVpos hV)

/-- Two-sided failure probability for a fair table. -/
theorem fair_word_tail {ι : Type*} [Fintype ι] [DecidableEq ι] {k U : ℕ}
    (hk : 0 < k) (w : Fin k → ι) (hm : ∀ i, wordMultiplicity w i * U ≤ 2*k) :
    (fairTable ι).real {g | ¬robust k g w} ≤ 2 * Real.exp (-(U:ℝ)/16) := by
  let F := fun (b : Bool) => {g : ι → Bool | ¬ k ≤ 8 * (univ.filter fun t => g (w t) = b).card}
  have he : {g | ¬ robust k g w} = F false ∪ F true := by
    ext g; simp only [robust, Bool.forall_bool, F, Set.mem_ofPred_eq, Set.mem_union]; tauto
  rw [he, two_mul]; exact (measureReal_union_le _ _).trans
    (add_le_add (fair_word_bit_tail hk w hm false) (fair_word_bit_tail hk w hm true))

/-- Robustness is determined by the bits read at the positions of the word. -/
lemma robust_congr {ι : Type*} {k : ℕ} {g h : ι → Bool} {w : Fin k → ι}
    (he : ∀ t, g (w t) = h (w t)) : robust k g w ↔ robust k h w := by
  unfold robust; simp_rw [he]

/-- Stronger constants and a slightly more general first library: multiplicity
two is already enough for its `exp(-k/16)` bound. -/
theorem fair_coarse_table_strong {ι : Type*} [Fintype ι] [DecidableEq ι] {k U J H : ℕ}
    (A B : Finset (Fin k → ι))
    (hA : ∀ w ∈ A, ∀ i, wordMultiplicity w i ≤ 2)
    (hB : ∀ w ∈ B, ∀ i, wordMultiplicity w i * U ≤ 2*k)
    (hJ : A.card ≤ J) (hH : ∀ i, (B.filter fun w => i ∈ univ.image w).card ≤ H)
    (hbudget : (k:ℝ) * ((J:ℝ)*Real.exp (-(k:ℝ)/16) + (H:ℝ)*Real.exp (-(U:ℝ)/16)) ≤ 1/8) :
    ∃ G : ι → Bool, ∀ w ∈ A ∪ B, robust k G w := by
  classical
  by_cases hk : k = 0
  · subst k; exact ⟨fun _ => false, fun w _ b => Nat.zero_le _⟩
  have hkpos := Nat.pos_of_ne_zero hk
  let D := fun (w : Fin k → ι) => univ.image w
  let bad := fun (w : Fin k → ι) => {g : ι → Bool | ¬robust k g w}
  have hav : ∃ g : ι → Bool, ∀ w ∈ A ∪ B, g ∉ bad w := by
    apply variable_local_lemma_two_families (fun _ : ι => fairBit) A B D bad
      (k := k) (J := J) (H := H) (pA := 2*Real.exp (-(k:ℝ)/16)) (pB := 2*Real.exp (-(U:ℝ)/16))
      (by positivity) (by positivity)
    · intro w _ g h he; apply not_congr (robust_congr (fun t => he _ (mem_image_of_mem w (mem_univ t))))
    · intro w hw; exact fair_word_tail hkpos w (fun i => Nat.mul_le_mul_right k (hA w hw i))
    · intro w hw; exact fair_word_tail hkpos w (hB w hw)
    · intro w _; exact ⟨⟨w ⟨0,hkpos⟩, mem_image_of_mem w (mem_univ _)⟩, by simpa [D] using card_image_le (s := univ) (f := w)⟩
    · intro i; exact (card_filter_le ..).trans hJ
    · exact hH
    · linarith only [hbudget]
  obtain ⟨G,hG⟩ := hav
  exact ⟨G, fun w hw => not_not.mp (hG w hw)⟩

/-- Finite fair coarse table. Words in `A` have distinct addresses and are
counted globally. Words in `B` have bounded multiplicities and are counted
only at each address. No lower bounds on `k,U`, nor `U ≤ k`, are needed. -/
theorem fair_coarse_table {ι : Type*} [Fintype ι] [DecidableEq ι] {k U J H : ℕ}
    (A B : Finset (Fin k → ι))
    (hA : ∀ w ∈ A, Function.Injective w)
    (hB : ∀ w ∈ B, ∀ i, wordMultiplicity w i * U ≤ 2*k)
    (hJ : A.card ≤ J) (hH : ∀ i, (B.filter fun w => i ∈ univ.image w).card ≤ H)
    (hbudget : (k:ℝ) * ((J:ℝ)*Real.exp (-(k:ℝ)/1000) + (H:ℝ)*Real.exp (-(U:ℝ)/1000)) < 1/16) :
    ∃ G : ι → Bool, ∀ w ∈ A ∪ B, robust k G w := by
  refine fair_coarse_table_strong A B ?_ hB hJ hH ?_
  · intro w hw i
    have h : wordMultiplicity w i ≤ 1 := card_le_one_iff.mpr fun hx hy =>
      hA w hw ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    omega
  · have hexp (n : ℕ) : Real.exp (-(n:ℝ)/16) ≤ Real.exp (-(n:ℝ)/1000) :=
      Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hexp k) (Nat.cast_nonneg J))
        (mul_le_mul_of_nonneg_left (hexp U) (Nat.cast_nonneg H))) (Nat.cast_nonneg k)).trans
      (hbudget.le.trans (by norm_num))

end Fair

end SC138
