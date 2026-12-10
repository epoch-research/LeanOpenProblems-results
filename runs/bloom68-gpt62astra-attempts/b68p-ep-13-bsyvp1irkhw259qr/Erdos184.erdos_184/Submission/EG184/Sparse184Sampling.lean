import Submission.EG184.Sparse184
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

/-!
# Sampling a hereditarily sparse bank

We use mathlib's binomial measure on *simple graphs*. A candidate witness of `k`
induced edges costs at most `p^k`, and there are at most `(u.choose 2).choose k`
witnesses inside a given `u`-set. The slack `η < c` in `p ≤ n^(-c)` pays for the
union over all vertex sets. Intersecting the sample with a fixed host is allowed.
-/

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped Classical ENNReal

namespace EG184Work

variable {V : Type*} [Fintype V]

/-- Joint upper bound for a prescribed finite family of undirected edges. Diagonal
candidates are allowed (their probability is zero). -/
theorem binomialRandom_contains_edges_le (p : I) (E : Finset (Sym2 V)) :
    (binomialRandom V p).real {G | (E : Set (Sym2 V)) ⊆ G.edgeSet} ≤ (p : ℝ)^E.card := by
  let μ (e : Sym2 V) : Measure Prop :=
    toNNReal p • dirac (¬e.IsDiag) + toNNReal (σ p) • dirac False
  let S : Set (SimpleGraph V) := {G | (E : Set (Sym2 V)) ⊆ G.edgeSet}
  have h : binomialRandom V p S ≤ (toNNReal p : ℝ≥0∞)^E.card := calc
    _ = infinitePi μ ((fun (G : SimpleGraph V) e ↦ e ∈ G.edgeSet) '' S) := binomialRandom_apply p S
    _ ≤ infinitePi μ ((E : Set (Sym2 V)).pi fun _ ↦ {True}) := by
      apply measure_mono
      rintro f ⟨G,hG,rfl⟩ e he
      simpa using hG he
    _ = ∏ e ∈ E, μ e {True} := infinitePi_pi _ (by simp)
    _ ≤ ∏ _e ∈ E, (toNNReal p : ℝ≥0∞) := by
      apply Finset.prod_le_prod'
      intro e _
      by_cases he : e.IsDiag <;> simp [μ, he]
    _ = _ := by simp
  simpa only [measureReal_def, S, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_toNNReal] using
    ENNReal.toReal_mono (by finiteness) h

/-- Union bound on witnesses for one induced set. No constraint on `k` is required. -/
theorem binomialRandom_induce_tail_le (p : I) (U : Finset V) (k : ℕ) :
    (binomialRandom V p).real {G | k ≤ (G.induce (U : Set V)).edgeFinset.card} ≤
      (U.card.choose 2).choose k * (p : ℝ)^k := by
  let A := (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦ e.toFinset ⊆ U
  let ev (E : Finset (Sym2 V)) : Set (SimpleGraph V) := {G | (E : Set _) ⊆ G.edgeSet}
  have hA : A.card ≤ U.card.choose 2 := by
    rw [show A.card = _ from card_filter_edgeFinset_toFinset_subset (G := (⊤ : SimpleGraph V)) U]
    simpa only [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset] using (card_edgeFinset_le_card_choose_two (G := (⊤ : SimpleGraph V).induce (U : Set V)))
  have hsub : {G : SimpleGraph V | k ≤ (G.induce (U : Set V)).edgeFinset.card} ⊆
      ⋃ E ∈ A.powersetCard k, ev E := by
    intro G hG
    change k ≤ (G.induce (U : Set V)).edgeFinset.card at hG
    rw [← card_filter_edgeFinset_toFinset_subset (G := G) U] at hG
    obtain ⟨E,hE,hk⟩ := Finset.exists_subset_card_eq hG
    refine Set.mem_iUnion₂.mpr ⟨E, Finset.mem_powersetCard.mpr ⟨?_,hk⟩, ?_⟩
    · intro e he
      obtain ⟨he',hU⟩ := Finset.mem_filter.mp (hE he)
      exact Finset.mem_filter.mpr ⟨edgeFinset_mono (show G ≤ ⊤ from le_top) he',hU⟩
    · exact fun e he ↦ mem_edgeFinset.mp (Finset.mem_filter.mp (hE he)).1
  calc
    _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ E ∈ A.powersetCard k, (binomialRandom V p).real (ev E) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _E ∈ A.powersetCard k, (p : ℝ)^k := by
      refine Finset.sum_le_sum fun E hE ↦ ?_
      simpa only [(Finset.mem_powersetCard.mp hE).2] using binomialRandom_contains_edges_le p E
    _ = (A.card.choose k : ℝ) * (p : ℝ)^k := by simp [Finset.card_powersetCard]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose k hA)) (pow_nonneg p.2.1 _)

/-- Elementary entropy bound, obtained from a single term in `exp k`. -/
theorem sparse_choose_le_exp_pow (a k : ℕ) (hk : 0 < k) :
    (a.choose k : ℝ) ≤ (Real.exp 1 * a / k)^k := by
  have hfac : (k : ℝ)^k / k.factorial ≤ Real.exp 1 ^ k := by
    simpa only [← Real.exp_nat_mul, mul_one] using Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  calc
    (a.choose k : ℝ) ≤ (a : ℝ)^k / k.factorial := Nat.choose_le_pow_div k a
    _ = ((a : ℝ) / k)^k * ((k : ℝ)^k / k.factorial) := by
      rw [div_pow]; field_simp
    _ ≤ ((a : ℝ) / k)^k * Real.exp 1 ^ k := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = _ := by rw [← mul_pow]; ring

/-- The two powers of `n` per vertex in the witness union bound. -/
private theorem witness_estimate {a k u n : ℕ} {p c η γ : ℝ}
    (hu : 0 < u) (hun : u ≤ n) (ha : a ≤ u^2) (hk0 : 0 < k)
    (hk : γ * (u : ℝ)^(2-η) ≤ k) (hγ : Real.exp 1 ≤ γ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hgap : 2 ≤ γ * (c - η)) (hp0 : 0 ≤ p) (hp : p ≤ (n : ℝ)^(-c)) :
    (a.choose k : ℝ) * p^k ≤ (n : ℝ)⁻¹^(2*u) := by
  have hγ0 := (Real.exp_pos _).le.trans hγ
  have hslack : 0 ≤ c - η := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hγ0 h.le]
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hu1 : 1 ≤ (u : ℝ) := by exact_mod_cast hu
  have hn1 : 1 ≤ (n : ℝ) := hu1.trans (Nat.cast_le.mpr hun)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hsplit : (u : ℝ)^η * (u : ℝ)^(2-η) = (u : ℝ)^2 := by
    rw [← Real.rpow_add hu', show η + (2-η) = 2 by ring]; norm_num
  have hcoef : Real.exp 1 * a / k ≤ (u : ℝ)^η := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hk0)]
    calc
      _ ≤ γ * (u : ℝ)^2 := mul_le_mul hγ (by exact_mod_cast ha) (by positivity) hγ0
      _ = (u : ℝ)^η * (γ * (u : ℝ)^(2-η)) := by rw [← hsplit]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  have hbase : Real.exp 1 * a / k * p ≤ (n : ℝ)^(η-c) := calc
    _ ≤ (u : ℝ)^η * p := mul_le_mul_of_nonneg_right hcoef hp0
    _ ≤ (n : ℝ)^η * (n : ℝ)^(-c) := mul_le_mul
      (Real.rpow_le_rpow hu'.le (Nat.cast_le.mpr hun) hη) hp hp0 (by positivity)
    _ = _ := by rw [← Real.rpow_add hn0, sub_eq_add_neg]
  have hku : γ * u ≤ k := by
    apply le_trans _ hk
    apply mul_le_mul_of_nonneg_left _ hγ0
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1 (show 1 ≤ 2-η by linarith)
  have hexp : (η-c) * (k:ℝ) ≤ -((2*u : ℕ) : ℝ) := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hku hslack,
      mul_le_mul_of_nonneg_right hgap hu'.le]
  calc
    (a.choose k : ℝ) * p^k ≤ (Real.exp 1 * a / k)^k * p^k :=
      mul_le_mul_of_nonneg_right (sparse_choose_le_exp_pow _ _ hk0) (pow_nonneg hp0 _)
    _ = (Real.exp 1 * a / k * p)^k := (mul_pow ..).symm
    _ ≤ ((n : ℝ)^(η-c))^k := pow_le_pow_left₀ (by positivity) hbase _
    _ = (n : ℝ)^((η-c)*(k:ℝ)) := (Real.rpow_mul_natCast hn0.le ..).symm
    _ ≤ (n : ℝ)^(-((2*u : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hexp
    _ = _ := by rw [Real.rpow_neg hn0.le, Real.rpow_natCast, inv_pow]

/-- Bad event for a *particular* set of vertices (strict violation). -/
def sparseViolation (U : Finset V) (γ η : ℝ) : Set (SimpleGraph V) :=
  {G | γ * (U.card : ℝ)^(2-η) < ((G.induce (U : Set V)).edgeFinset.card : ℝ)}

/-- For each nonempty `u`-set, the probability that it violates sparsity is at most `n^(-2u)`.
The strict violation is converted to the integer threshold `floor(γ u^(2-η))+1`. -/
theorem binomialRandom_sparseViolation_le (p : I) {γ η c : ℝ}
    (hγ : Real.exp 1 ≤ γ) (hη : 0 ≤ η) (hη' : η ≤ 1) (hgap : 2 ≤ γ * (c-η))
    (hp : (p : ℝ) ≤ (Fintype.card V : ℝ)^(-c)) {U : Finset V} (hU : U.Nonempty) :
    (binomialRandom V p).real (sparseViolation U γ η) ≤
      (Fintype.card V : ℝ)⁻¹ ^ (2 * U.card) := by
  let b := γ * (U.card : ℝ)^(2-η)
  let k := ⌊b⌋₊ + 1
  have hγ0 := (Real.exp_pos _).le.trans hγ
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsub : sparseViolation U γ η ⊆ {G | k ≤ (G.induce (U : Set V)).edgeFinset.card} :=
    fun _G hG ↦ (Nat.floor_lt hb).mpr hG
  calc
    _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := binomialRandom_induce_tail_le p U k
    _ ≤ _ := witness_estimate (Finset.card_pos.mpr hU) (Finset.card_le_univ _)
      (Nat.choose_le_pow _ _) (Nat.zero_lt_succ _) (Nat.lt_succ_floor b).le hγ hη hη' hgap p.2.1 hp

/-- Quantitative high probability, after summing over all vertex sets. -/
theorem binomialRandom_not_hereditarySparse_le (p : I) {γ η c : ℝ}
    (hγ : Real.exp 1 ≤ γ) (hη : 0 ≤ η) (hη' : η ≤ 1) (hgap : 2 ≤ γ * (c-η))
    (hn : 2 ≤ Fintype.card V) (hp : (p : ℝ) ≤ (Fintype.card V : ℝ)^(-c)) :
    (binomialRandom V p).real {G | ¬ HereditarySparse G γ η} ≤ 1 / ((Fintype.card V : ℝ)-1) := by
  let n := Fintype.card V
  let μ := binomialRandom V p
  let sizeEvent (u : ℕ) : Set (SimpleGraph V) :=
    ⋃ U ∈ (Finset.univ : Finset V).powersetCard u, sparseViolation U γ η
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have hq : (n:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn'
  have hunion : {G : SimpleGraph V | ¬ HereditarySparse G γ η} ⊆
      ⋃ u ∈ Finset.Ico 1 (n+1), sizeEvent u := by
    intro G hG
    have h := mt hereditarySparse_iff_finset.mpr hG
    push Not at h
    obtain ⟨U,hU⟩ := h
    have hu : 1 ≤ U.card := by
      by_contra! hu
      have he : (G.induce (U : Set V)).edgeFinset.card ≤ U.card.choose 2 := by
        simpa only [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset] using
          (card_edgeFinset_le_card_choose_two (G := G.induce (U : Set V)))
      have h0 : U.card = 0 := by omega
      have he0 : (G.induce (U : Set V)).edgeFinset.card = 0 := Nat.eq_zero_of_le_zero (he.trans (by simp [h0]))
      rw [he0, Nat.cast_zero] at hU
      exact (mul_nonneg ((Real.exp_pos _).le.trans hγ) (Real.rpow_nonneg (by positivity) _)).not_gt hU
    exact Set.mem_iUnion₂.mpr ⟨U.card, Finset.mem_Ico.mpr ⟨hu, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩,
      Set.mem_iUnion₂.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hU⟩⟩
  have hsize (u : ℕ) (hu : u ∈ Finset.Ico 1 (n+1)) : μ.real (sizeEvent u) ≤ (n:ℝ)⁻¹^u := calc
    _ ≤ ∑ U ∈ (Finset.univ : Finset V).powersetCard u, μ.real (sparseViolation U γ η) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _U ∈ (Finset.univ : Finset V).powersetCard u, (n:ℝ)⁻¹^(2*u) := by
      refine Finset.sum_le_sum fun U hU ↦ ?_
      have hcard := (Finset.mem_powersetCard.mp hU).2
      have hpos : 0 < U.card := hcard ▸ (Finset.mem_Ico.mp hu).1
      simpa only [hcard] using binomialRandom_sparseViolation_le p hγ hη hη' hgap hp (Finset.card_pos.mp hpos)
    _ = (n.choose u : ℝ) * (n:ℝ)⁻¹^(2*u) := by simp [Finset.card_powersetCard,n]
    _ ≤ (n:ℝ)^u * (n:ℝ)⁻¹^(2*u) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n u) (by positivity)
    _ = (n:ℝ)⁻¹^u := by rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn0, one_pow, one_mul]
  calc
    _ ≤ μ.real (⋃ u ∈ Finset.Ico 1 (n+1), sizeEvent u) := measureReal_mono hunion (measure_ne_top _ _)
    _ ≤ ∑ u ∈ Finset.Ico 1 (n+1), μ.real (sizeEvent u) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ u ∈ Finset.Ico 1 (n+1), (n:ℝ)⁻¹^u := Finset.sum_le_sum hsize
    _ ≤ (n:ℝ)⁻¹^1 / (1 - (n:ℝ)⁻¹) := geom_sum_Ico_le_of_lt_one (by positivity) hq
    _ = 1 / ((n:ℝ)-1) := by rw [pow_one]; field_simp

/-- Host version: sample independent edges by intersecting `G(V,p)` with any prescribed `A`.
The very same high-probability event guarantees inexpensive decompositions for all subsequent
choices of the unused subgraph, even if those choices depend on the sample. -/
theorem binomialRandom_host_sparse_cheap (A : SimpleGraph V) (p : I) {γ η c : ℝ}
    (hγ : Real.exp 1 ≤ γ) (hη : 0 < η) (hη' : η ≤ 1) (hgap : 2 ≤ γ * (c-η))
    (hn : 2 ≤ Fintype.card V) (hp : (p : ℝ) ≤ (Fintype.card V : ℝ)^(-c)) :
    1 - 1 / ((Fintype.card V : ℝ)-1) ≤ (binomialRandom V p).real
      {G | HereditarySparse (A ⊓ G) γ η ∧
        ∀ J ≤ A ⊓ G, cost J ≤ ⌈sparseCostCoeff γ η⌉₊ * Fintype.card V} := by
  let bad : Set (SimpleGraph V) := {G | ¬ HereditarySparse G γ η}
  have hb : (binomialRandom V p).real bad ≤ _ := binomialRandom_not_hereditarySparse_le p hγ hη.le hη' hgap hn hp
  have hprob : (binomialRandom V p).real badᶜ = 1 - (binomialRandom V p).real bad :=
    probReal_compl_eq_one_sub <| measurableEmbedding_edgeSet.measurableSet_image.mp
      ((Set.toFinite bad).image edgeSet).measurableSet
  apply le_trans (show 1 - 1 / ((Fintype.card V : ℝ)-1) ≤ (binomialRandom V p).real badᶜ by linarith)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro G hG
  have hs : HereditarySparse (A ⊓ G) γ η := HereditarySparse.mono (not_not.mp hG) inf_le_right
  exact ⟨hs, sparse_bank_cheap hs ((Real.exp_pos _).le.trans hγ) hη hη'⟩

/-- Select an actual bank satisfying an additional predicate, for example a degree requirement.
Only its probability under the same host sampling law matters; *no independence* between that
predicate and hereditary sparsity is required. -/
theorem exists_sparse_bank_with (A : SimpleGraph V) (p : I) {γ η c : ℝ}
    (hγ : Real.exp 1 ≤ γ) (hη : 0 < η) (hη' : η ≤ 1) (hgap : 2 ≤ γ * (c-η))
    (hn : 2 ≤ Fintype.card V) (hp : (p : ℝ) ≤ (Fintype.card V : ℝ)^(-c))
    (P : SimpleGraph V → Prop)
    (hP : 1 / ((Fintype.card V : ℝ)-1) < (binomialRandom V p).real {G | P (A ⊓ G)}) :
    ∃ R ≤ A, P R ∧ HereditarySparse R γ η ∧
      ∀ J ≤ R, cost J ≤ ⌈sparseCostCoeff γ η⌉₊ * Fintype.card V := by
  by_contra hnone
  have hsub : {G | P (A ⊓ G)} ⊆ {G | ¬ HereditarySparse G γ η} := by
    intro G hPG hs
    have hs' : HereditarySparse (A ⊓ G) γ η := HereditarySparse.mono hs inf_le_right
    exact hnone ⟨_, inf_le_left, hPG, hs', sparse_bank_cheap hs' ((Real.exp_pos _).le.trans hγ) hη hη'⟩
  exact hP.not_ge ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (binomialRandom_not_hereditarySparse_le p hγ hη.le hη' hgap hn hp))

/-- The concrete audit parameters, with a single absolute cost coefficient. -/
theorem binomialRandom_host_sparse_cheap_fixed (A : SimpleGraph V) (p : I)
    (hn : 2 ≤ Fintype.card V) (hp : (p : ℝ) ≤ (Fintype.card V : ℝ)^(-(1/100:ℝ))) :
    1 - 1 / ((Fintype.card V : ℝ)-1) ≤ (binomialRandom V p).real
      {G | HereditarySparse (A ⊓ G) 400 (1/400) ∧
        ∀ J ≤ A ⊓ G, cost J ≤ ⌈sparseCostCoeff 400 (1/400)⌉₊ * Fintype.card V} :=
  binomialRandom_host_sparse_cheap A p (Real.exp_one_lt_three.le.trans (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) hn hp


end EG184Work
