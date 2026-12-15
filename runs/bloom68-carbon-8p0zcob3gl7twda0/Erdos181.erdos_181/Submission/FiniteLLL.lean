import FormalConjecturesUtil

/-!
# Finite Lopsided Lovász Local Lemma, Lu–Székely Injection Switching, and Park–Pham Fragment Covers

This module develops three purely finitistic probabilistic-combinatorics pillars over finite types
via `Finset.sum` on `ℝ` (without `MeasureTheory`):

1. **Finite Lopsided Lovász Local Lemma & Product-Space Asymmetric LLL**:
   - Finite weighted probability `finProb`, avoidance events `avoidSet`, strong-induction step
     `lopsided_lll_step`, existence and probability lower bound `lopsided_lll_finite`, and the
     Haeupler–Saha–Srinivasan conditional distribution upper bound `lopsided_lll_cond_le`.
   - Finite product probability spaces `prodWeight`, coordinate cylinder locality `DependsOnlyOn`,
     exact factorization `prodWeight_inter_eq_mul`, and `asymmetric_lll_prod`.
2. **Lu–Székely Negative-Dependency Lemma on Uniform Random Injections**:
   - Canonical atomic events `atomEvent` on `D ↪ U`, permutation switching bijection,
     Lu–Székely negative-correlation inequality `lu_szekely_ineq`, and `lu_szekely_injection_lll`.
3. **Park–Pham Fragment Cover Lemma & Quantitative Threshold Iteration**:
   - Minimum `(S, W)`-fragments `minFrag`, `goodSet`, `cheapCover`, and residual hypergraph
     `remHypergraph` (`arXiv:2203.17207`, Section 2).
   - Step properties `park_pham_step`, expectation bound `park_pham_cover_bound` (Lemma 3.1),
     spread-to-not-smallness `not_isPSmall_of_isSpread`, greedy disjoint hitting-set bound, and
     iterated threshold bound `park_pham_threshold`.
-/

namespace Erdos181

open scoped BigOperators

/- Section 1: Finite Lopsided Lovász Local Lemma & Product-Space Asymmetric LLL -/

/-- Weighted probability of an event `E : Finset Ω` on a finite type `Ω`. -/
noncomputable def finProb {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (E : Finset Ω) : ℝ :=
  (∑ ω ∈ E, μ ω) / (∑ ω : Ω, μ ω)

/-- The event in `Ω` avoiding all bad events `B j` for `j ∈ S`. -/
def avoidSet {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : ι → Finset Ω) (S : Finset ι) : Finset Ω :=
  Finset.univ.filter (fun ω ↦ ∀ j ∈ S, ω ∉ B j)

@[simp]
theorem mem_avoidSet {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    {B : ι → Finset Ω} {S : Finset ι} {ω : Ω} :
    ω ∈ avoidSet B S ↔ ∀ j ∈ S, ω ∉ B j := by
  simp [avoidSet]

@[simp]
theorem avoidSet_empty {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : ι → Finset Ω) :
    avoidSet B (∅ : Finset ι) = Finset.univ := by
  ext ω
  simp [avoidSet]

theorem avoidSet_anti {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : ι → Finset Ω) {S₁ S₂ : Finset ι} (h : S₁ ⊆ S₂) :
    avoidSet B S₂ ⊆ avoidSet B S₁ := by
  intro ω hω
  rw [mem_avoidSet] at hω ⊢
  intro j hj
  exact hω j (h hj)

theorem avoidSet_insert_sum_add_inter {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (μ : Ω → ℝ) (B : ι → Finset Ω) (T : Finset ι) (i : ι) :
    (∑ ω ∈ avoidSet B (insert i T), μ ω) + (∑ ω ∈ B i ∩ avoidSet B T, μ ω) =
      ∑ ω ∈ avoidSet B T, μ ω := by
  have h1 : avoidSet B (insert i T) = (avoidSet B T).filter (fun ω ↦ ω ∉ B i) := by
    ext ω
    simp only [mem_avoidSet, Finset.mem_insert, Finset.mem_filter, forall_eq_or_imp]
    tauto
  have h2 : B i ∩ avoidSet B T = (avoidSet B T).filter (fun ω ↦ ω ∈ B i) := by
    ext ω
    simp only [Finset.mem_inter, Finset.mem_filter]
    tauto
  rw [h1, h2, add_comm]
  exact Finset.sum_filter_add_sum_filter_not (avoidSet B T) (fun ω ↦ ω ∈ B i) μ

/-- Strong-induction step of the Finite Lopsided Lovász Local Lemma: inserting any `i ∉ T`
decreases total avoidance weight by at most a factor of `1 - x i`. -/
theorem lopsided_lll_step {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι]
    (μ : Ω → ℝ) (hμ_nonneg : ∀ ω : Ω, 0 ≤ μ ω)
    (B : ι → Finset Ω) (dep : ι → ι → Prop) [DecidableRel dep]
    (x : ι → ℝ) (hx : ∀ i : ι, 0 ≤ x i ∧ x i < 1)
    (hlop : ∀ (i : ι) (S : Finset ι), i ∉ S → (∀ j ∈ S, ¬ dep i j) →
      ∑ ω ∈ B i ∩ avoidSet B S, μ ω ≤
        (x i * ∏ j ∈ Finset.univ.filter (dep i), (1 - x j)) * ∑ ω ∈ avoidSet B S, μ ω) :
    ∀ (T : Finset ι) (i : ι), i ∉ T →
      (1 - x i) * ∑ ω ∈ avoidSet B T, μ ω ≤ ∑ ω ∈ avoidSet B (insert i T), μ ω := by
  have hmain : ∀ (n : ℕ) (T : Finset ι), T.card = n → ∀ (i : ι), i ∉ T →
      (1 - x i) * ∑ ω ∈ avoidSet B T, μ ω ≤ ∑ ω ∈ avoidSet B (insert i T), μ ω := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTcard i hiT
      let T₁ : Finset ι := T.filter (dep i)
      let T₂ : Finset ι := T.filter (fun j ↦ ¬ dep i j)
      have hT_union : T₁ ∪ T₂ = T := by
        ext j
        simp only [T₁, T₂, Finset.mem_union, Finset.mem_filter]
        tauto
      have hT₂_sub : T₂ ⊆ T := Finset.filter_subset _ T
      have hiT₂ : i ∉ T₂ := fun hmem ↦ hiT (hT₂_sub hmem)
      have hT₂_indep : ∀ j ∈ T₂, ¬ dep i j := by
        intro j hj
        exact (Finset.mem_filter.mp hj).2
      have hprod_step : ∀ A : Finset ι, A ⊆ T₁ →
          (∏ j ∈ A, (1 - x j)) * ∑ ω ∈ avoidSet B T₂, μ ω ≤
            ∑ ω ∈ avoidSet B (A ∪ T₂), μ ω := by
        intro A
        induction A using Finset.induction_on with
        | empty =>
          intro _
          simp
        | @insert a A ha ihA =>
          intro hAsub
          have haT₁ : a ∈ T₁ := hAsub (Finset.mem_insert_self a A)
          have ha_dep : dep i a := (Finset.mem_filter.mp haT₁).2
          have haT₂ : a ∉ T₂ := by
            intro hmem
            exact (Finset.mem_filter.mp hmem).2 ha_dep
          have ha_not_union : a ∉ A ∪ T₂ := by
            rw [Finset.mem_union]
            rintro (hA | hT₂)
            · exact ha hA
            · exact haT₂ hT₂
          have hsub_T : insert a (A ∪ T₂) ⊆ T := by
            rw [← Finset.insert_union, ← hT_union]
            exact Finset.union_subset_union_left hAsub
          have hcard_lt : (A ∪ T₂).card < n := by
            have hle : (insert a (A ∪ T₂)).card ≤ T.card := Finset.card_le_card hsub_T
            rw [Finset.card_insert_of_notMem ha_not_union, hTcard] at hle
            omega
          have hstep_a := ih (A ∪ T₂).card hcard_lt (A ∪ T₂) rfl a ha_not_union
          have hihA := ihA (Finset.Subset.trans (Finset.subset_insert a A) hAsub)
          have h1xa_nonneg : 0 ≤ 1 - x a := by linarith [(hx a).2]
          rw [Finset.prod_insert ha, mul_assoc, Finset.insert_union]
          exact le_trans (mul_le_mul_of_nonneg_left hihA h1xa_nonneg) hstep_a
      have hT₁_bound : (∏ j ∈ T₁, (1 - x j)) * ∑ ω ∈ avoidSet B T₂, μ ω ≤
          ∑ ω ∈ avoidSet B T, μ ω := by
        simpa [hT_union] using hprod_step T₁ (Finset.Subset.refl T₁)
      have hprod_le : ∏ j ∈ Finset.univ.filter (dep i), (1 - x j) ≤ ∏ j ∈ T₁, (1 - x j) := by
        have hsub_N : T₁ ⊆ Finset.univ.filter (dep i) := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ j, hj.2⟩
        rw [← Finset.prod_sdiff hsub_N]
        have hrem_le_one : ∏ j ∈ Finset.univ.filter (dep i) \ T₁, (1 - x j) ≤ 1 := by
          apply Finset.prod_le_one
          · intro j _; linarith [(hx j).2]
          · intro j _; linarith [(hx j).1]
        have hT₁_nonneg : 0 ≤ ∏ j ∈ T₁, (1 - x j) := by
          apply Finset.prod_nonneg
          intro j _; linarith [(hx j).2]
        calc
          (∏ j ∈ Finset.univ.filter (dep i) \ T₁, (1 - x j)) * ∏ j ∈ T₁, (1 - x j)
              ≤ 1 * ∏ j ∈ T₁, (1 - x j) := mul_le_mul_of_nonneg_right hrem_le_one hT₁_nonneg
          _ = ∏ j ∈ T₁, (1 - x j) := one_mul _
      have hinter_sub : B i ∩ avoidSet B T ⊆ B i ∩ avoidSet B T₂ := by
        intro ω hω
        rw [Finset.mem_inter] at hω ⊢
        exact ⟨hω.1, avoidSet_anti B hT₂_sub hω.2⟩
      have hinter_le : ∑ ω ∈ B i ∩ avoidSet B T, μ ω ≤ ∑ ω ∈ B i ∩ avoidSet B T₂, μ ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hinter_sub (fun ω _ _ ↦ hμ_nonneg ω)
      have havoid_T₂_nonneg : 0 ≤ ∑ ω ∈ avoidSet B T₂, μ ω :=
        Finset.sum_nonneg (fun ω _ ↦ hμ_nonneg ω)
      have hBi_bound : ∑ ω ∈ B i ∩ avoidSet B T, μ ω ≤ x i * ∑ ω ∈ avoidSet B T, μ ω := by
        calc
          ∑ ω ∈ B i ∩ avoidSet B T, μ ω
              ≤ ∑ ω ∈ B i ∩ avoidSet B T₂, μ ω := hinter_le
          _ ≤ (x i * ∏ j ∈ Finset.univ.filter (dep i), (1 - x j)) *
                ∑ ω ∈ avoidSet B T₂, μ ω := hlop i T₂ hiT₂ hT₂_indep
          _ ≤ (x i * ∏ j ∈ T₁, (1 - x j)) * ∑ ω ∈ avoidSet B T₂, μ ω := by
                apply mul_le_mul_of_nonneg_right _ havoid_T₂_nonneg
                exact mul_le_mul_of_nonneg_left hprod_le (hx i).1
          _ = x i * ((∏ j ∈ T₁, (1 - x j)) * ∑ ω ∈ avoidSet B T₂, μ ω) := by ring
          _ ≤ x i * ∑ ω ∈ avoidSet B T, μ ω :=
                mul_le_mul_of_nonneg_left hT₁_bound (hx i).1
      have hsplit := avoidSet_insert_sum_add_inter μ B T i
      linarith
  intro T i hiT
  exact hmain T.card T rfl i hiT

/-- Telescoping product lower bound on `avoidSet B (A ∪ T)` for disjoint `A, T : Finset ι`. -/
theorem lopsided_lll_subset {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι]
    (μ : Ω → ℝ) (hμ_nonneg : ∀ ω : Ω, 0 ≤ μ ω)
    (B : ι → Finset Ω) (dep : ι → ι → Prop) [DecidableRel dep]
    (x : ι → ℝ) (hx : ∀ i : ι, 0 ≤ x i ∧ x i < 1)
    (hlop : ∀ (i : ι) (S : Finset ι), i ∉ S → (∀ j ∈ S, ¬ dep i j) →
      ∑ ω ∈ B i ∩ avoidSet B S, μ ω ≤
        (x i * ∏ j ∈ Finset.univ.filter (dep i), (1 - x j)) * ∑ ω ∈ avoidSet B S, μ ω)
    (A T : Finset ι) (hdisj : Disjoint A T) :
    (∏ i ∈ A, (1 - x i)) * ∑ ω ∈ avoidSet B T, μ ω ≤
      ∑ ω ∈ avoidSet B (A ∪ T), μ ω := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.disjoint_insert_left] at hdisj
    have ha_not_union : a ∉ A ∪ T := by
      rw [Finset.mem_union]
      rintro (hA | hT)
      · exact ha hA
      · exact hdisj.1 hT
    have hstep := lopsided_lll_step μ hμ_nonneg B dep x hx hlop (A ∪ T) a ha_not_union
    have h1xa_nonneg : 0 ≤ 1 - x a := by linarith [(hx a).2]
    rw [Finset.prod_insert ha, mul_assoc, Finset.insert_union]
    exact le_trans (mul_le_mul_of_nonneg_left (ih hdisj.2) h1xa_nonneg) hstep

/-- **Finite Lopsided Lovász Local Lemma (`lopsided_lll_finite`)**: under the lopsided
conditional bound on non-neighbor avoidance sets, the inductive step holds for all `T` and `i ∉ T`,
`finProb μ (avoidSet B Finset.univ) ≥ ∏ i : ι, (1 - x i) > 0`, and there exists `ω : Ω`
avoiding all bad events `B i`. -/
theorem lopsided_lll_finite {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι]
    (μ : Ω → ℝ) (hμ_nonneg : ∀ ω : Ω, 0 ≤ μ ω) (hμ_pos : 0 < ∑ ω : Ω, μ ω)
    (B : ι → Finset Ω) (dep : ι → ι → Prop) [DecidableRel dep]
    (x : ι → ℝ) (hx : ∀ i : ι, 0 ≤ x i ∧ x i < 1)
    (hlop : ∀ (i : ι) (S : Finset ι), i ∉ S → (∀ j ∈ S, ¬ dep i j) →
      ∑ ω ∈ B i ∩ avoidSet B S, μ ω ≤
        (x i * ∏ j ∈ Finset.univ.filter (dep i), (1 - x j)) * ∑ ω ∈ avoidSet B S, μ ω) :
    ∏ i : ι, (1 - x i) ≤ finProb μ (avoidSet B Finset.univ) ∧
      0 < ∏ i : ι, (1 - x i) ∧
      (∃ ω : Ω, ∀ i : ι, ω ∉ B i) := by
  have htot := lopsided_lll_subset μ hμ_nonneg B dep x hx hlop
    Finset.univ ∅ (Finset.disjoint_empty_right Finset.univ)
  rw [Finset.union_empty, avoidSet_empty] at htot
  have hprob : ∏ i : ι, (1 - x i) ≤ finProb μ (avoidSet B Finset.univ) := by
    rw [finProb, le_div_iff₀ hμ_pos]
    exact htot
  have hprod_pos : 0 < ∏ i : ι, (1 - x i) := by
    apply Finset.prod_pos
    intro i _
    linarith [(hx i).2]
  have hsum_pos : 0 < ∑ ω ∈ avoidSet B Finset.univ, μ ω :=
    lt_of_lt_of_le (mul_pos hprod_pos hμ_pos) htot
  have hne : (avoidSet B Finset.univ).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  rcases hne with ⟨ω, hω⟩
  refine ⟨hprob, hprod_pos, ω, ?_⟩
  intro i
  exact (mem_avoidSet.mp hω) i (Finset.mem_univ i)

/-- **Lopsided LLL Conditional Distribution Upper Bound (`lopsided_lll_cond_le`)**
(Haeupler–Saha–Srinivasan Bayes bound): for any event `E : Finset Ω` and subset `N_E : Finset ι`,
if `E` has conditional probability at most `p_E` given `avoidSet B (Finset.univ \ N_E)`, then
`E` has conditional weight at most `p_E / ∏ j ∈ N_E, (1 - x j)` given `avoidSet B Finset.univ`. -/
theorem lopsided_lll_cond_le {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι]
    (μ : Ω → ℝ) (hμ_nonneg : ∀ ω : Ω, 0 ≤ μ ω) (hμ_pos : 0 < ∑ ω : Ω, μ ω)
    (B : ι → Finset Ω) (dep : ι → ι → Prop) [DecidableRel dep]
    (x : ι → ℝ) (hx : ∀ i : ι, 0 ≤ x i ∧ x i < 1)
    (hlop : ∀ (i : ι) (S : Finset ι), i ∉ S → (∀ j ∈ S, ¬ dep i j) →
      ∑ ω ∈ B i ∩ avoidSet B S, μ ω ≤
        (x i * ∏ j ∈ Finset.univ.filter (dep i), (1 - x j)) * ∑ ω ∈ avoidSet B S, μ ω)
    (E : Finset Ω) (N_E : Finset ι) (p_E : ℝ)
    (hE : ∑ ω ∈ E ∩ avoidSet B (Finset.univ \ N_E), μ ω ≤
      p_E * ∑ ω ∈ avoidSet B (Finset.univ \ N_E), μ ω) :
    ∑ ω ∈ E ∩ avoidSet B Finset.univ, μ ω ≤
      (p_E / ∏ j ∈ N_E, (1 - x j)) * ∑ ω ∈ avoidSet B Finset.univ, μ ω := by
  have hdisj : Disjoint N_E (Finset.univ \ N_E) := disjoint_sdiff_self_right
  have hunion : N_E ∪ (Finset.univ \ N_E) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ N_E)
  have hN_bound := lopsided_lll_subset μ hμ_nonneg B dep x hx hlop N_E (Finset.univ \ N_E) hdisj
  rw [hunion] at hN_bound
  have hprod_N_pos : 0 < ∏ j ∈ N_E, (1 - x j) := by
    apply Finset.prod_pos
    intro j _
    linarith [(hx j).2]
  have hsub_avoid : avoidSet B Finset.univ ⊆ avoidSet B (Finset.univ \ N_E) :=
    avoidSet_anti B (Finset.subset_univ _)
  have hinter_sub : E ∩ avoidSet B Finset.univ ⊆ E ∩ avoidSet B (Finset.univ \ N_E) := by
    intro ω hω
    rw [Finset.mem_inter] at hω ⊢
    exact ⟨hω.1, hsub_avoid hω.2⟩
  have hinter_le : ∑ ω ∈ E ∩ avoidSet B Finset.univ, μ ω ≤
      ∑ ω ∈ E ∩ avoidSet B (Finset.univ \ N_E), μ ω :=
    Finset.sum_le_sum_of_subset_of_nonneg hinter_sub (fun ω _ _ ↦ hμ_nonneg ω)
  have htot := lopsided_lll_subset μ hμ_nonneg B dep x hx hlop
    Finset.univ ∅ (Finset.disjoint_empty_right Finset.univ)
  rw [Finset.union_empty, avoidSet_empty] at htot
  have hprod_all_pos : 0 < ∏ i : ι, (1 - x i) := by
    apply Finset.prod_pos
    intro i _; linarith [(hx i).2]
  have havoid_univ_pos : 0 < ∑ ω ∈ avoidSet B Finset.univ, μ ω :=
    lt_of_lt_of_le (mul_pos hprod_all_pos hμ_pos) htot
  have havoid_sub_pos : 0 < ∑ ω ∈ avoidSet B (Finset.univ \ N_E), μ ω :=
    lt_of_lt_of_le havoid_univ_pos
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_avoid (fun ω _ _ ↦ hμ_nonneg ω))
  have hpE_nonneg : 0 ≤ p_E := by
    have h0 : 0 ≤ p_E * ∑ ω ∈ avoidSet B (Finset.univ \ N_E), μ ω :=
      le_trans (Finset.sum_nonneg (fun ω _ ↦ hμ_nonneg ω)) hE
    exact nonneg_of_mul_nonneg_left h0 havoid_sub_pos
  have hdiv : ∑ ω ∈ avoidSet B (Finset.univ \ N_E), μ ω ≤
      (∑ ω ∈ avoidSet B Finset.univ, μ ω) / (∏ j ∈ N_E, (1 - x j)) := by
    rw [le_div_iff₀ hprod_N_pos, mul_comm]
    exact hN_bound
  calc
    ∑ ω ∈ E ∩ avoidSet B Finset.univ, μ ω
        ≤ ∑ ω ∈ E ∩ avoidSet B (Finset.univ \ N_E), μ ω := hinter_le
    _ ≤ p_E * ∑ ω ∈ avoidSet B (Finset.univ \ N_E), μ ω := hE
    _ ≤ p_E * ((∑ ω ∈ avoidSet B Finset.univ, μ ω) / (∏ j ∈ N_E, (1 - x j))) :=
          mul_le_mul_of_nonneg_left hdiv hpE_nonneg
    _ = (p_E / ∏ j ∈ N_E, (1 - x j)) * ∑ ω ∈ avoidSet B Finset.univ, μ ω := by ring

/-- Product probability weight on a finite product space `∀ k : κ, α k`. -/
def prodWeight {κ : Type*} [Fintype κ] {α : κ → Type*}
    (μ : ∀ k : κ, α k → ℝ) (ω : ∀ k : κ, α k) : ℝ :=
  ∏ k : κ, μ k (ω k)

/-- An event `E : Finset (∀ k : κ, α k)` depends only on coordinates in `C : Finset κ` if
any two configurations agreeing on `C` have the same membership in `E`. -/
def DependsOnlyOn {κ : Type*} {α : κ → Type*}
    (C : Finset κ) (E : Finset (∀ k : κ, α k)) : Prop :=
  ∀ ω₁ ω₂ : ∀ k : κ, α k, (∀ k ∈ C, ω₁ k = ω₂ k) → (ω₁ ∈ E ↔ ω₂ ∈ E)

/-- Canonical dependency relation for scope-determined events on a product space:
`i ≠ j ∧ ¬ Disjoint (scope i) (scope j)`. -/
def prodDep {ι κ : Type*} (scope : ι → Finset κ) (i j : ι) : Prop :=
  i ≠ j ∧ ¬ Disjoint (scope i) (scope j)

instance prodDep_decidableRel {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (scope : ι → Finset κ) : DecidableRel (prodDep scope) := by
  intro i j
  unfold prodDep
  infer_instance

theorem prodWeight_nonneg {κ : Type*} [Fintype κ] {α : κ → Type*}
    (μ : ∀ k : κ, α k → ℝ) (hμ_nonneg : ∀ (k : κ) (a : α k), 0 ≤ μ k a)
    (ω : ∀ k : κ, α k) :
    0 ≤ prodWeight μ ω :=
  Finset.prod_nonneg (fun k _ ↦ hμ_nonneg k (ω k))

theorem sum_prodWeight_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {α : κ → Type*} [∀ k, Fintype (α k)]
    (μ : ∀ k : κ, α k → ℝ) (hμ_sum : ∀ k : κ, ∑ a : α k, μ k a = 1) :
    ∑ ω : (∀ k : κ, α k), prodWeight μ ω = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one (fun k _ ↦ hμ_sum k)

@[simp]
theorem finProb_prodWeight_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    {α : κ → Type*} [∀ k, Fintype (α k)]
    (μ : ∀ k : κ, α k → ℝ) (hμ_sum : ∀ k : κ, ∑ a : α k, μ k a = 1)
    (E : Finset (∀ k : κ, α k)) :
    finProb (prodWeight μ) E = ∑ ω ∈ E, prodWeight μ ω := by
  rw [finProb, sum_prodWeight_eq_one μ hμ_sum, div_one]

/-- Exact independence factorization on finite product spaces: if `E₁` depends only on `C` and
`E₂` depends only on `Finset.univ \ C`, then `Pr[E₁ ∩ E₂] = Pr[E₁] * Pr[E₂]`. -/
theorem prodWeight_inter_eq_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    {α : κ → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (μ : ∀ k : κ, α k → ℝ) (hμ_sum : ∀ k : κ, ∑ a : α k, μ k a = 1)
    (C : Finset κ) (E₁ E₂ : Finset (∀ k : κ, α k))
    (hE₁ : DependsOnlyOn C E₁) (hE₂ : DependsOnlyOn (Finset.univ \ C) E₂) :
    ∑ ω ∈ E₁ ∩ E₂, prodWeight μ ω =
      (∑ ω ∈ E₁, prodWeight μ ω) * (∑ ω ∈ E₂, prodWeight μ ω) := by
  have hne : ∀ k : κ, Nonempty (α k) := by
    intro k
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : ∑ a : α k, μ k a = 0 := Finset.sum_of_isEmpty _
    linarith [hμ_sum k]
  let ω₀ : ∀ k : κ, α k := fun k ↦ Classical.choice (hne k)
  let UC := ∀ k : {k // k ∈ C}, α k.1
  let UCc := ∀ k : {k // k ∉ C}, α k.1
  let merge : UC × UCc → (∀ k : κ, α k) :=
    fun p k ↦ if hk : k ∈ C then p.1 ⟨k, hk⟩ else p.2 ⟨k, hk⟩
  let splitEquiv : (UC × UCc) ≃ (∀ k : κ, α k) :=
    { toFun := merge
      invFun := fun ω ↦ (fun k ↦ ω k.1, fun k ↦ ω k.1)
      left_inv := by
        rintro ⟨u, v⟩
        ext k
        · simp [merge, k.2]
        · simp [merge, k.2]
      right_inv := by
        intro ω
        ext k
        by_cases hk : k ∈ C <;> simp [merge, hk] }
  let wC : UC → ℝ := fun u ↦ ∏ k : {k // k ∈ C}, μ k.1 (u k)
  let wCc : UCc → ℝ := fun v ↦ ∏ k : {k // k ∉ C}, μ k.1 (v k)
  have hwC_sum : ∑ u : UC, wC u = 1 := by
    have h := (Fintype.prod_sum (fun (k : {k // k ∈ C}) (a : α k.1) ↦ μ k.1 a)).symm
    rw [Finset.prod_eq_one (fun k _ ↦ hμ_sum k.1)] at h
    exact h
  have hwCc_sum : ∑ v : UCc, wCc v = 1 := by
    have h := (Fintype.prod_sum (fun (k : {k // k ∉ C}) (a : α k.1) ↦ μ k.1 a)).symm
    rw [Finset.prod_eq_one (fun k _ ↦ hμ_sum k.1)] at h
    exact h
  have hweight_merge : ∀ p : UC × UCc, prodWeight μ (merge p) = wC p.1 * wCc p.2 := by
    rintro ⟨u, v⟩
    unfold prodWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k ↦ k ∈ C)]
    congr 1
    · rw [← Finset.prod_coe_sort (Finset.univ.filter (fun k ↦ k ∈ C))]
      refine Fintype.prod_equiv
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
        _ _ (fun x ↦ ?_)
      simp [merge, (Finset.mem_filter.mp x.2).2]
    · rw [← Finset.prod_coe_sort (Finset.univ.filter (fun k ↦ k ∉ C))]
      refine Fintype.prod_equiv
        { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
        _ _ (fun x ↦ ?_)
      simp [merge, (Finset.mem_filter.mp x.2).2]
  let v₀ : UCc := fun k ↦ ω₀ k.1
  let u₀ : UC := fun k ↦ ω₀ k.1
  let A₁ : Finset UC := Finset.univ.filter (fun u ↦ merge (u, v₀) ∈ E₁)
  let A₂ : Finset UCc := Finset.univ.filter (fun v ↦ merge (u₀, v) ∈ E₂)
  have hmem₁ : ∀ (u : UC) (v : UCc), merge (u, v) ∈ E₁ ↔ u ∈ A₁ := by
    intro u v
    simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and]
    apply hE₁
    intro k hk
    simp [merge, hk]
  have hmem₂ : ∀ (u : UC) (v : UCc), merge (u, v) ∈ E₂ ↔ v ∈ A₂ := by
    intro u v
    simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and]
    apply hE₂
    intro k hk
    have hk' : k ∉ C := (Finset.mem_sdiff.mp hk).2
    simp [merge, hk']
  have hsum_rect : ∀ (E : Finset (∀ k : κ, α k)) (S₁ : Finset UC) (S₂ : Finset UCc),
      (∀ u v, merge (u, v) ∈ E ↔ u ∈ S₁ ∧ v ∈ S₂) →
      ∑ ω ∈ E, prodWeight μ ω = (∑ u ∈ S₁, wC u) * (∑ v ∈ S₂, wCc v) := by
    intro E S₁ S₂ hiff
    have hEq : E = (S₁ ×ˢ S₂).map splitEquiv.toEmbedding := by
      ext ω
      constructor
      · intro hω
        rw [Finset.mem_map]
        refine ⟨splitEquiv.symm ω, ?_, splitEquiv.apply_symm_apply ω⟩
        have hm : merge (splitEquiv.symm ω) ∈ E := by
          change splitEquiv (splitEquiv.symm ω) ∈ E
          rw [splitEquiv.apply_symm_apply]
          exact hω
        rw [Finset.mem_product]
        exact (hiff _ _).mp hm
      · intro hω
        rcases Finset.mem_map.mp hω with ⟨⟨u, v⟩, hp, rfl⟩
        rw [Finset.mem_product] at hp
        exact (hiff u v).mpr hp
    rw [hEq, Finset.sum_map]
    simp only [Equiv.coe_toEmbedding]
    have hprod_eq : ∑ p ∈ S₁ ×ˢ S₂, prodWeight μ (splitEquiv p) =
        ∑ p ∈ S₁ ×ˢ S₂, wC p.1 * wCc p.2 := by
      refine Finset.sum_congr rfl (fun p _ ↦ hweight_merge p)
    rw [hprod_eq, Finset.sum_product, ← Finset.sum_mul_sum]
  have hS₁ : ∑ ω ∈ E₁, prodWeight μ ω = ∑ u ∈ A₁, wC u := by
    rw [hsum_rect E₁ A₁ Finset.univ (fun u v ↦ by simp [hmem₁ u v]), hwCc_sum, mul_one]
  have hS₂ : ∑ ω ∈ E₂, prodWeight μ ω = ∑ v ∈ A₂, wCc v := by
    rw [hsum_rect E₂ Finset.univ A₂ (fun u v ↦ by simp [hmem₂ u v]), hwC_sum, one_mul]
  have hS₁₂ : ∑ ω ∈ E₁ ∩ E₂, prodWeight μ ω = (∑ u ∈ A₁, wC u) * (∑ v ∈ A₂, wCc v) :=
    hsum_rect (E₁ ∩ E₂) A₁ A₂ (fun u v ↦ by simp [Finset.mem_inter, hmem₁ u v, hmem₂ u v])
  rw [hS₁₂, hS₁, hS₂]

/-- **Product-Space Asymmetric Lovász Local Lemma (`asymmetric_lll_prod`)**: if each bad event `B i`
on `∀ k : κ, α k` depends only on coordinates `scope i : Finset κ` and satisfies the asymmetric
LLL bound with respect to scope overlap `prodDep scope`, then all bad events are simultaneously
avoided with probability at least `∏ i : ι, (1 - x i) > 0`. -/
theorem asymmetric_lll_prod {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    {α : κ → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (μ : ∀ k : κ, α k → ℝ)
    (hμ_nonneg : ∀ (k : κ) (a : α k), 0 ≤ μ k a)
    (hμ_sum : ∀ k : κ, ∑ a : α k, μ k a = 1)
    (B : ι → Finset (∀ k : κ, α k)) (scope : ι → Finset κ)
    (hscope : ∀ i : ι, DependsOnlyOn (scope i) (B i))
    (x : ι → ℝ) (hx : ∀ i : ι, 0 ≤ x i ∧ x i < 1)
    (hlll : ∀ i : ι, finProb (prodWeight μ) (B i) ≤
      x i * ∏ j ∈ Finset.univ.filter (prodDep scope i), (1 - x j)) :
    ∏ i : ι, (1 - x i) ≤ finProb (prodWeight μ) (avoidSet B Finset.univ) ∧
      0 < ∏ i : ι, (1 - x i) ∧
      (∃ ω : ∀ k : κ, α k, ∀ i : ι, ω ∉ B i) := by
  have hpos : 0 < ∑ ω : (∀ k : κ, α k), prodWeight μ ω := by
    rw [sum_prodWeight_eq_one μ hμ_sum]
    exact zero_lt_one
  apply lopsided_lll_finite (prodWeight μ) (prodWeight_nonneg μ hμ_nonneg) hpos B (prodDep scope) x hx
  intro i S hiS hS_indep
  have havoid_dep : DependsOnlyOn (Finset.univ \ scope i) (avoidSet B S) := by
    intro ω₁ ω₂ hagree
    simp only [mem_avoidSet]
    refine forall₂_congr (fun j hj ↦ not_congr ?_)
    have hij : i ≠ j := fun hEq ↦ hiS (hEq ▸ hj)
    have hdisj : Disjoint (scope i) (scope j) := by
      by_contra hnd
      exact hS_indep j hj ⟨hij, hnd⟩
    apply hscope j
    intro k hk
    apply hagree k
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ k, Finset.disjoint_right.mp hdisj hk⟩
  rw [prodWeight_inter_eq_mul μ hμ_sum (scope i) (B i) (avoidSet B S) (hscope i) havoid_dep]
  have hBi := hlll i
  rw [finProb_prodWeight_eq_sum μ hμ_sum] at hBi
  exact mul_le_mul_of_nonneg_right hBi
    (Finset.sum_nonneg (fun ω _ ↦ prodWeight_nonneg μ hμ_nonneg ω))

/-- Conditional distribution upper bound on finite product probability spaces via Lopsided LLL. -/
theorem asymmetric_lll_prod_cond_le {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    {α : κ → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    (μ : ∀ k : κ, α k → ℝ)
    (hμ_nonneg : ∀ (k : κ) (a : α k), 0 ≤ μ k a)
    (hμ_sum : ∀ k : κ, ∑ a : α k, μ k a = 1)
    (B : ι → Finset (∀ k : κ, α k)) (scope : ι → Finset κ)
    (hscope : ∀ i : ι, DependsOnlyOn (scope i) (B i))
    (x : ι → ℝ) (hx : ∀ i : ι, 0 ≤ x i ∧ x i < 1)
    (hlll : ∀ i : ι, finProb (prodWeight μ) (B i) ≤
      x i * ∏ j ∈ Finset.univ.filter (prodDep scope i), (1 - x j))
    (E : Finset (∀ k : κ, α k)) (scopeE : Finset κ) (hscopeE : DependsOnlyOn scopeE E) :
    let N_E := Finset.univ.filter (fun j : ι ↦ ¬ Disjoint scopeE (scope j))
    ∑ ω ∈ E ∩ avoidSet B Finset.univ, prodWeight μ ω ≤
      (finProb (prodWeight μ) E / ∏ j ∈ N_E, (1 - x j)) *
        ∑ ω ∈ avoidSet B Finset.univ, prodWeight μ ω := by
  intro N_E
  have hpos : 0 < ∑ ω : (∀ k : κ, α k), prodWeight μ ω := by
    rw [sum_prodWeight_eq_one μ hμ_sum]
    exact zero_lt_one
  have hlop : ∀ (i : ι) (S : Finset ι), i ∉ S → (∀ j ∈ S, ¬ prodDep scope i j) →
      ∑ ω ∈ B i ∩ avoidSet B S, prodWeight μ ω ≤
        (x i * ∏ j ∈ Finset.univ.filter (prodDep scope i), (1 - x j)) *
          ∑ ω ∈ avoidSet B S, prodWeight μ ω := by
    intro i S hiS hS_indep
    have havoid_dep : DependsOnlyOn (Finset.univ \ scope i) (avoidSet B S) := by
      intro ω₁ ω₂ hagree
      simp only [mem_avoidSet]
      refine forall₂_congr (fun j hj ↦ not_congr ?_)
      have hij : i ≠ j := fun hEq ↦ hiS (hEq ▸ hj)
      have hdisj : Disjoint (scope i) (scope j) := by
        by_contra hnd
        exact hS_indep j hj ⟨hij, hnd⟩
      apply hscope j
      intro k hk
      apply hagree k
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ k, Finset.disjoint_right.mp hdisj hk⟩
    rw [prodWeight_inter_eq_mul μ hμ_sum (scope i) (B i) (avoidSet B S) (hscope i) havoid_dep]
    have hBi := hlll i
    rw [finProb_prodWeight_eq_sum μ hμ_sum] at hBi
    exact mul_le_mul_of_nonneg_right hBi
      (Finset.sum_nonneg (fun ω _ ↦ prodWeight_nonneg μ hμ_nonneg ω))
  apply lopsided_lll_cond_le (prodWeight μ) (prodWeight_nonneg μ hμ_nonneg) hpos
    B (prodDep scope) x hx hlop E N_E (finProb (prodWeight μ) E)
  have havoid_E : DependsOnlyOn (Finset.univ \ scopeE) (avoidSet B (Finset.univ \ N_E)) := by
    intro ω₁ ω₂ hagree
    simp only [mem_avoidSet]
    refine forall₂_congr (fun j hj ↦ not_congr ?_)
    have hj_not : j ∉ N_E := (Finset.mem_sdiff.mp hj).2
    have hdisj : Disjoint scopeE (scope j) := by
      by_contra hnd
      exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnd⟩)
    apply hscope j
    intro k hk
    apply hagree k
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ k, Finset.disjoint_right.mp hdisj hk⟩
  rw [prodWeight_inter_eq_mul μ hμ_sum scopeE E _ hscopeE havoid_E,
    finProb_prodWeight_eq_sum μ hμ_sum]

/- Section 2: Lu–Székely Negative-Dependency Lemma on Uniform Random Injections -/

/-- Canonical atomic event on `D ↪ U` fixing the restriction to `S₀ : Finset D` to equal `π₀`. -/
noncomputable def atomEvent {D U : Type*} [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U]
    (S₀ : Finset D) (π₀ : {a // a ∈ S₀} ↪ U) : Finset (D ↪ U) :=
  Finset.univ.filter (fun φ ↦ ∀ a : {a // a ∈ S₀}, φ a.1 = π₀ a)

@[simp]
theorem mem_atomEvent {D U : Type*} [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U]
    {S₀ : Finset D} {π₀ : {a // a ∈ S₀} ↪ U} {φ : D ↪ U} :
    φ ∈ atomEvent S₀ π₀ ↔ ∀ a : {a // a ∈ S₀}, φ a.1 = π₀ a := by
  simp [atomEvent]

/-- Restriction of an injection `φ : D ↪ U` to a finite subset `S₀ : Finset D`. -/
def resEmbedding {D U : Type*} (S₀ : Finset D) (φ : D ↪ U) : {a // a ∈ S₀} ↪ U :=
  ⟨fun a ↦ φ a.1, fun _ _ h ↦ Subtype.ext (φ.injective h)⟩

theorem mem_atomEvent_iff_resEmbedding {D U : Type*} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U]
    {S₀ : Finset D} {π₀ : {a // a ∈ S₀} ↪ U} {φ : D ↪ U} :
    φ ∈ atomEvent S₀ π₀ ↔ resEmbedding S₀ φ = π₀ := by
  rw [mem_atomEvent, Function.Embedding.ext_iff]
  rfl

/-- Existence of a switching permutation `σ : Equiv.Perm U` depending only on `(π₀, π')`
that maps `π₀ a ↦ π' a` for `a ∈ S₀`, sends `im(π') \ im(π₀)` into `im(π₀)`,
and fixes every `u ∉ im(π₀) ∪ im(π')`. -/
theorem exists_switchPerm {D U : Type*} [Fintype U] [DecidableEq U]
    {S₀ : Finset D} (π₀ π' : {a // a ∈ S₀} ↪ U) :
    ∃ σ : Equiv.Perm U,
      (∀ a : {a // a ∈ S₀}, σ (π₀ a) = π' a) ∧
      (∀ u : U, u ∉ Finset.univ.image (fun a ↦ π₀ a) →
        u ∈ Finset.univ.image (fun a ↦ π' a) →
        σ u ∈ Finset.univ.image (fun a ↦ π₀ a)) ∧
      (∀ u : U, u ∉ Finset.univ.image (fun a ↦ π₀ a) →
        u ∉ Finset.univ.image (fun a ↦ π' a) → σ u = u) := by
  classical
  let I₀ : Finset U := Finset.univ.image (fun a : {a // a ∈ S₀} ↦ π₀ a)
  let I' : Finset U := Finset.univ.image (fun a : {a // a ∈ S₀} ↦ π' a)
  have hI₀_card : I₀.card = Fintype.card {a // a ∈ S₀} := by
    rw [Finset.card_image_of_injective Finset.univ π₀.injective, Finset.card_univ]
  have hI'_card : I'.card = Fintype.card {a // a ∈ S₀} := by
    rw [Finset.card_image_of_injective Finset.univ π'.injective, Finset.card_univ]
  have hsdiff_card : (I' \ I₀).card = (I₀ \ I').card := by
    have h1 := Finset.card_sdiff_add_card_inter I' I₀
    have h2 := Finset.card_sdiff_add_card_inter I₀ I'
    rw [Finset.inter_comm I' I₀] at h1
    omega
  have heq_fintype : Fintype.card {u // u ∈ I' \ I₀} = Fintype.card {u // u ∈ I₀ \ I'} := by
    rw [Fintype.card_coe, Fintype.card_coe, hsdiff_card]
  let eDiff : {u // u ∈ I' \ I₀} ≃ {u // u ∈ I₀ \ I'} := Fintype.equivOfCardEq heq_fintype
  let f : U → U := fun u ↦
    if hu₀ : u ∈ I₀ then
      π' (Finset.mem_image.mp hu₀).choose
    else if hu' : u ∈ I' then
      (eDiff ⟨u, Finset.mem_sdiff.mpr ⟨hu', hu₀⟩⟩).1
    else
      u
  have hf_mem_I' : ∀ (u : U) (hu₀ : u ∈ I₀), f u ∈ I' := by
    intro u hu₀
    simp only [f, dif_pos hu₀]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hf_sdiff : ∀ (u : U), u ∉ I₀ → u ∈ I' → f u ∈ I₀ ∧ f u ∉ I' := by
    intro u hu₀ hu'
    simp only [f, dif_neg hu₀, dif_pos hu']
    exact Finset.mem_sdiff.mp (eDiff ⟨u, Finset.mem_sdiff.mpr ⟨hu', hu₀⟩⟩).2
  have hf_outside : ∀ (u : U), u ∉ I₀ → u ∉ I' → f u = u := by
    intro u hu₀ hu'
    simp [f, dif_neg hu₀, dif_neg hu']
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ hfeq
    by_cases h₁₀ : u₁ ∈ I₀
    · have hfu₁_I' : f u₁ ∈ I' := hf_mem_I' u₁ h₁₀
      by_cases h₂₀ : u₂ ∈ I₀
      · simp only [f, dif_pos h₁₀, dif_pos h₂₀] at hfeq
        have hch := π'.injective hfeq
        have hu₁_eq : π₀ (Finset.mem_image.mp h₁₀).choose = u₁ :=
          (Finset.mem_image.mp h₁₀).choose_spec.2
        have hu₂_eq : π₀ (Finset.mem_image.mp h₂₀).choose = u₂ :=
          (Finset.mem_image.mp h₂₀).choose_spec.2
        rw [← hu₁_eq, ← hu₂_eq, hch]
      · by_cases h₂' : u₂ ∈ I'
        · exfalso
          exact (hf_sdiff u₂ h₂₀ h₂').2 (hfeq ▸ hfu₁_I')
        · exfalso
          rw [hf_outside u₂ h₂₀ h₂'] at hfeq
          exact h₂' (hfeq ▸ hfu₁_I')
    · by_cases h₁' : u₁ ∈ I'
      · have hfu₁ := hf_sdiff u₁ h₁₀ h₁'
        by_cases h₂₀ : u₂ ∈ I₀
        · exfalso
          exact hfu₁.2 (hfeq.symm ▸ hf_mem_I' u₂ h₂₀)
        · by_cases h₂' : u₂ ∈ I'
          · simp only [f, dif_neg h₁₀, dif_pos h₁', dif_neg h₂₀, dif_pos h₂'] at hfeq
            have hsub := eDiff.injective (Subtype.ext hfeq)
            exact congrArg Subtype.val hsub
          · exfalso
            rw [hf_outside u₂ h₂₀ h₂'] at hfeq
            exact h₂₀ (hfeq ▸ hfu₁.1)
      · rw [hf_outside u₁ h₁₀ h₁'] at hfeq
        by_cases h₂₀ : u₂ ∈ I₀
        · exfalso
          exact h₁' (hfeq.symm ▸ hf_mem_I' u₂ h₂₀)
        · by_cases h₂' : u₂ ∈ I'
          · exfalso
            exact h₁₀ (hfeq.symm ▸ (hf_sdiff u₂ h₂₀ h₂').1)
          · rw [hf_outside u₂ h₂₀ h₂'] at hfeq
            exact hfeq
  let σ : Equiv.Perm U :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro a
    have ha_mem : π₀ a ∈ I₀ := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    change f (π₀ a) = π' a
    simp only [f, dif_pos ha_mem]
    have hch : π₀ (Finset.mem_image.mp ha_mem).choose = π₀ a :=
      (Finset.mem_image.mp ha_mem).choose_spec.2
    rw [π₀.injective hch]
  · intro u hu₀ hu'
    exact (hf_sdiff u hu₀ hu').1
  · intro u hu₀ hu'
    exact hf_outside u hu₀ hu'

/-- Canonical switching permutation `σ_{π₀, π'} : Equiv.Perm U`. -/
noncomputable def switchPerm {D U : Type*} [Fintype U] [DecidableEq U]
    {S₀ : Finset D} (π₀ π' : {a // a ∈ S₀} ↪ U) : Equiv.Perm U :=
  (exists_switchPerm π₀ π').choose

theorem switchPerm_apply_pi₀ {D U : Type*} [Fintype U] [DecidableEq U]
    {S₀ : Finset D} (π₀ π' : {a // a ∈ S₀} ↪ U) (a : {a // a ∈ S₀}) :
    switchPerm π₀ π' (π₀ a) = π' a :=
  (exists_switchPerm π₀ π').choose_spec.1 a

theorem switchPerm_mem_image_of_sdiff {D U : Type*} [Fintype U] [DecidableEq U]
    {S₀ : Finset D} (π₀ π' : {a // a ∈ S₀} ↪ U) {u : U}
    (hu₀ : u ∉ Finset.univ.image (fun a ↦ π₀ a))
    (hu' : u ∈ Finset.univ.image (fun a ↦ π' a)) :
    switchPerm π₀ π' u ∈ Finset.univ.image (fun a ↦ π₀ a) :=
  (exists_switchPerm π₀ π').choose_spec.2.1 u hu₀ hu'

theorem switchPerm_eq_self_of_notMem {D U : Type*} [Fintype U] [DecidableEq U]
    {S₀ : Finset D} (π₀ π' : {a // a ∈ S₀} ↪ U) {u : U}
    (hu₀ : u ∉ Finset.univ.image (fun a ↦ π₀ a))
    (hu' : u ∉ Finset.univ.image (fun a ↦ π' a)) :
    switchPerm π₀ π' u = u :=
  (exists_switchPerm π₀ π').choose_spec.2.2 u hu₀ hu'

/-- Exact symmetry identity on `D ↪ U`:
`(atomEvent S₀ π₀).card * Fintype.card ({a // a ∈ S₀} ↪ U) = Fintype.card (D ↪ U)`. -/
theorem atomEvent_card_mul {D U : Type*} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U]
    (S₀ : Finset D) (π₀ : {a // a ∈ S₀} ↪ U) :
    (atomEvent S₀ π₀).card * Fintype.card ({a // a ∈ S₀} ↪ U) = Fintype.card (D ↪ U) := by
  let P := atomEvent S₀ π₀ ×ˢ (Finset.univ : Finset ({a // a ∈ S₀} ↪ U))
  let Φ : (D ↪ U) × ({a // a ∈ S₀} ↪ U) → (D ↪ U) :=
    fun p ↦ p.1.trans (switchPerm π₀ p.2).toEmbedding
  have hΦ_inj : Set.InjOn Φ ↑P := by
    rintro ⟨φ₁, π₁⟩ h₁ ⟨φ₂, π₂⟩ h₂ hEq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have hπ : π₁ = π₂ := by
      ext a
      have h1a : Φ (φ₁, π₁) a.1 = π₁ a := by
        change switchPerm π₀ π₁ (φ₁ a.1) = π₁ a
        rw [(mem_atomEvent.mp h₁.1) a, switchPerm_apply_pi₀]
      have h2a : Φ (φ₂, π₂) a.1 = π₂ a := by
        change switchPerm π₀ π₂ (φ₂ a.1) = π₂ a
        rw [(mem_atomEvent.mp h₂.1) a, switchPerm_apply_pi₀]
      rw [← h1a, ← h2a, hEq]
    subst hπ
    have hφ : φ₁ = φ₂ := by
      ext d
      have hd : switchPerm π₀ π₁ (φ₁ d) = switchPerm π₀ π₁ (φ₂ d) :=
        congrArg (fun ψ : D ↪ U ↦ ψ d) hEq
      exact (switchPerm π₀ π₁).injective hd
    subst hφ
    rfl
  have hle₁ : P.card ≤ (Finset.univ : Finset (D ↪ U)).card :=
    Finset.card_le_card_of_injOn Φ (fun _ _ ↦ Finset.mem_univ _) hΦ_inj
  let Ψ : (D ↪ U) → (D ↪ U) × ({a // a ∈ S₀} ↪ U) :=
    fun ψ ↦ (ψ.trans (switchPerm π₀ (resEmbedding S₀ ψ)).symm.toEmbedding, resEmbedding S₀ ψ)
  have hΨ_mem : ∀ ψ ∈ (Finset.univ : Finset (D ↪ U)), Ψ ψ ∈ P := by
    intro ψ _
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    rw [mem_atomEvent]
    intro a
    change (switchPerm π₀ (resEmbedding S₀ ψ)).symm (ψ a.1) = π₀ a
    have happ : switchPerm π₀ (resEmbedding S₀ ψ) (π₀ a) = ψ a.1 :=
      switchPerm_apply_pi₀ π₀ (resEmbedding S₀ ψ) a
    rw [← happ, Equiv.symm_apply_apply]
  have hΨ_inj : Set.InjOn Ψ ↑(Finset.univ : Finset (D ↪ U)) := by
    intro ψ₁ _ ψ₂ _ hEq
    have hπ : resEmbedding S₀ ψ₁ = resEmbedding S₀ ψ₂ := congrArg Prod.snd hEq
    have hφ : ψ₁.trans (switchPerm π₀ (resEmbedding S₀ ψ₁)).symm.toEmbedding =
        ψ₂.trans (switchPerm π₀ (resEmbedding S₀ ψ₂)).symm.toEmbedding := congrArg Prod.fst hEq
    rw [hπ] at hφ
    ext d
    have hd : (switchPerm π₀ (resEmbedding S₀ ψ₂)).symm (ψ₁ d) =
        (switchPerm π₀ (resEmbedding S₀ ψ₂)).symm (ψ₂ d) :=
      congrArg (fun η : D ↪ U ↦ η d) hφ
    exact (switchPerm π₀ (resEmbedding S₀ ψ₂)).symm.injective hd
  have hle₂ : (Finset.univ : Finset (D ↪ U)).card ≤ P.card :=
    Finset.card_le_card_of_injOn Ψ hΨ_mem hΨ_inj
  have heq : P.card = (Finset.univ : Finset (D ↪ U)).card := le_antisymm hle₁ hle₂
  simpa [P, Finset.card_product, Finset.card_univ] using heq

/-- **Lu–Székely's Inequality (`lu_szekely_ineq`)**: for any canonical atomic event
`atomEvent S₀ π₀` and any finite family `(S_fam j, π_fam j)` (`j ∈ J`) whose domains and ranges
are all disjoint from `S₀` and `im(π₀)` respectively, conditioning on avoiding all
`atomEvent (S_fam j) (π_fam j)` (`j ∈ J`) can only decrease (never increase) the probability of
`atomEvent S₀ π₀`. -/
theorem lu_szekely_ineq {D U ι : Type*} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U]
    (S₀ : Finset D) (π₀ : {a // a ∈ S₀} ↪ U)
    (J : Finset ι) (S_fam : ι → Finset D) (π_fam : ∀ j : ι, {a // a ∈ S_fam j} ↪ U)
    (hDom : ∀ j ∈ J, Disjoint S₀ (S_fam j))
    (hRan : ∀ j ∈ J, Disjoint (Finset.univ.image (fun a ↦ π₀ a))
      (Finset.univ.image (fun b ↦ π_fam j b))) :
    ((atomEvent S₀ π₀ ∩ avoidSet (fun j ↦ atomEvent (S_fam j) (π_fam j)) J).card : ℝ) *
      (Fintype.card (D ↪ U) : ℝ) ≤
      ((atomEvent S₀ π₀).card : ℝ) *
        ((avoidSet (fun j ↦ atomEvent (S_fam j) (π_fam j)) J).card : ℝ) := by
  let Avoid := avoidSet (fun j ↦ atomEvent (S_fam j) (π_fam j)) J
  let I₀ : Finset U := Finset.univ.image (fun a ↦ π₀ a)
  let Q := (atomEvent S₀ π₀ ∩ Avoid) ×ˢ (Finset.univ : Finset ({a // a ∈ S₀} ↪ U))
  let Φ : (D ↪ U) × ({a // a ∈ S₀} ↪ U) → (D ↪ U) :=
    fun p ↦ p.1.trans (switchPerm π₀ p.2).toEmbedding
  have hΦ_avoid : ∀ p ∈ Q, Φ p ∈ Avoid := by
    rintro ⟨φ, π'⟩ hp
    rw [Finset.mem_product, Finset.mem_inter] at hp
    rcases hp with ⟨⟨hφ_atom, hφ_avoid⟩, _⟩
    rw [mem_avoidSet] at hφ_avoid ⊢
    intro j hj hmem_j
    rw [mem_atomEvent] at hmem_j
    apply hφ_avoid j hj
    rw [mem_atomEvent]
    intro b
    have hσ_eq : switchPerm π₀ π' (φ b.1) = π_fam j b := hmem_j b
    have hb_not_I₀ : φ b.1 ∉ I₀ := by
      intro hbI₀
      rcases Finset.mem_image.mp hbI₀ with ⟨a, _, ha_eq⟩
      have hφa : φ a.1 = π₀ a := (mem_atomEvent.mp hφ_atom) a
      have hba : a.1 = b.1 := φ.injective (hφa.trans ha_eq)
      exact Finset.disjoint_left.mp (hDom j hj) a.2 (hba ▸ b.2)
    have hb_not_I' : φ b.1 ∉ Finset.univ.image (fun a ↦ π' a) := by
      intro hbI'
      have hσ_in_I₀ : switchPerm π₀ π' (φ b.1) ∈ I₀ :=
        switchPerm_mem_image_of_sdiff π₀ π' hb_not_I₀ hbI'
      rw [hσ_eq] at hσ_in_I₀
      have hb_in_Ij : π_fam j b ∈ Finset.univ.image (fun c ↦ π_fam j c) :=
        Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
      exact Finset.disjoint_left.mp (hRan j hj) hσ_in_I₀ hb_in_Ij
    have hfix : switchPerm π₀ π' (φ b.1) = φ b.1 :=
      switchPerm_eq_self_of_notMem π₀ π' hb_not_I₀ hb_not_I'
    exact hfix.symm.trans hσ_eq
  have hΦ_inj : Set.InjOn Φ ↑Q := by
    rintro ⟨φ₁, π₁⟩ h₁ ⟨φ₂, π₂⟩ h₂ hEq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_inter] at h₁ h₂
    have hπ : π₁ = π₂ := by
      ext a
      have h1a : Φ (φ₁, π₁) a.1 = π₁ a := by
        change switchPerm π₀ π₁ (φ₁ a.1) = π₁ a
        rw [(mem_atomEvent.mp h₁.1.1) a, switchPerm_apply_pi₀]
      have h2a : Φ (φ₂, π₂) a.1 = π₂ a := by
        change switchPerm π₀ π₂ (φ₂ a.1) = π₂ a
        rw [(mem_atomEvent.mp h₂.1.1) a, switchPerm_apply_pi₀]
      rw [← h1a, ← h2a, hEq]
    subst hπ
    have hφ : φ₁ = φ₂ := by
      ext d
      have hd : switchPerm π₀ π₁ (φ₁ d) = switchPerm π₀ π₁ (φ₂ d) :=
        congrArg (fun ψ : D ↪ U ↦ ψ d) hEq
      exact (switchPerm π₀ π₁).injective hd
    subst hφ
    rfl
  have hcard_le : Q.card ≤ Avoid.card :=
    Finset.card_le_card_of_injOn Φ hΦ_avoid hΦ_inj
  rw [Finset.card_product, Finset.card_univ] at hcard_le
  have hmul : (atomEvent S₀ π₀ ∩ Avoid).card * Fintype.card (D ↪ U) ≤
      (atomEvent S₀ π₀).card * Avoid.card := by
    rw [← atomEvent_card_mul S₀ π₀]
    calc
      (atomEvent S₀ π₀ ∩ Avoid).card *
          ((atomEvent S₀ π₀).card * Fintype.card ({a // a ∈ S₀} ↪ U))
          = (atomEvent S₀ π₀).card *
              ((atomEvent S₀ π₀ ∩ Avoid).card * Fintype.card ({a // a ∈ S₀} ↪ U)) := by ring
      _ ≤ (atomEvent S₀ π₀).card * Avoid.card := Nat.mul_le_mul_left _ hcard_le
  exact_mod_cast hmul

/-- Canonical domain-or-range overlap dependency relation for atomic events on `D ↪ U`. -/
def injDep {D U ι : Type*} [DecidableEq D] [DecidableEq U]
    (S_fam : ι → Finset D) (π_fam : ∀ i : ι, {a // a ∈ S_fam i} ↪ U) (i j : ι) : Prop :=
  i ≠ j ∧
    (¬ Disjoint (S_fam i) (S_fam j) ∨
      ¬ Disjoint (Finset.univ.image (fun a ↦ π_fam i a))
        (Finset.univ.image (fun b ↦ π_fam j b)))

instance injDep_decidableRel {D U ι : Type*} [DecidableEq D] [DecidableEq U] [DecidableEq ι]
    (S_fam : ι → Finset D) (π_fam : ∀ i : ι, {a // a ∈ S_fam i} ↪ U) :
    DecidableRel (injDep S_fam π_fam) := by
  intro i j
  unfold injDep
  infer_instance

theorem injDep_disjoint {D U ι : Type*} [DecidableEq D] [DecidableEq U]
    (S_fam : ι → Finset D) (π_fam : ∀ i : ι, {a // a ∈ S_fam i} ↪ U)
    (i j : ι) (hij : i ≠ j) (hnot : ¬ injDep S_fam π_fam i j) :
    Disjoint (S_fam i) (S_fam j) ∧
      Disjoint (Finset.univ.image (fun a ↦ π_fam i a))
        (Finset.univ.image (fun b ↦ π_fam j b)) := by
  refine ⟨?_, ?_⟩
  · by_contra hnd
    exact hnot ⟨hij, Or.inl hnd⟩
  · by_contra hnr
    exact hnot ⟨hij, Or.inr hnr⟩

theorem finProb_uniform_atomEvent {D U : Type*} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] (hcard : Fintype.card D ≤ Fintype.card U)
    (S₀ : Finset D) (π₀ : {a // a ∈ S₀} ↪ U) :
    finProb (fun _ : D ↪ U ↦ (1 : ℝ)) (atomEvent S₀ π₀) =
      (1 : ℝ) / (Fintype.card ({a // a ∈ S₀} ↪ U) : ℝ) := by
  have hne : Nonempty (D ↪ U) := Function.Embedding.nonempty_of_card_le hcard
  have hpos_nat : 0 < Fintype.card (D ↪ U) := Fintype.card_pos
  have hpos : (0 : ℝ) < (Fintype.card (D ↪ U) : ℝ) := Nat.cast_pos.mpr hpos_nat
  have hmul_nat := atomEvent_card_mul S₀ π₀
  have hsub_pos_nat : 0 < Fintype.card ({a // a ∈ S₀} ↪ U) := by
    by_contra h0
    have hzero : Fintype.card ({a // a ∈ S₀} ↪ U) = 0 := by omega
    rw [hzero, mul_zero] at hmul_nat
    omega
  have hsub_pos : (0 : ℝ) < (Fintype.card ({a // a ∈ S₀} ↪ U) : ℝ) :=
    Nat.cast_pos.mpr hsub_pos_nat
  have hmul_real : ((atomEvent S₀ π₀).card : ℝ) * (Fintype.card ({a // a ∈ S₀} ↪ U) : ℝ) =
      (Fintype.card (D ↪ U) : ℝ) := by exact_mod_cast hmul_nat
  unfold finProb
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  rw [div_eq_div_iff (ne_of_gt hpos) (ne_of_gt hsub_pos), one_mul, hmul_real]

/-- **Lu–Székely Negative-Dependency LLL on Uniform Random Injections (`lu_szekely_injection_lll`)**:
given `Fintype.card D ≤ Fintype.card U`, a finite collection of canonical atomic bad events
`atomEvent (S_fam i) (π_fam i)` (`i : ι`), and any dependency relation `dep` capturing domain or
range overlaps, if the LLL condition holds with weights `x : ι → ℝ`, then there exists an
injection `φ : D ↪ U` avoiding every atomic bad event, and the uniform avoidance fraction is at
least `∏ i : ι, (1 - x i) > 0`. -/
theorem lu_szekely_injection_lll {D U ι : Type*} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card D ≤ Fintype.card U)
    (S_fam : ι → Finset D) (π_fam : ∀ i : ι, {a // a ∈ S_fam i} ↪ U)
    (dep : ι → ι → Prop) [DecidableRel dep]
    (hdep : ∀ i j : ι, i ≠ j → ¬ dep i j →
      Disjoint (S_fam i) (S_fam j) ∧
        Disjoint (Finset.univ.image (fun a ↦ π_fam i a))
          (Finset.univ.image (fun b ↦ π_fam j b)))
    (x : ι → ℝ) (hx : ∀ i : ι, 0 ≤ x i ∧ x i < 1)
    (hlll : ∀ i : ι,
      ((atomEvent (S_fam i) (π_fam i)).card : ℝ) / (Fintype.card (D ↪ U) : ℝ) ≤
        x i * ∏ j ∈ Finset.univ.filter (dep i), (1 - x j)) :
    let B := fun i : ι ↦ atomEvent (S_fam i) (π_fam i)
    ∏ i : ι, (1 - x i) ≤ finProb (fun _ : D ↪ U ↦ (1 : ℝ)) (avoidSet B Finset.univ) ∧
      0 < ∏ i : ι, (1 - x i) ∧
      (∃ φ : D ↪ U, ∀ i : ι, φ ∉ atomEvent (S_fam i) (π_fam i)) := by
  intro B
  have hne : Nonempty (D ↪ U) := Function.Embedding.nonempty_of_card_le hcard
  have hcard_pos : (0 : ℝ) < (Fintype.card (D ↪ U) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hμ_pos : 0 < ∑ _φ : D ↪ U, (1 : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    exact hcard_pos
  apply lopsided_lll_finite (fun _ : D ↪ U ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) hμ_pos B dep x hx
  intro i S hiS hS_indep
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hDom : ∀ j ∈ S, Disjoint (S_fam i) (S_fam j) := by
    intro j hj
    have hij : i ≠ j := fun hEq ↦ hiS (hEq ▸ hj)
    exact (hdep i j hij (hS_indep j hj)).1
  have hRan : ∀ j ∈ S, Disjoint (Finset.univ.image (fun a ↦ π_fam i a))
      (Finset.univ.image (fun b ↦ π_fam j b)) := by
    intro j hj
    have hij : i ≠ j := fun hEq ↦ hiS (hEq ▸ hj)
    exact (hdep i j hij (hS_indep j hj)).2
  have hlu := lu_szekely_ineq (S_fam i) (π_fam i) S S_fam π_fam hDom hRan
  have hdiv : ((B i ∩ avoidSet B S).card : ℝ) ≤
      (((B i).card : ℝ) / (Fintype.card (D ↪ U) : ℝ)) * ((avoidSet B S).card : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hcard_pos]
    exact hlu
  exact le_trans hdiv (mul_le_mul_of_nonneg_right (hlll i) (Nat.cast_nonneg _))

/-- Conditional probability upper bound for an additional canonical atomic event `atomEvent S_E π_E`
on `D ↪ U` conditioned on avoiding all bad atomic events `atomEvent (S_fam i) (π_fam i)`. -/
theorem lu_szekely_injection_cond_le {D U ι : Type*} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card D ≤ Fintype.card U)
    (S_fam : ι → Finset D) (π_fam : ∀ i : ι, {a // a ∈ S_fam i} ↪ U)
    (dep : ι → ι → Prop) [DecidableRel dep]
    (hdep : ∀ i j : ι, i ≠ j → ¬ dep i j →
      Disjoint (S_fam i) (S_fam j) ∧
        Disjoint (Finset.univ.image (fun a ↦ π_fam i a))
          (Finset.univ.image (fun b ↦ π_fam j b)))
    (x : ι → ℝ) (hx : ∀ i : ι, 0 ≤ x i ∧ x i < 1)
    (hlll : ∀ i : ι,
      ((atomEvent (S_fam i) (π_fam i)).card : ℝ) / (Fintype.card (D ↪ U) : ℝ) ≤
        x i * ∏ j ∈ Finset.univ.filter (dep i), (1 - x j))
    (S_E : Finset D) (π_E : {a // a ∈ S_E} ↪ U) (N_E : Finset ι)
    (hNE : ∀ j ∈ Finset.univ \ N_E,
      Disjoint S_E (S_fam j) ∧
        Disjoint (Finset.univ.image (fun a ↦ π_E a))
          (Finset.univ.image (fun b ↦ π_fam j b))) :
    let B := fun i : ι ↦ atomEvent (S_fam i) (π_fam i)
    ((atomEvent S_E π_E ∩ avoidSet B Finset.univ).card : ℝ) ≤
      ((((atomEvent S_E π_E).card : ℝ) / (Fintype.card (D ↪ U) : ℝ)) /
        ∏ j ∈ N_E, (1 - x j)) * ((avoidSet B Finset.univ).card : ℝ) := by
  intro B
  have hne : Nonempty (D ↪ U) := Function.Embedding.nonempty_of_card_le hcard
  have hcard_pos : (0 : ℝ) < (Fintype.card (D ↪ U) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hμ_pos : 0 < ∑ _φ : D ↪ U, (1 : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    exact hcard_pos
  have hlop : ∀ (i : ι) (S : Finset ι), i ∉ S → (∀ j ∈ S, ¬ dep i j) →
      ∑ ω ∈ B i ∩ avoidSet B S, (1 : ℝ) ≤
        (x i * ∏ j ∈ Finset.univ.filter (dep i), (1 - x j)) * ∑ ω ∈ avoidSet B S, (1 : ℝ) := by
    intro i S hiS hS_indep
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hDom : ∀ j ∈ S, Disjoint (S_fam i) (S_fam j) :=
      fun j hj ↦ (hdep i j (fun hEq ↦ hiS (hEq ▸ hj)) (hS_indep j hj)).1
    have hRan : ∀ j ∈ S, Disjoint (Finset.univ.image (fun a ↦ π_fam i a))
        (Finset.univ.image (fun b ↦ π_fam j b)) :=
      fun j hj ↦ (hdep i j (fun hEq ↦ hiS (hEq ▸ hj)) (hS_indep j hj)).2
    have hlu := lu_szekely_ineq (S_fam i) (π_fam i) S S_fam π_fam hDom hRan
    have hdiv : ((B i ∩ avoidSet B S).card : ℝ) ≤
        (((B i).card : ℝ) / (Fintype.card (D ↪ U) : ℝ)) * ((avoidSet B S).card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcard_pos]
      exact hlu
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (hlll i) (Nat.cast_nonneg _))
  have hE_cond : ∑ ω ∈ atomEvent S_E π_E ∩ avoidSet B (Finset.univ \ N_E), (1 : ℝ) ≤
      (((atomEvent S_E π_E).card : ℝ) / (Fintype.card (D ↪ U) : ℝ)) *
        ∑ ω ∈ avoidSet B (Finset.univ \ N_E), (1 : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hluE := lu_szekely_ineq S_E π_E (Finset.univ \ N_E) S_fam π_fam
      (fun j hj ↦ (hNE j hj).1) (fun j hj ↦ (hNE j hj).2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hcard_pos]
    exact hluE
  have hres := lopsided_lll_cond_le (fun _ : D ↪ U ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) hμ_pos
    B dep x hx hlop (atomEvent S_E π_E) N_E
    (((atomEvent S_E π_E).card : ℝ) / (Fintype.card (D ↪ U) : ℝ)) hE_cond
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hres

/- Section 3: Park–Pham Fragment Cover Lemma & Quantitative Threshold Iteration -/

/-- Collection of all `(S, W)`-fragments `{S' \ W | S' ∈ ℋ ∧ S' ⊆ S ∪ W}` (`arXiv:2203.17207`,
Section 2.1). -/
def fragCandidates {α : Type*} [DecidableEq α]
    (ℋ : Finset (Finset α)) (W S : Finset α) : Finset (Finset α) :=
  (ℋ.filter (fun S' ↦ S' ⊆ S ∪ W)).image (fun S' ↦ S' \ W)

/-- Canonical minimum-cardinality `(S, W)`-fragment `T(S, W)` (`arXiv:2203.17207`, Section 2.1). -/
noncomputable def minFrag {α : Type*} [DecidableEq α]
    (ℋ : Finset (Finset α)) (W S : Finset α) : Finset α :=
  if h : (fragCandidates ℋ W S).Nonempty then
    (Finset.exists_min_image (fragCandidates ℋ W S) Finset.card h).choose
  else
    S \ W

/-- The good set `𝒢(W) := {S ∈ ℋ | m₀ ≤ |T(S, W)|}` (`arXiv:2203.17207`, Section 2.1). -/
noncomputable def goodSet {α : Type*} [DecidableEq α]
    (ℋ : Finset (Finset α)) (m₀ : ℕ) (W : Finset α) : Finset (Finset α) :=
  ℋ.filter (fun S ↦ m₀ ≤ (minFrag ℋ W S).card)

/-- The cheap fragment cover `𝒰(W) := {T(S, W) | S ∈ 𝒢(W)}` (`arXiv:2203.17207`, Section 2.1). -/
noncomputable def cheapCover {α : Type*} [DecidableEq α]
    (ℋ : Finset (Finset α)) (m₀ : ℕ) (W : Finset α) : Finset (Finset α) :=
  (goodSet ℋ m₀ W).image (minFrag ℋ W)

/-- The residual hypergraph `ℋ'(W) := {T(S, W) | S ∈ ℋ \ 𝒢(W)}` for the next Park–Pham step
(`arXiv:2203.17207`, eq. (5)). -/
noncomputable def remHypergraph {α : Type*} [DecidableEq α]
    (ℋ : Finset (Finset α)) (m₀ : ℕ) (W : Finset α) : Finset (Finset α) :=
  (ℋ \ goodSet ℋ m₀ W).image (minFrag ℋ W)

theorem fragCandidates_nonempty {α : Type*} [DecidableEq α]
    {ℋ : Finset (Finset α)} {W S : Finset α} (hS : S ∈ ℋ) :
    (fragCandidates ℋ W S).Nonempty := by
  refine ⟨S \ W, Finset.mem_image.mpr ⟨S, ?_, rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨hS, Finset.subset_union_left⟩

theorem minFrag_mem_fragCandidates {α : Type*} [DecidableEq α]
    {ℋ : Finset (Finset α)} {W S : Finset α} (hS : S ∈ ℋ) :
    minFrag ℋ W S ∈ fragCandidates ℋ W S := by
  have hne := fragCandidates_nonempty (W := W) hS
  simp only [minFrag, dif_pos hne]
  exact (Finset.exists_min_image (fragCandidates ℋ W S) Finset.card hne).choose_spec.1

theorem minFrag_card_le {α : Type*} [DecidableEq α]
    {ℋ : Finset (Finset α)} {W S S' : Finset α}
    (hS : S ∈ ℋ) (hS' : S' ∈ ℋ) (hsub : S' ⊆ S ∪ W) :
    (minFrag ℋ W S).card ≤ (S' \ W).card := by
  have hne := fragCandidates_nonempty (W := W) hS
  simp only [minFrag, dif_pos hne]
  apply (Finset.exists_min_image (fragCandidates ℋ W S) Finset.card hne).choose_spec.2
  exact Finset.mem_image.mpr ⟨S', Finset.mem_filter.mpr ⟨hS', hsub⟩, rfl⟩

theorem minFrag_exists_edge {α : Type*} [DecidableEq α]
    {ℋ : Finset (Finset α)} {W S : Finset α} (hS : S ∈ ℋ) :
    ∃ S' ∈ ℋ, S' ⊆ S ∪ W ∧ minFrag ℋ W S = S' \ W := by
  rcases Finset.mem_image.mp (minFrag_mem_fragCandidates (W := W) hS) with ⟨S', hS'f, hEq⟩
  rcases Finset.mem_filter.mp hS'f with ⟨hS', hsub⟩
  exact ⟨S', hS', hsub, hEq.symm⟩

theorem minFrag_subset_sdiff {α : Type*} [DecidableEq α]
    (ℋ : Finset (Finset α)) (W S : Finset α) :
    minFrag ℋ W S ⊆ S \ W := by
  by_cases hne : (fragCandidates ℋ W S).Nonempty
  · have hmem : minFrag ℋ W S ∈ fragCandidates ℋ W S := by
      simp only [minFrag, dif_pos hne]
      exact (Finset.exists_min_image (fragCandidates ℋ W S) Finset.card hne).choose_spec.1
    rcases Finset.mem_image.mp hmem with ⟨S', hS'f, hEq⟩
    have hsub : S' ⊆ S ∪ W := (Finset.mem_filter.mp hS'f).2
    rw [← hEq]
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    rcases Finset.mem_union.mp (hsub hx.1) with hxS | hxW
    · exact ⟨hxS, hx.2⟩
    · exact False.elim (hx.2 hxW)
  · simp [minFrag, dif_neg hne]

theorem minFrag_subset {α : Type*} [DecidableEq α]
    (ℋ : Finset (Finset α)) (W S : Finset α) :
    minFrag ℋ W S ⊆ S :=
  Finset.Subset.trans (minFrag_subset_sdiff ℋ W S) Finset.sdiff_subset

theorem disjoint_minFrag {α : Type*} [DecidableEq α]
    (ℋ : Finset (Finset α)) (W S : Finset α) :
    Disjoint W (minFrag ℋ W S) :=
  Disjoint.mono_right (minFrag_subset_sdiff ℋ W S) disjoint_sdiff_self_right

/-- Crucial minimality consequence (`arXiv:2203.17207`, eq. (10)): any edge `S_hat ∈ ℋ` contained
in `W ∪ minFrag ℋ W S` must contain `minFrag ℋ W S`. -/
theorem minFrag_subset_of_subset_union {α : Type*} [DecidableEq α]
    {ℋ : Finset (Finset α)} {W S S_hat : Finset α}
    (hS : S ∈ ℋ) (hS_hat : S_hat ∈ ℋ) (hsub : S_hat ⊆ W ∪ minFrag ℋ W S) :
    minFrag ℋ W S ⊆ S_hat := by
  have hsub_SW : S_hat ⊆ S ∪ W := by
    refine Finset.Subset.trans hsub ?_
    rw [Finset.union_comm]
    exact Finset.union_subset_union_left (minFrag_subset ℋ W S)
  have hcard_le : (minFrag ℋ W S).card ≤ (S_hat \ W).card :=
    minFrag_card_le hS hS_hat hsub_SW
  have hsdiff_sub : S_hat \ W ⊆ minFrag ℋ W S := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rcases Finset.mem_union.mp (hsub hx.1) with hxW | hxF
    · exact False.elim (hx.2 hxW)
    · exact hxF
  have hEq : S_hat \ W = minFrag ℋ W S :=
    Finset.eq_of_subset_of_card_le hsdiff_sub hcard_le
  rw [← hEq]
  exact Finset.sdiff_subset

/-- **Park–Pham Fragment Step Properties (`park_pham_step`)**:
1. Every `S ∈ goodSet ℋ m₀ W` satisfies `minFrag ℋ W S ⊆ S`, so `cheapCover ℋ m₀ W` covers
   `goodSet ℋ m₀ W`.
2. Every `S ∈ ℋ \ goodSet ℋ m₀ W` has `(minFrag ℋ W S).card < m₀` and `minFrag ℋ W S = S' \ W`
   for some `S' ∈ ℋ` with `S' ⊆ S ∪ W`.
3. Whenever `minFrag ℋ W S = ∅` for some `S ∈ ℋ` (in particular if `∅ ∈ remHypergraph ℋ m₀ W`),
   `W` contains an edge of `ℋ`. -/
theorem park_pham_step {α : Type*} [DecidableEq α]
    (ℋ : Finset (Finset α)) (m₀ : ℕ) (W : Finset α) :
    (∀ S ∈ goodSet ℋ m₀ W, minFrag ℋ W S ⊆ S) ∧
      (∀ S ∈ goodSet ℋ m₀ W, ∃ U ∈ cheapCover ℋ m₀ W, U ⊆ S) ∧
      (∀ S ∈ ℋ \ goodSet ℋ m₀ W,
        (minFrag ℋ W S).card < m₀ ∧ ∃ S' ∈ ℋ, S' ⊆ S ∪ W ∧ minFrag ℋ W S = S' \ W) ∧
      (∀ S ∈ ℋ, minFrag ℋ W S = ∅ → ∃ S' ∈ ℋ, S' ⊆ W) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S _
    exact minFrag_subset ℋ W S
  · intro S hS
    exact ⟨minFrag ℋ W S, Finset.mem_image.mpr ⟨S, hS, rfl⟩, minFrag_subset ℋ W S⟩
  · intro S hS
    rw [Finset.mem_sdiff, goodSet, Finset.mem_filter] at hS
    have hlt : (minFrag ℋ W S).card < m₀ := by
      have hnot : ¬ m₀ ≤ (minFrag ℋ W S).card := fun hle ↦ hS.2 ⟨hS.1, hle⟩
      omega
    exact ⟨hlt, minFrag_exists_edge hS.1⟩
  · intro S hS hemp
    rcases minFrag_exists_edge (W := W) hS with ⟨S', hS', _, hEq⟩
    refine ⟨S', hS', ?_⟩
    rw [← Finset.sdiff_eq_empty_iff_subset, ← hEq, hemp]

theorem choose_add_mul_pow_le (n w m : ℕ) :
    n.choose (w + m) * w ^ m ≤ n.choose w * n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : n.choose (w + m + 1) * w ≤ n.choose (w + m) * n := by
      calc
        n.choose (w + m + 1) * w
            ≤ n.choose (w + m + 1) * (w + m + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = n.choose (w + m) * (n - (w + m)) := Nat.choose_succ_right_eq n (w + m)
        _ ≤ n.choose (w + m) * n := Nat.mul_le_mul_left _ (Nat.sub_le n (w + m))
    have hadd : w + (m + 1) = w + m + 1 := by omega
    rw [hadd]
    calc
      n.choose (w + m + 1) * w ^ (m + 1)
          = (n.choose (w + m + 1) * w) * w ^ m := by ring
      _ ≤ (n.choose (w + m) * n) * w ^ m := Nat.mul_le_mul_right _ hstep
      _ = (n.choose (w + m) * w ^ m) * n := by ring
      _ ≤ (n.choose w * n ^ m) * n := Nat.mul_le_mul_right _ ih
      _ = n.choose w * n ^ (m + 1) := by ring

theorem pow_mul_choose_add_le {n w m : ℕ} {p L : ℝ}
    (hn : 1 ≤ n) (hp : 0 < p) (hL : 0 < L) (hw : L * p * (n : ℝ) ≤ (w : ℝ)) :
    p ^ m * (n.choose (w + m) : ℝ) ≤ (n.choose w : ℝ) * (1 / L) ^ m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
  have hL_pow_pos : (0 : ℝ) < L ^ m := pow_pos hL m
  have hLpn_nonneg : 0 ≤ L * p * (n : ℝ) := by positivity
  have hpow_w : (L * p * (n : ℝ)) ^ m ≤ (w : ℝ) ^ m := pow_le_pow_left₀ hLpn_nonneg hw m
  have hchoose_real : (n.choose (w + m) : ℝ) * (w : ℝ) ^ m ≤
      (n.choose w : ℝ) * (n : ℝ) ^ m := by
    exact_mod_cast choose_add_mul_pow_le n w m
  have hcomb : (p ^ m * (n.choose (w + m) : ℝ) * L ^ m) * (n : ℝ) ^ m ≤
      (n.choose w : ℝ) * (n : ℝ) ^ m := by
    calc
      (p ^ m * (n.choose (w + m) : ℝ) * L ^ m) * (n : ℝ) ^ m
          = (n.choose (w + m) : ℝ) * (L * p * (n : ℝ)) ^ m := by ring
      _ ≤ (n.choose (w + m) : ℝ) * (w : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left hpow_w (Nat.cast_nonneg _)
      _ ≤ (n.choose w : ℝ) * (n : ℝ) ^ m := hchoose_real
  have hcancel_n : p ^ m * (n.choose (w + m) : ℝ) * L ^ m ≤ (n.choose w : ℝ) :=
    le_of_mul_le_mul_right hcomb hn_pow_pos
  rw [one_div_pow, mul_one_div, le_div_iff₀ hL_pow_pos]
  exact hcancel_n

/-- **Park–Pham Fragment Cover Expectation Bound (`park_pham_cover_bound`, Lemma 3.1 of
`arXiv:2203.17207`)**: for an `ℓ`-bounded hypergraph `ℋ` on `V` and slice size
`w ≥ L * p * V.card`, the sum of `p ^ U.card` over `W ∈ V.powersetCard w` and
`U ∈ cheapCover ℋ m₀ W` is at most `(V.card.choose w) * 2 ^ ℓ * ∑ m ∈ Icc m₀ ℓ, (1 / L) ^ m`. -/
theorem park_pham_cover_bound {α : Type*} [DecidableEq α]
    (V : Finset α) (ℋ : Finset (Finset α)) (ℓ w m₀ : ℕ)
    (hℋ : ∀ S ∈ ℋ, S ⊆ V ∧ S.card ≤ ℓ)
    (hm₀ : 1 ≤ m₀) (hm₀ℓ : m₀ ≤ ℓ) (hwℓ : w + ℓ ≤ V.card)
    (p L : ℝ) (hp : 0 < p) (hL : 0 < L) (hw : L * p * (V.card : ℝ) ≤ (w : ℝ)) :
    ∑ W ∈ V.powersetCard w, ∑ U ∈ cheapCover ℋ m₀ W, p ^ U.card ≤
      (V.card.choose w : ℝ) * (2 : ℝ) ^ ℓ * ∑ m ∈ Finset.Icc m₀ ℓ, (1 / L) ^ m := by
  have hn : 1 ≤ V.card := by omega
  have hpartition : ∀ W ∈ V.powersetCard w,
      ∑ U ∈ cheapCover ℋ m₀ W, p ^ U.card =
        ∑ m ∈ Finset.Icc m₀ ℓ,
          p ^ m * (((cheapCover ℋ m₀ W).filter (fun U ↦ U.card = m)).card : ℝ) := by
    intro W _
    have hmaps : ∀ U ∈ cheapCover ℋ m₀ W, U.card ∈ Finset.Icc m₀ ℓ := by
      intro U hU
      rcases Finset.mem_image.mp hU with ⟨S, hSg, rfl⟩
      rw [goodSet, Finset.mem_filter] at hSg
      rw [Finset.mem_Icc]
      refine ⟨hSg.2, ?_⟩
      exact le_trans (Finset.card_le_card (minFrag_subset ℋ W S)) (hℋ S hSg.1).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    have hconst : ∑ U ∈ (cheapCover ℋ m₀ W).filter (fun U ↦ U.card = m), p ^ U.card =
        ∑ _U ∈ (cheapCover ℋ m₀ W).filter (fun U ↦ U.card = m), p ^ m := by
      refine Finset.sum_congr rfl (fun U hU ↦ ?_)
      rw [(Finset.mem_filter.mp hU).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hpartition, Finset.sum_comm]
  have hm_bound : ∀ m ∈ Finset.Icc m₀ ℓ,
      ∑ W ∈ V.powersetCard w,
          p ^ m * (((cheapCover ℋ m₀ W).filter (fun U ↦ U.card = m)).card : ℝ) ≤
        (V.card.choose w : ℝ) * (2 : ℝ) ^ ℓ * (1 / L) ^ m := by
    intro m _
    rw [← Finset.mul_sum, ← Nat.cast_sum]
    let Pm : Finset (Σ _ : Finset α, Finset α) :=
      (V.powersetCard w).sigma (fun W ↦ (cheapCover ℋ m₀ W).filter (fun U ↦ U.card = m))
    have hPm_card : Pm.card =
        ∑ W ∈ V.powersetCard w, ((cheapCover ℋ m₀ W).filter (fun U ↦ U.card = m)).card :=
      Finset.card_sigma _ _
    rw [← hPm_card]
    let Zgood : Finset (Finset α) :=
      (V.powersetCard (w + m)).filter (fun Z ↦ (ℋ.filter (fun E ↦ E ⊆ Z)).Nonempty)
    let chosenEdge : Finset α → Finset α := fun Z ↦
      if h : (ℋ.filter (fun E ↦ E ⊆ Z)).Nonempty then h.choose else ∅
    let Qm : Finset (Σ _ : Finset α, Finset α) :=
      Zgood.sigma (fun Z ↦ (chosenEdge Z).powerset)
    let Φ : (Σ _ : Finset α, Finset α) → (Σ _ : Finset α, Finset α) :=
      fun q ↦ ⟨q.1 ∪ q.2, q.2⟩
    have hΦ_maps : ∀ q ∈ Pm, Φ q ∈ Qm := by
      rintro ⟨W, U⟩ hq
      simp only [Pm, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hq
      rcases hq with ⟨⟨hWV, hWcard⟩, hUcov, hUcard⟩
      rcases Finset.mem_image.mp hUcov with ⟨S, hSg, hUeq⟩
      have hSℋ : S ∈ ℋ := (Finset.mem_filter.mp hSg).1
      rcases minFrag_exists_edge (W := W) hSℋ with ⟨S', hS'ℋ, _, hfrag_eq⟩
      have hdisj : Disjoint W U := by
        rw [← hUeq]
        exact disjoint_minFrag ℋ W S
      have hUV : U ⊆ V := by
        rw [← hUeq, hfrag_eq]
        exact Finset.Subset.trans Finset.sdiff_subset (hℋ S' hS'ℋ).1
      have hZ_mem : W ∪ U ∈ V.powersetCard (w + m) := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.union_subset hWV hUV, ?_⟩
        rw [Finset.card_union_of_disjoint hdisj, hWcard, hUcard]
      have hS'_sub_Z : S' ⊆ W ∪ U := by
        rw [← hUeq, hfrag_eq]
        intro x hx
        by_cases hxW : x ∈ W
        · exact Finset.mem_union_left _ hxW
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxW⟩)
      have hZ_ne : (ℋ.filter (fun E ↦ E ⊆ W ∪ U)).Nonempty :=
        ⟨S', Finset.mem_filter.mpr ⟨hS'ℋ, hS'_sub_Z⟩⟩
      have hZ_good : W ∪ U ∈ Zgood := Finset.mem_filter.mpr ⟨hZ_mem, hZ_ne⟩
      have hchosen_spec : chosenEdge (W ∪ U) ∈ ℋ ∧ chosenEdge (W ∪ U) ⊆ W ∪ U := by
        have hm' : chosenEdge (W ∪ U) ∈ ℋ.filter (fun E ↦ E ⊆ W ∪ U) := by
          simp only [chosenEdge, dif_pos hZ_ne]
          exact hZ_ne.choose_spec
        exact Finset.mem_filter.mp hm'
      have hU_sub_chosen : U ⊆ chosenEdge (W ∪ U) := by
        have hm := minFrag_subset_of_subset_union (W := W) hSℋ hchosen_spec.1
          (by rw [hUeq]; exact hchosen_spec.2)
        rwa [hUeq] at hm
      rw [Finset.mem_sigma]
      exact ⟨hZ_good, Finset.mem_powerset.mpr hU_sub_chosen⟩
    have hΦ_inj : Set.InjOn Φ ↑Pm := by
      rintro ⟨W₁, U₁⟩ h₁ ⟨W₂, U₂⟩ h₂ hEq
      have hU : U₁ = U₂ := congrArg (fun x : Σ _ : Finset α, Finset α ↦ x.2) hEq
      have hWU : W₁ ∪ U₁ = W₂ ∪ U₂ := congrArg Sigma.fst hEq
      subst hU
      simp only [Pm, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at h₁ h₂
      rcases Finset.mem_image.mp h₁.2.1 with ⟨S₁, _, hU₁⟩
      rcases Finset.mem_image.mp h₂.2.1 with ⟨S₂, _, hU₂⟩
      have hd₁ : Disjoint W₁ U₁ := by
        rw [← hU₁]
        exact disjoint_minFrag ℋ W₁ S₁
      have hd₂ : Disjoint W₂ U₁ := by
        rw [← hU₂]
        exact disjoint_minFrag ℋ W₂ S₂
      have hW : W₁ = W₂ := by
        have hs := congrArg (fun X ↦ X \ U₁) hWU
        simpa [Finset.union_sdiff_cancel_right hd₁, Finset.union_sdiff_cancel_right hd₂] using hs
      subst hW
      rfl
    have hPm_le_Qm : Pm.card ≤ Qm.card := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
    have hQm_le : Qm.card ≤ V.card.choose (w + m) * 2 ^ ℓ := by
      rw [Finset.card_sigma]
      have hpow_le : ∀ Z ∈ Zgood, ((chosenEdge Z).powerset).card ≤ 2 ^ ℓ := by
        intro Z hZ
        have hZne : (ℋ.filter (fun E ↦ E ⊆ Z)).Nonempty := (Finset.mem_filter.mp hZ).2
        have hch : chosenEdge Z ∈ ℋ := by
          have hm' : chosenEdge Z ∈ ℋ.filter (fun E ↦ E ⊆ Z) := by
            simp only [chosenEdge, dif_pos hZne]
            exact hZne.choose_spec
          exact (Finset.mem_filter.mp hm').1
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by omega) (hℋ _ hch).2
      calc
        ∑ Z ∈ Zgood, ((chosenEdge Z).powerset).card
            ≤ ∑ _Z ∈ Zgood, 2 ^ ℓ := Finset.sum_le_sum hpow_le
        _ = Zgood.card * 2 ^ ℓ := by simp
        _ ≤ (V.powersetCard (w + m)).card * 2 ^ ℓ :=
              Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
        _ = V.card.choose (w + m) * 2 ^ ℓ := by rw [Finset.card_powersetCard]
    have hPm_real : (Pm.card : ℝ) ≤ (V.card.choose (w + m) : ℝ) * (2 : ℝ) ^ ℓ := by
      exact_mod_cast le_trans hPm_le_Qm hQm_le
    have hchoose_p := pow_mul_choose_add_le (m := m) hn hp hL hw
    calc
      p ^ m * (Pm.card : ℝ)
          ≤ p ^ m * ((V.card.choose (w + m) : ℝ) * (2 : ℝ) ^ ℓ) :=
            mul_le_mul_of_nonneg_left hPm_real (pow_nonneg (le_of_lt hp) m)
      _ = (p ^ m * (V.card.choose (w + m) : ℝ)) * (2 : ℝ) ^ ℓ := by ring
      _ ≤ ((V.card.choose w : ℝ) * (1 / L) ^ m) * (2 : ℝ) ^ ℓ :=
            mul_le_mul_of_nonneg_right hchoose_p (by positivity)
      _ = (V.card.choose w : ℝ) * (2 : ℝ) ^ ℓ * (1 / L) ^ m := by ring
  calc
    ∑ m ∈ Finset.Icc m₀ ℓ,
        ∑ W ∈ V.powersetCard w,
          p ^ m * (((cheapCover ℋ m₀ W).filter (fun U ↦ U.card = m)).card : ℝ)
        ≤ ∑ m ∈ Finset.Icc m₀ ℓ, (V.card.choose w : ℝ) * (2 : ℝ) ^ ℓ * (1 / L) ^ m :=
          Finset.sum_le_sum hm_bound
    _ = (V.card.choose w : ℝ) * (2 : ℝ) ^ ℓ * ∑ m ∈ Finset.Icc m₀ ℓ, (1 / L) ^ m := by
          rw [← Finset.mul_sum]

/-- A hypergraph `ℋ` is `(p, θ)`-small if there is a cover `𝒢` of `ℋ` with
`∑ U ∈ 𝒢, p ^ U.card ≤ θ` (in `arXiv:2203.17207`, `p`-small corresponds to `θ = 1 / 2`). -/
def IsPSmall {α : Type*} (p θ : ℝ) (ℋ : Finset (Finset α)) : Prop :=
  ∃ 𝒢 : Finset (Finset α), (∀ S ∈ ℋ, ∃ U ∈ 𝒢, U ⊆ S) ∧ ∑ U ∈ 𝒢, p ^ U.card ≤ θ

/-- A probability weight `ν` on `ℋ` is `q`-spread if every `U : Finset α` is contained in at most
`q ^ U.card` total `ν`-mass of edges in `ℋ`. -/
def IsSpread {α : Type*} [DecidableEq α] (q : ℝ) (ℋ : Finset (Finset α))
    (ν : Finset α → ℝ) : Prop :=
  (∀ S ∈ ℋ, 0 ≤ ν S) ∧ (∑ S ∈ ℋ, ν S = 1) ∧
    ∀ U : Finset α, ∑ S ∈ ℋ.filter (fun S ↦ U ⊆ S), ν S ≤ q ^ U.card

/-- Any hypergraph `ℋ` admitting a `q`-spread probability distribution `ν` with `0 ≤ q ≤ p` is not
`(p, θ)`-small for any `θ < 1` (in particular, a `(p / 2)`-spread distribution implies `ℋ` is not
`(p, 1 / 2)`-small). -/
theorem not_isPSmall_of_isSpread {α : Type*} [DecidableEq α]
    {p q θ : ℝ} {ℋ : Finset (Finset α)} {ν : Finset α → ℝ}
    (hq0 : 0 ≤ q) (hqp : q ≤ p) (hθ : θ < 1) (hspread : IsSpread q ℋ ν) :
    ¬ IsPSmall p θ ℋ := by
  rcases hspread with ⟨hν_nonneg, hν_sum, hν_bound⟩
  rintro ⟨𝒢, hcov, hcost⟩
  have hsub : ℋ ⊆ 𝒢.biUnion (fun U ↦ ℋ.filter (fun S ↦ U ⊆ S)) := by
    intro S hS
    rcases hcov S hS with ⟨U, hU𝒢, hUS⟩
    exact Finset.mem_biUnion.mpr ⟨U, hU𝒢, Finset.mem_filter.mpr ⟨hS, hUS⟩⟩
  have hnonneg_bi : ∀ S ∈ 𝒢.biUnion (fun U ↦ ℋ.filter (fun S ↦ U ⊆ S)), S ∉ ℋ → 0 ≤ ν S := by
    intro S hSbi hSnot
    rcases Finset.mem_biUnion.mp hSbi with ⟨U, _, hSf⟩
    exact False.elim (hSnot (Finset.mem_filter.mp hSf).1)
  have hbi_le : ∀ A : Finset (Finset α),
      ∑ S ∈ A.biUnion (fun U ↦ ℋ.filter (fun S ↦ U ⊆ S)), ν S ≤
        ∑ U ∈ A, ∑ S ∈ ℋ.filter (fun S ↦ U ⊆ S), ν S := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert u A hu ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hu]
      have hunion_le : ∑ S ∈ ℋ.filter (fun S ↦ u ⊆ S) ∪
          A.biUnion (fun U ↦ ℋ.filter (fun S ↦ U ⊆ S)), ν S ≤
          (∑ S ∈ ℋ.filter (fun S ↦ u ⊆ S), ν S) +
            ∑ S ∈ A.biUnion (fun U ↦ ℋ.filter (fun S ↦ U ⊆ S)), ν S := by
        have hsum_ui := Finset.sum_union_inter (f := ν)
          (s₁ := ℋ.filter (fun S ↦ u ⊆ S))
          (s₂ := A.biUnion (fun U ↦ ℋ.filter (fun S ↦ U ⊆ S)))
        have hinter_nn : 0 ≤ ∑ S ∈ ℋ.filter (fun S ↦ u ⊆ S) ∩
            A.biUnion (fun U ↦ ℋ.filter (fun S ↦ U ⊆ S)), ν S := by
          apply Finset.sum_nonneg
          intro S hSi
          exact hν_nonneg S (Finset.mem_filter.mp (Finset.mem_inter.mp hSi).1).1
        linarith
      linarith
  have h1 : (1 : ℝ) ≤ ∑ U ∈ 𝒢, p ^ U.card := by
    calc
      (1 : ℝ) = ∑ S ∈ ℋ, ν S := hν_sum.symm
      _ ≤ ∑ S ∈ 𝒢.biUnion (fun U ↦ ℋ.filter (fun S ↦ U ⊆ S)), ν S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg_bi
      _ ≤ ∑ U ∈ 𝒢, ∑ S ∈ ℋ.filter (fun S ↦ U ⊆ S), ν S := hbi_le 𝒢
      _ ≤ ∑ U ∈ 𝒢, q ^ U.card := Finset.sum_le_sum (fun U _ ↦ hν_bound U)
      _ ≤ ∑ U ∈ 𝒢, p ^ U.card :=
            Finset.sum_le_sum (fun U _ ↦ pow_le_pow_left₀ hq0 hqp U.card)
  linarith

/-- Special case: any hypergraph `ℋ` admitting a `(p / 2)`-spread probability distribution `ν`
(`0 ≤ p`) is not `(p, 1 / 2)`-small. -/
theorem not_isPSmall_half_of_isSpread_half {α : Type*} [DecidableEq α]
    {p : ℝ} {ℋ : Finset (Finset α)} {ν : Finset α → ℝ}
    (hp : 0 ≤ p) (hspread : IsSpread (p / 2) ℋ ν) :
    ¬ IsPSmall p (1 / 2) ℋ :=
  not_isPSmall_of_isSpread (by linarith) (by linarith) (by norm_num) hspread

theorem downward_powersetCard_le {α : Type*} [DecidableEq α]
    (U' : Finset α) {a b : ℕ} (hab : a ≤ b) (hbu : b ≤ U'.card)
    (P : Finset α → Prop) [DecidablePred P]
    (hdown : ∀ A B : Finset α, A ⊆ B → P B → P A) :
    ((U'.powersetCard b).filter P).card * U'.card.choose a ≤
      ((U'.powersetCard a).filter P).card * U'.card.choose b := by
  let R : Finset (Σ _ : Finset α, Finset α) :=
    ((U'.powersetCard b).filter P).sigma (fun B ↦ B.powersetCard a)
  let R' : Finset (Σ _ : Finset α, Finset α) :=
    ((U'.powersetCard a).filter P).sigma (fun A ↦ (U' \ A).powersetCard (b - a))
  have hR_card : R.card = ((U'.powersetCard b).filter P).card * b.choose a := by
    rw [Finset.card_sigma]
    have hc : ∀ B ∈ (U'.powersetCard b).filter P, (B.powersetCard a).card = b.choose a := by
      intro B hB
      rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  have hR'_card : R'.card = ((U'.powersetCard a).filter P).card * (U'.card - a).choose (b - a) := by
    rw [Finset.card_sigma]
    have hc : ∀ A ∈ (U'.powersetCard a).filter P,
        ((U' \ A).powersetCard (b - a)).card = (U'.card - a).choose (b - a) := by
      intro A hA
      rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1 with ⟨hAU, hAcard⟩
      have hsdiff : (U' \ A).card = U'.card - a := by
        have h1 := Finset.card_sdiff_add_card_inter U' A
        rw [Finset.inter_eq_right.mpr hAU, hAcard] at h1
        omega
      rw [Finset.card_powersetCard, hsdiff]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  let Φ : (Σ _ : Finset α, Finset α) → (Σ _ : Finset α, Finset α) :=
    fun p ↦ ⟨p.2, p.1 \ p.2⟩
  have hΦ_maps : ∀ p ∈ R, Φ p ∈ R' := by
    rintro ⟨B, A⟩ hp
    simp only [R, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨⟨hBU, hBcard⟩, hPB⟩, hAB, hAcard⟩
    simp only [Φ, R', Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨⟨Finset.Subset.trans hAB hBU, hAcard⟩, hdown A B hAB hPB⟩, ?_, ?_⟩
    · exact Finset.sdiff_subset_sdiff hBU (Finset.Subset.refl A)
    · have h1 := Finset.card_sdiff_add_card_inter B A
      rw [Finset.inter_eq_right.mpr hAB, hBcard, hAcard] at h1
      omega
  have hΦ_inj : Set.InjOn Φ ↑R := by
    rintro ⟨B₁, A₁⟩ h₁ ⟨B₂, A₂⟩ h₂ hEq
    have hA : A₁ = A₂ := congrArg Sigma.fst hEq
    have hBA : B₁ \ A₁ = B₂ \ A₂ := congrArg (fun x : Σ _ : Finset α, Finset α ↦ x.2) hEq
    subst hA
    simp only [R, Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at h₁ h₂
    have hB : B₁ = B₂ := by
      rw [← Finset.union_sdiff_of_subset h₁.2.1, ← Finset.union_sdiff_of_subset h₂.2.1, hBA]
    subst hB
    rfl
  have hRR' : R.card ≤ R'.card := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
  rw [hR_card, hR'_card] at hRR'
  have hcmul : U'.card.choose b * b.choose a = U'.card.choose a * (U'.card - a).choose (b - a) :=
    Nat.choose_mul hab
  have hc_pos : 0 < (U'.card - a).choose (b - a) :=
    Nat.choose_pos (Nat.sub_le_sub_right hbu a)
  apply Nat.le_of_mul_le_mul_right _ hc_pos
  calc
    ((U'.powersetCard b).filter P).card * U'.card.choose a * (U'.card - a).choose (b - a)
        = ((U'.powersetCard b).filter P).card *
            (U'.card.choose a * (U'.card - a).choose (b - a)) := by ring
    _ = ((U'.powersetCard b).filter P).card * (U'.card.choose b * b.choose a) := by rw [← hcmul]
    _ = (((U'.powersetCard b).filter P).card * b.choose a) * U'.card.choose b := by ring
    _ ≤ (((U'.powersetCard a).filter P).card * (U'.card - a).choose (b - a)) * U'.card.choose b :=
          Nat.mul_le_mul_right _ hRR'
    _ = ((U'.powersetCard a).filter P).card * U'.card.choose b *
          (U'.card - a).choose (b - a) := by ring

theorem avoid_insert_disjoint_card_le {α : Type*} [DecidableEq α]
    (V E₀ : Finset α) {w : ℕ} (hE₀V : E₀ ⊆ V) (hE₀w : E₀.card ≤ w) (hwV : w ≤ V.card)
    (ℳ : Finset (Finset α)) (hdisj : ∀ E ∈ ℳ, Disjoint E₀ E) :
    (((V.powersetCard w).filter (fun W ↦ ¬ E₀ ⊆ W ∧ ∀ E ∈ ℳ, ¬ E ⊆ W)).card) * V.card.choose w ≤
      (((V.powersetCard w).filter (fun W ↦ ∀ E ∈ ℳ, ¬ E ⊆ W)).card) *
        (V.card.choose w - (V.card - E₀.card).choose (w - E₀.card)) := by
  let U' : Finset α := V \ E₀
  have hE₀_le_V : E₀.card ≤ V.card := Finset.card_le_card hE₀V
  have hU'_card : U'.card = V.card - E₀.card := by
    have h1 : U'.card + (V ∩ E₀).card = V.card := Finset.card_sdiff_add_card_inter V E₀
    rw [Finset.inter_eq_right.mpr hE₀V] at h1
    omega
  let a : ℕ := w - E₀.card
  have ha_le_U' : a ≤ U'.card := by omega
  let P : Finset α → Prop := fun B ↦ ∀ E ∈ ℳ, ¬ E ⊆ B
  have hP_down : ∀ A B : Finset α, A ⊆ B → P B → P A := by
    intro A B hAB hPB E hE hEA
    exact hPB E hE (Finset.Subset.trans hEA hAB)
  let Ivalid : Finset (Finset α) := E₀.powerset.filter (fun I ↦ w - I.card ≤ U'.card)
  let Avoid₀ := (V.powersetCard w).filter (fun W ↦ ∀ E ∈ ℳ, ¬ E ⊆ W)
  let Avoid₁ := (V.powersetCard w).filter (fun W ↦ ¬ E₀ ⊆ W ∧ ∀ E ∈ ℳ, ¬ E ⊆ W)
  let Hit₀ := Avoid₀.filter (fun W ↦ E₀ ⊆ W)
  have hinter_union_sdiff : ∀ W : Finset α, (W ∩ E₀) ∪ (W \ E₀) = W := by
    intro W
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  let splitMap : Finset α → (Σ _ : Finset α, Finset α) := fun W ↦ ⟨W ∩ E₀, W \ E₀⟩
  let unsplitMap : (Σ _ : Finset α, Finset α) → Finset α := fun p ↦ p.1 ∪ p.2
  have hbij_card : ∀ (Q : Finset α → Prop) [DecidablePred Q]
      (R : Finset α → Finset α → Prop) [∀ I, DecidablePred (R I)],
      (∀ I B, I ⊆ E₀ → B ⊆ U' → (Q (I ∪ B) ↔ R I B)) →
      ((V.powersetCard w).filter Q).card =
        ∑ I ∈ Ivalid, ((U'.powersetCard (w - I.card)).filter (R I)).card := by
    intro Q _ R _ hQR
    let Target : Finset (Σ _ : Finset α, Finset α) :=
      Ivalid.sigma (fun I ↦ (U'.powersetCard (w - I.card)).filter (R I))
    have hT_card : Target.card =
        ∑ I ∈ Ivalid, ((U'.powersetCard (w - I.card)).filter (R I)).card :=
      Finset.card_sigma _ _
    rw [← hT_card]
    have hle₁ : ((V.powersetCard w).filter Q).card ≤ Target.card := by
      refine Finset.card_le_card_of_injOn splitMap ?_ ?_
      · intro W hW
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hW
        rcases hW with ⟨⟨hWV, hWcard⟩, hQW⟩
        have hIE₀ : W ∩ E₀ ⊆ E₀ := Finset.inter_subset_right
        have hBU' : W \ E₀ ⊆ U' := Finset.sdiff_subset_sdiff hWV (Finset.Subset.refl E₀)
        have hcard_B : (W \ E₀).card = w - (W ∩ E₀).card := by
          have h1 := Finset.card_sdiff_add_card_inter W E₀
          rw [hWcard] at h1
          omega
        have hwI_le : w - (W ∩ E₀).card ≤ U'.card := by
          rw [← hcard_B]
          exact Finset.card_le_card hBU'
        have hW_union : (W ∩ E₀) ∪ (W \ E₀) = W := hinter_union_sdiff W
        have hR : R (W ∩ E₀) (W \ E₀) := (hQR _ _ hIE₀ hBU').mp (hW_union.symm ▸ hQW)
        simp only [Target, splitMap, Ivalid, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_powerset, Finset.mem_powersetCard]
        exact ⟨⟨hIE₀, hwI_le⟩, ⟨hBU', hcard_B⟩, hR⟩
      · intro W₁ _ W₂ _ hEq
        have hI : W₁ ∩ E₀ = W₂ ∩ E₀ := congrArg Sigma.fst hEq
        have hB : W₁ \ E₀ = W₂ \ E₀ := congrArg (fun x : Σ _ : Finset α, Finset α ↦ x.2) hEq
        rw [← hinter_union_sdiff W₁, ← hinter_union_sdiff W₂, hI, hB]
    have hle₂ : Target.card ≤ ((V.powersetCard w).filter Q).card := by
      refine Finset.card_le_card_of_injOn unsplitMap ?_ ?_
      · rintro ⟨I, B⟩ hp
        simp only [Target, Ivalid, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_powerset, Finset.mem_powersetCard] at hp
        rcases hp with ⟨⟨hIE₀, _⟩, ⟨hBU', hBcard⟩, hRIB⟩
        have hdIB : Disjoint I B :=
          Disjoint.mono hIE₀ hBU' disjoint_sdiff_self_right
        have hIcard_le : I.card ≤ w := le_trans (Finset.card_le_card hIE₀) hE₀w
        simp only [unsplitMap, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.union_subset (Finset.Subset.trans hIE₀ hE₀V)
          (Finset.Subset.trans hBU' Finset.sdiff_subset), ?_⟩, (hQR I B hIE₀ hBU').mpr hRIB⟩
        rw [Finset.card_union_of_disjoint hdIB, hBcard]
        omega
      · rintro ⟨I₁, B₁⟩ h₁ ⟨I₂, B₂⟩ h₂ hEq
        simp only [Target, Ivalid, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_powerset, Finset.mem_powersetCard] at h₁ h₂
        have hIB_inter : ∀ I B, I ⊆ E₀ → B ⊆ U' → (I ∪ B) ∩ E₀ = I := by
          intro I B hIE₀ hBU'
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxI | hxB, hxE₀⟩
            · exact hxI
            · exact False.elim ((Finset.mem_sdiff.mp (hBU' hxB)).2 hxE₀)
          · intro hxI
            exact ⟨Or.inl hxI, hIE₀ hxI⟩
        have hIB_sdiff : ∀ I B, I ⊆ E₀ → B ⊆ U' → (I ∪ B) \ E₀ = B := by
          intro I B hIE₀ hBU'
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxI | hxB, hxE₀⟩
            · exact False.elim (hxE₀ (hIE₀ hxI))
            · exact hxB
          · intro hxB
            exact ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBU' hxB)).2⟩
        have hI : I₁ = I₂ := by
          rw [← hIB_inter I₁ B₁ h₁.1.1 h₁.2.1.1, ← hIB_inter I₂ B₂ h₂.1.1 h₂.2.1.1]
          exact congrArg (fun X ↦ X ∩ E₀) hEq
        have hB : B₁ = B₂ := by
          rw [← hIB_sdiff I₁ B₁ h₁.1.1 h₁.2.1.1, ← hIB_sdiff I₂ B₂ h₂.1.1 h₂.2.1.1]
          exact congrArg (fun X ↦ X \ E₀) hEq
        subst hI hB
        rfl
    exact le_antisymm hle₁ hle₂
  have hAvoid₀_sum : Avoid₀.card =
      ∑ I ∈ Ivalid, ((U'.powersetCard (w - I.card)).filter P).card := by
    apply hbij_card (fun W ↦ ∀ E ∈ ℳ, ¬ E ⊆ W) (fun _ B ↦ P B)
    intro I B hIE₀ _
    refine forall₂_congr (fun E hE ↦ not_congr ?_)
    constructor
    · intro hEIB x hxE
      rcases Finset.mem_union.mp (hEIB hxE) with hxI | hxB
      · exact False.elim (Finset.disjoint_right.mp (hdisj E hE) hxE (hIE₀ hxI))
      · exact hxB
    · intro hEB
      exact Finset.Subset.trans hEB Finset.subset_union_right
  have hAll_sum : V.card.choose w = ∑ I ∈ Ivalid, U'.card.choose (w - I.card) := by
    have hall := hbij_card (fun _ ↦ True) (fun _ _ ↦ True) (fun _ _ _ _ ↦ Iff.rfl)
    rw [Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.card_powersetCard] at hall
    rw [hall]
    refine Finset.sum_congr rfl (fun I _ ↦ ?_)
    rw [Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.card_powersetCard]
  have hHit₀_card : Hit₀.card = ((U'.powersetCard a).filter P).card := by
    have hhit := hbij_card (fun W ↦ (∀ E ∈ ℳ, ¬ E ⊆ W) ∧ E₀ ⊆ W)
      (fun I B ↦ P B ∧ I = E₀) (by
        intro I B hIE₀ hBU'
        have hE₀_iff : E₀ ⊆ I ∪ B ↔ I = E₀ := by
          constructor
          · intro hsub
            apply Finset.Subset.antisymm hIE₀
            intro x hxE₀
            rcases Finset.mem_union.mp (hsub hxE₀) with hxI | hxB
            · exact hxI
            · exact False.elim ((Finset.mem_sdiff.mp (hBU' hxB)).2 hxE₀)
          · rintro rfl
            exact Finset.subset_union_left
        have hP_iff : (∀ E ∈ ℳ, ¬ E ⊆ I ∪ B) ↔ P B := by
          refine forall₂_congr (fun E hE ↦ not_congr ?_)
          constructor
          · intro hEIB x hxE
            rcases Finset.mem_union.mp (hEIB hxE) with hxI | hxB
            · exact False.elim (Finset.disjoint_right.mp (hdisj E hE) hxE (hIE₀ hxI))
            · exact hxB
          · intro hEB
            exact Finset.Subset.trans hEB Finset.subset_union_right
        exact and_congr hP_iff hE₀_iff)
    have hHit_eq : Hit₀ = (V.powersetCard w).filter (fun W ↦ (∀ E ∈ ℳ, ¬ E ⊆ W) ∧ E₀ ⊆ W) := by
      ext W
      simp only [Hit₀, Avoid₀, Finset.mem_filter]
      tauto
    rw [hHit_eq, hhit]
    have hE₀_mem : E₀ ∈ Ivalid :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl E₀), ha_le_U'⟩
    rw [Finset.sum_eq_single E₀]
    · have hfilter_eq : (U'.powersetCard a).filter (fun B ↦ P B ∧ E₀ = E₀) =
          (U'.powersetCard a).filter P := by
        ext B; simp
      exact congrArg Finset.card hfilter_eq
    · intro I _ hne
      have hempty : (U'.powersetCard (w - I.card)).filter (fun B ↦ P B ∧ I = E₀) = ∅ := by
        ext B; simp [hne]
      rw [hempty, Finset.card_empty]
    · intro hnot
      exact False.elim (hnot hE₀_mem)
  have hsum_ineq : Avoid₀.card * U'.card.choose a ≤ Hit₀.card * V.card.choose w := by
    rw [hAvoid₀_sum, hAll_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro I hI
    rw [Finset.mem_filter, Finset.mem_powerset] at hI
    have hIcard : I.card ≤ E₀.card := Finset.card_le_card hI.1
    have ha_le_b : a ≤ w - I.card := by omega
    rw [hHit₀_card]
    exact downward_powersetCard_le U' ha_le_b hI.2 P hP_down
  have hpart : Hit₀.card + Avoid₁.card = Avoid₀.card := by
    have hAvoid₁_eq : Avoid₁ = Avoid₀.filter (fun W ↦ ¬ E₀ ⊆ W) := by
      ext W
      simp only [Avoid₁, Avoid₀, Finset.mem_filter]
      tauto
    rw [hAvoid₁_eq]
    exact Finset.card_filter_add_card_filter_not _
  have hchoose_le : U'.card.choose a ≤ V.card.choose w := by
    rw [hAll_sum]
    have hE₀_mem : E₀ ∈ Ivalid :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl E₀), ha_le_U'⟩
    exact Finset.single_le_sum (f := fun I ↦ U'.card.choose (w - I.card))
      (fun _ _ ↦ Nat.zero_le _) hE₀_mem
  rw [← hU'_card]
  change Avoid₁.card * V.card.choose w ≤ Avoid₀.card * (V.card.choose w - U'.card.choose a)
  have h1 : Avoid₀.card * V.card.choose w =
      Hit₀.card * V.card.choose w + Avoid₁.card * V.card.choose w := by
    rw [← hpart, add_mul]
  have h2 : Avoid₀.card * (V.card.choose w - U'.card.choose a) + Avoid₀.card * U'.card.choose a =
      Avoid₀.card * V.card.choose w := by
    rw [← mul_add, Nat.sub_add_cancel hchoose_le]
  omega

theorem choose_sub_mul_pow_ge {n w s : ℕ} (hsw : s ≤ w) (hwn : w ≤ n) :
    n.choose w * (w - s) ^ s ≤ (n - s).choose (w - s) * n ^ s := by
  induction s generalizing n w with
  | zero => simp
  | succ s ih =>
    have hw_pos : 1 ≤ w := by omega
    have hn_pos : 1 ≤ n := by omega
    obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hsw' : s ≤ w' := by omega
    have hw'n' : w' ≤ n' := by omega
    have hih := ih hsw' hw'n'
    have hident : (n' + 1).choose (w' + 1) * (w' + 1) = n'.choose w' * (n' + 1) := by
      have h := Nat.add_one_mul_choose_eq n' w'
      linarith
    have hstep1 : (n' + 1).choose (w' + 1) * (w' - s) ≤ n'.choose w' * (n' + 1) := by
      calc
        (n' + 1).choose (w' + 1) * (w' - s)
            ≤ (n' + 1).choose (w' + 1) * (w' + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = n'.choose w' * (n' + 1) := hident
    have hpow_le : n' ^ s ≤ (n' + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    have hsub_w : w' + 1 - (s + 1) = w' - s := by omega
    have hsub_n : n' + 1 - (s + 1) = n' - s := by omega
    rw [hsub_w, hsub_n]
    calc
      (n' + 1).choose (w' + 1) * (w' - s) ^ (s + 1)
          = ((n' + 1).choose (w' + 1) * (w' - s)) * (w' - s) ^ s := by ring
      _ ≤ (n'.choose w' * (n' + 1)) * (w' - s) ^ s := Nat.mul_le_mul_right _ hstep1
      _ = (n'.choose w' * (w' - s) ^ s) * (n' + 1) := by ring
      _ ≤ ((n' - s).choose (w' - s) * n' ^ s) * (n' + 1) := Nat.mul_le_mul_right _ hih
      _ ≤ ((n' - s).choose (w' - s) * (n' + 1) ^ s) * (n' + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
      _ = (n' - s).choose (w' - s) * (n' + 1) ^ (s + 1) := by ring

theorem exists_maximal_disjoint_subfamily {α : Type*} [DecidableEq α]
    (ℋ : Finset (Finset α)) (hne : ∀ E ∈ ℋ, E.Nonempty) :
    ∃ ℳ ⊆ ℋ,
      (∀ E₁ ∈ ℳ, ∀ E₂ ∈ ℳ, E₁ ≠ E₂ → Disjoint E₁ E₂) ∧
      (∀ F ∈ ℋ, ∃ M ∈ ℳ, ¬ Disjoint F M) := by
  induction ℋ using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩ <;> simp
  | @insert E ℋ hE_not ih =>
    have hne' : ∀ F ∈ ℋ, F.Nonempty := fun F hF ↦ hne F (Finset.mem_insert_of_mem hF)
    rcases ih hne' with ⟨ℳ, hℳ_sub, hℳ_disj, hℳ_max⟩
    by_cases hall : ∀ M ∈ ℳ, Disjoint E M
    · refine ⟨insert E ℳ, Finset.insert_subset_insert E hℳ_sub, ?_, ?_⟩
      · intro E₁ h₁ E₂ h₂ hne12
        rcases Finset.mem_insert.mp h₁ with rfl | h₁'
        · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact False.elim (hne12 rfl)
          · exact hall E₂ h₂'
        · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact (hall E₁ h₁').symm
          · exact hℳ_disj E₁ h₁' E₂ h₂' hne12
      · intro F hF
        rcases Finset.mem_insert.mp hF with rfl | hF'
        · refine ⟨F, Finset.mem_insert_self F ℳ, ?_⟩
          rcases hne F (Finset.mem_insert_self F ℋ) with ⟨x, hx⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨x, hx, hx⟩
        · rcases hℳ_max F hF' with ⟨M, hM, hnd⟩
          exact ⟨M, Finset.mem_insert_of_mem hM, hnd⟩
    · refine ⟨ℳ, Finset.Subset.trans hℳ_sub (Finset.subset_insert E ℋ), hℳ_disj, ?_⟩
      intro F hF
      rcases Finset.mem_insert.mp hF with rfl | hF'
      · by_contra hno
        apply hall
        intro M hM
        by_contra hnd
        exact hno ⟨M, hM, hnd⟩
      · exact hℳ_max F hF'

/-- Greedy disjoint hitting-set bound at `m_stop`: if `ℋ'` on `V'` is `m_stop`-bounded and not
`(p, θ_rem)`-small (`0 < θ_rem`), then the fraction of `W ∈ V'.powersetCard w_final` avoiding `ℋ'`
is at most `exp(- ((w_final - m_stop) / V'.card) ^ m_stop * θ_rem / (m_stop * p))`. -/
theorem park_pham_greedy_base {α : Type*} [DecidableEq α]
    (V' : Finset α) (ℋ' : Finset (Finset α)) {m_stop w_final : ℕ} {p θ_rem : ℝ}
    (hm_stop : 1 ≤ m_stop) (hm_w : m_stop ≤ w_final) (hw_V : w_final ≤ V'.card)
    (hℋ' : ∀ E ∈ ℋ', E ⊆ V' ∧ E.card ≤ m_stop)
    (hp : 0 < p) (hnot_small : ¬ IsPSmall p θ_rem ℋ') :
    (((V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ ℋ', ¬ E ⊆ W)).card : ℝ) /
      (V'.card.choose w_final : ℝ) ≤
      Real.exp (- ((((w_final - m_stop : ℕ) : ℝ) / (V'.card : ℝ)) ^ m_stop * θ_rem) /
        ((m_stop : ℝ) * p)) := by
  by_cases hemp_mem : ∅ ∈ ℋ'
  · have hfilter_empty : (V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ ℋ', ¬ E ⊆ W) = ∅ := by
      ext W
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro h
      exact h.2 ∅ hemp_mem (Finset.empty_subset W)
    rw [hfilter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact le_of_lt (Real.exp_pos _)
  · have hne_edges : ∀ E ∈ ℋ', E.Nonempty := by
      intro E hE
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hemp_mem hE
    rcases exists_maximal_disjoint_subfamily ℋ' hne_edges with ⟨ℳ, hℳ_sub, hℳ_disj, hℳ_max⟩
    let H : Finset α := ℳ.biUnion id
    let 𝒢hit : Finset (Finset α) := H.image (fun v ↦ ({v} : Finset α))
    have h𝒢_cov : ∀ F ∈ ℋ', ∃ U ∈ 𝒢hit, U ⊆ F := by
      intro F hF
      rcases hℳ_max F hF with ⟨M, hM, hnd⟩
      rcases Finset.not_disjoint_iff.mp hnd with ⟨v, hvF, hvM⟩
      refine ⟨{v}, Finset.mem_image.mpr ⟨v, Finset.mem_biUnion.mpr ⟨M, hM, hvM⟩, rfl⟩, ?_⟩
      exact Finset.singleton_subset_iff.mpr hvF
    have h𝒢_cost : ∑ U ∈ 𝒢hit, p ^ U.card = (H.card : ℝ) * p := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hθ_lt_Hp : θ_rem < (H.card : ℝ) * p := by
      by_contra hle
      apply hnot_small
      exact ⟨𝒢hit, h𝒢_cov, by linarith⟩
    have hH_card_le : H.card ≤ ℳ.card * m_stop := by
      calc
        H.card ≤ ∑ M ∈ ℳ, M.card := Finset.card_biUnion_le
        _ ≤ ∑ _M ∈ ℳ, m_stop := Finset.sum_le_sum (fun M hM ↦ (hℋ' M (hℳ_sub hM)).2)
        _ = ℳ.card * m_stop := by simp
    have hθ_lt_M : θ_rem ≤ (ℳ.card : ℝ) * ((m_stop : ℝ) * p) := by
      have hH_real : (H.card : ℝ) ≤ (ℳ.card : ℝ) * (m_stop : ℝ) := by exact_mod_cast hH_card_le
      have hmul := mul_le_mul_of_nonneg_right hH_real (le_of_lt hp)
      linarith
    have hV'_pos_nat : 1 ≤ V'.card := by omega
    have hV'_pos : (0 : ℝ) < (V'.card : ℝ) := Nat.cast_pos.mpr hV'_pos_nat
    have hchoose_pos_nat : 0 < V'.card.choose w_final := Nat.choose_pos hw_V
    have hchoose_pos : (0 : ℝ) < (V'.card.choose w_final : ℝ) := Nat.cast_pos.mpr hchoose_pos_nat
    let q : ℝ := ((w_final - m_stop : ℕ) : ℝ) / (V'.card : ℝ)
    have hq_nonneg : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (le_of_lt hV'_pos)
    have hq_le_one : q ≤ 1 := by
      rw [div_le_one hV'_pos]
      exact_mod_cast (by omega : w_final - m_stop ≤ V'.card)
    have hqm_nonneg : 0 ≤ q ^ m_stop := pow_nonneg hq_nonneg m_stop
    have hqm_le_one : q ^ m_stop ≤ 1 := pow_le_one₀ hq_nonneg hq_le_one
    have hℳ_avoid : ∀ A : Finset (Finset α), A ⊆ ℳ →
        (((V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ A, ¬ E ⊆ W)).card : ℝ) ≤
          (1 - q ^ m_stop) ^ A.card * (V'.card.choose w_final : ℝ) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert E₀ A hE₀A ih =>
        intro hAsub
        have hE₀ℳ : E₀ ∈ ℳ := hAsub (Finset.mem_insert_self E₀ A)
        have hE₀ℋ : E₀ ∈ ℋ' := hℳ_sub hE₀ℳ
        have hAsub' : A ⊆ ℳ := Finset.Subset.trans (Finset.subset_insert E₀ A) hAsub
        have hdisj_A : ∀ E ∈ A, Disjoint E₀ E := by
          intro E hE
          have hne : E₀ ≠ E := fun hEq ↦ hE₀A (hEq ▸ hE)
          exact hℳ_disj E₀ hE₀ℳ E (hAsub' hE) hne
        have hE₀V : E₀ ⊆ V' := (hℋ' E₀ hE₀ℋ).1
        have hE₀m : E₀.card ≤ m_stop := (hℋ' E₀ hE₀ℋ).2
        have hE₀_pos : 1 ≤ E₀.card := Finset.card_pos.mpr (hne_edges E₀ hE₀ℋ)
        have hE₀w : E₀.card ≤ w_final := le_trans hE₀m hm_w
        have hstep_nat := avoid_insert_disjoint_card_le V' E₀ hE₀V hE₀w hw_V A hdisj_A
        have hfilter_ins : (V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ insert E₀ A, ¬ E ⊆ W) =
            (V'.powersetCard w_final).filter (fun W ↦ ¬ E₀ ⊆ W ∧ ∀ E ∈ A, ¬ E ⊆ W) := by
          ext W
          simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
        rw [← hfilter_ins] at hstep_nat
        have hsub_le_choose : (V'.card - E₀.card).choose (w_final - E₀.card) ≤
            V'.card.choose w_final := by
          have hex : ((V'.powersetCard w_final).filter (fun W ↦ E₀ ⊆ W)).card ≤
              (V'.powersetCard w_final).card := Finset.card_le_card (Finset.filter_subset _ _)
          have hinj : (V'.card - E₀.card).choose (w_final - E₀.card) ≤
              ((V'.powersetCard w_final).filter (fun W ↦ E₀ ⊆ W)).card := by
            have hUcard : (V' \ E₀).card = V'.card - E₀.card := by
              have h1 := Finset.card_sdiff_add_card_inter V' E₀
              rw [Finset.inter_eq_right.mpr hE₀V] at h1
              omega
            rw [← hUcard, ← Finset.card_powersetCard]
            refine Finset.card_le_card_of_injOn (fun B ↦ E₀ ∪ B) ?_ ?_
            · intro B hB
              rw [Finset.mem_coe, Finset.mem_powersetCard] at hB
              have hd : Disjoint E₀ B := Disjoint.mono_right hB.1 disjoint_sdiff_self_right
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨⟨Finset.union_subset hE₀V (Finset.Subset.trans hB.1 Finset.sdiff_subset), ?_⟩,
                Finset.subset_union_left⟩
              rw [Finset.card_union_of_disjoint hd, hB.2]
              omega
            · intro B₁ h₁ B₂ h₂ hEq
              rw [Finset.mem_coe, Finset.mem_powersetCard] at h₁ h₂
              have hd₁ : Disjoint E₀ B₁ := Disjoint.mono_right h₁.1 disjoint_sdiff_self_right
              have hd₂ : Disjoint E₀ B₂ := Disjoint.mono_right h₂.1 disjoint_sdiff_self_right
              have hs := congrArg (fun X ↦ X \ E₀) hEq
              simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using hs
          rw [Finset.card_powersetCard] at hex
          exact le_trans hinj hex
        have hstep_real : (((V'.powersetCard w_final).filter
              (fun W ↦ ∀ E ∈ insert E₀ A, ¬ E ⊆ W)).card : ℝ) * (V'.card.choose w_final : ℝ) ≤
            (((V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ A, ¬ E ⊆ W)).card : ℝ) *
              ((V'.card.choose w_final : ℝ) -
                ((V'.card - E₀.card).choose (w_final - E₀.card) : ℝ)) := by
          have hcast : ((V'.card.choose w_final -
              (V'.card - E₀.card).choose (w_final - E₀.card) : ℕ) : ℝ) =
              (V'.card.choose w_final : ℝ) -
                ((V'.card - E₀.card).choose (w_final - E₀.card) : ℝ) :=
            Nat.cast_sub hsub_le_choose
          rw [← hcast]
          exact_mod_cast hstep_nat
        have hratio_ge : q ^ m_stop ≤
            ((V'.card - E₀.card).choose (w_final - E₀.card) : ℝ) /
              (V'.card.choose w_final : ℝ) := by
          have hq_le_qs : q ^ m_stop ≤ q ^ E₀.card :=
            pow_le_pow_of_le_one hq_nonneg hq_le_one hE₀m
          have hqs_le : q ^ E₀.card ≤ (((w_final - E₀.card : ℕ) : ℝ) / (V'.card : ℝ)) ^ E₀.card := by
            apply pow_le_pow_left₀ hq_nonneg
            apply div_le_div_of_nonneg_right _ (le_of_lt hV'_pos)
            exact_mod_cast (by omega : w_final - m_stop ≤ w_final - E₀.card)
          have hc_ge_nat := choose_sub_mul_pow_ge hE₀w hw_V
          have hc_ge_real : (V'.card.choose w_final : ℝ) * ((w_final - E₀.card : ℕ) : ℝ) ^ E₀.card ≤
              ((V'.card - E₀.card).choose (w_final - E₀.card) : ℝ) * (V'.card : ℝ) ^ E₀.card := by
            exact_mod_cast hc_ge_nat
          have hdiv_ge : (((w_final - E₀.card : ℕ) : ℝ) / (V'.card : ℝ)) ^ E₀.card ≤
              ((V'.card - E₀.card).choose (w_final - E₀.card) : ℝ) /
                (V'.card.choose w_final : ℝ) := by
            rw [div_pow, div_le_div_iff₀ (pow_pos hV'_pos E₀.card) hchoose_pos]
            linarith
          exact le_trans hq_le_qs (le_trans hqs_le hdiv_ge)
        have h1m_le : ((V'.card.choose w_final : ℝ) -
            ((V'.card - E₀.card).choose (w_final - E₀.card) : ℝ)) ≤
            (1 - q ^ m_stop) * (V'.card.choose w_final : ℝ) := by
          rw [le_div_iff₀ hchoose_pos] at hratio_ge
          linarith
        have hstep_div : (((V'.powersetCard w_final).filter
              (fun W ↦ ∀ E ∈ insert E₀ A, ¬ E ⊆ W)).card : ℝ) ≤
            (1 - q ^ m_stop) *
              (((V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ A, ¬ E ⊆ W)).card : ℝ) := by
          apply le_of_mul_le_mul_right _ hchoose_pos
          calc
            (((V'.powersetCard w_final).filter
                (fun W ↦ ∀ E ∈ insert E₀ A, ¬ E ⊆ W)).card : ℝ) * (V'.card.choose w_final : ℝ)
                ≤ (((V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ A, ¬ E ⊆ W)).card : ℝ) *
                    ((V'.card.choose w_final : ℝ) -
                      ((V'.card - E₀.card).choose (w_final - E₀.card) : ℝ)) := hstep_real
            _ ≤ (((V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ A, ¬ E ⊆ W)).card : ℝ) *
                  ((1 - q ^ m_stop) * (V'.card.choose w_final : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1m_le (Nat.cast_nonneg _)
            _ = ((1 - q ^ m_stop) *
                  (((V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ A, ¬ E ⊆ W)).card : ℝ)) *
                  (V'.card.choose w_final : ℝ) := by ring
        have hih := ih hAsub'
        rw [Finset.card_insert_of_notMem hE₀A, pow_succ']
        calc
          (((V'.powersetCard w_final).filter
              (fun W ↦ ∀ E ∈ insert E₀ A, ¬ E ⊆ W)).card : ℝ)
              ≤ (1 - q ^ m_stop) *
                  (((V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ A, ¬ E ⊆ W)).card : ℝ) :=
                hstep_div
          _ ≤ (1 - q ^ m_stop) * ((1 - q ^ m_stop) ^ A.card * (V'.card.choose w_final : ℝ)) :=
                mul_le_mul_of_nonneg_left hih (by linarith)
          _ = (1 - q ^ m_stop) * (1 - q ^ m_stop) ^ A.card * (V'.card.choose w_final : ℝ) := by
                ring
    have hsub_filter : (V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ ℋ', ¬ E ⊆ W) ⊆
        (V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ ℳ, ¬ E ⊆ W) := by
      intro W hW
      rw [Finset.mem_filter] at hW ⊢
      exact ⟨hW.1, fun E hE ↦ hW.2 E (hℳ_sub hE)⟩
    have hcard_ℋ'_le : (((V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ ℋ', ¬ E ⊆ W)).card : ℝ) ≤
        (1 - q ^ m_stop) ^ ℳ.card * (V'.card.choose w_final : ℝ) := by
      have h1 : (((V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ ℋ', ¬ E ⊆ W)).card : ℝ) ≤
          (((V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ ℳ, ¬ E ⊆ W)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_filter
      exact le_trans h1 (hℳ_avoid ℳ (Finset.Subset.refl ℳ))
    have hprob_le_pow : (((V'.powersetCard w_final).filter (fun W ↦ ∀ E ∈ ℋ', ¬ E ⊆ W)).card : ℝ) /
        (V'.card.choose w_final : ℝ) ≤ (1 - q ^ m_stop) ^ ℳ.card := by
      rw [div_le_iff₀ hchoose_pos]
      exact hcard_ℋ'_le
    have hexp_step : (1 - q ^ m_stop) ^ ℳ.card ≤ Real.exp (- (ℳ.card : ℝ) * q ^ m_stop) := by
      have h1 : 1 - q ^ m_stop ≤ Real.exp (- q ^ m_stop) := by
        linarith [Real.add_one_le_exp (- q ^ m_stop)]
      have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - q ^ m_stop) h1 ℳ.card
      have hexp_mul : Real.exp (- q ^ m_stop) ^ ℳ.card = Real.exp (- (ℳ.card : ℝ) * q ^ m_stop) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      rwa [hexp_mul] at hpow
    have hmp_pos : (0 : ℝ) < (m_stop : ℝ) * p :=
      mul_pos (Nat.cast_pos.mpr hm_stop) hp
    have hexp_mono : Real.exp (- (ℳ.card : ℝ) * q ^ m_stop) ≤
        Real.exp (- (q ^ m_stop * θ_rem) / ((m_stop : ℝ) * p)) := by
      apply Real.exp_le_exp.mpr
      have hdiv_le : θ_rem / ((m_stop : ℝ) * p) ≤ (ℳ.card : ℝ) := by
        rwa [div_le_iff₀ hmp_pos]
      have hmul_q := mul_le_mul_of_nonneg_right hdiv_le hqm_nonneg
      have heq_rhs : - (q ^ m_stop * θ_rem) / ((m_stop : ℝ) * p) =
          - (θ_rem / ((m_stop : ℝ) * p) * q ^ m_stop) := by ring
      rw [heq_rhs]
      linarith
    exact le_trans hprob_le_pow (le_trans hexp_step hexp_mono)

theorem two_slice_avoid_eq {α : Type*} [DecidableEq α]
    (V : Finset α) (ℋ : Finset (Finset α)) {w₁ w₂ : ℕ} (hw : w₁ + w₂ ≤ V.card) :
    (((V.powersetCard (w₁ + w₂)).filter (fun W ↦ ∀ S ∈ ℋ, ¬ S ⊆ W)).card : ℝ) /
      (V.card.choose (w₁ + w₂) : ℝ) =
      (∑ W₁ ∈ V.powersetCard w₁,
        (((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ S ∈ ℋ, ¬ S ⊆ W₁ ∪ W₂)).card : ℝ) /
      ((V.card.choose w₁ : ℝ) * ((V.card - w₁).choose w₂ : ℝ)) := by
  let S₁ : Finset (Σ _ : Finset α, Finset α) :=
    (V.powersetCard w₁).sigma
      (fun W₁ ↦ ((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ S ∈ ℋ, ¬ S ⊆ W₁ ∪ W₂))
  let S₂ : Finset (Σ _ : Finset α, Finset α) :=
    ((V.powersetCard (w₁ + w₂)).filter (fun W ↦ ∀ S ∈ ℋ, ¬ S ⊆ W)).sigma
      (fun W ↦ W.powersetCard w₁)
  have hS₁_card : S₁.card =
      ∑ W₁ ∈ V.powersetCard w₁,
        (((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ S ∈ ℋ, ¬ S ⊆ W₁ ∪ W₂)).card :=
    Finset.card_sigma _ _
  have hS₂_card : S₂.card =
      ((V.powersetCard (w₁ + w₂)).filter (fun W ↦ ∀ S ∈ ℋ, ¬ S ⊆ W)).card *
        (w₁ + w₂).choose w₁ := by
    rw [Finset.card_sigma]
    have hc : ∀ W ∈ (V.powersetCard (w₁ + w₂)).filter (fun W ↦ ∀ S ∈ ℋ, ¬ S ⊆ W),
        (W.powersetCard w₁).card = (w₁ + w₂).choose w₁ := by
      intro W hW
      rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  have hle₁ : S₁.card ≤ S₂.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_
    · rintro ⟨W₁, W₂⟩ hp
      simp only [S₁, Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard,
        Finset.mem_filter] at hp
      rcases hp with ⟨⟨hW₁V, hW₁c⟩, ⟨hW₂V, hW₂c⟩, havoid⟩
      have hd : Disjoint W₁ W₂ := Disjoint.mono_right hW₂V disjoint_sdiff_self_right
      simp only [S₂, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨Finset.union_subset hW₁V (Finset.Subset.trans hW₂V Finset.sdiff_subset), ?_⟩,
        havoid⟩, Finset.subset_union_left, hW₁c⟩
      rw [Finset.card_union_of_disjoint hd, hW₁c, hW₂c]
    · rintro ⟨W₁, W₂⟩ h₁ ⟨W₁', W₂'⟩ h₂ hEq
      have hW₁ : W₁ = W₁' := congrArg (fun x : Σ _ : Finset α, Finset α ↦ x.2) hEq
      have hU : W₁ ∪ W₂ = W₁' ∪ W₂' := congrArg Sigma.fst hEq
      subst hW₁
      simp only [S₁, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_powersetCard] at h₁ h₂
      have hd₁ : Disjoint W₁ W₂ := Disjoint.mono_right h₁.2.1.1 disjoint_sdiff_self_right
      have hd₂ : Disjoint W₁ W₂' := Disjoint.mono_right h₂.2.1.1 disjoint_sdiff_self_right
      have hs := congrArg (fun X ↦ X \ W₁) hU
      have hW₂ : W₂ = W₂' := by
        simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using hs
      subst hW₂
      rfl
  have hle₂ : S₂.card ≤ S₁.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ ⟨p.2, p.1 \ p.2⟩) ?_ ?_
    · rintro ⟨W, W₁⟩ hp
      simp only [S₂, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨⟨hWV, hWc⟩, havoid⟩, hW₁W, hW₁c⟩
      have hu : W₁ ∪ (W \ W₁) = W := Finset.union_sdiff_of_subset hW₁W
      have hsdiff_c : (W \ W₁).card = w₂ := by
        have h1 := Finset.card_sdiff_add_card_inter W W₁
        rw [Finset.inter_eq_right.mpr hW₁W, hWc, hW₁c] at h1
        omega
      simp only [S₁, Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter]
      refine ⟨⟨Finset.Subset.trans hW₁W hWV, hW₁c⟩,
        ⟨Finset.sdiff_subset_sdiff hWV (Finset.Subset.refl W₁), hsdiff_c⟩, ?_⟩
      rwa [hu]
    · rintro ⟨W, W₁⟩ h₁ ⟨W', W₁'⟩ h₂ hEq
      have hW₁ : W₁ = W₁' := congrArg Sigma.fst hEq
      have hsd : W \ W₁ = W' \ W₁' := congrArg (fun x : Σ _ : Finset α, Finset α ↦ x.2) hEq
      subst hW₁
      simp only [S₂, Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at h₁ h₂
      have hW : W = W' := by
        rw [← Finset.union_sdiff_of_subset h₁.2.1, ← Finset.union_sdiff_of_subset h₂.2.1, hsd]
      subst hW
      rfl
  have hScard_eq : S₁.card = S₂.card := le_antisymm hle₁ hle₂
  have hcmul : V.card.choose (w₁ + w₂) * (w₁ + w₂).choose w₁ =
      V.card.choose w₁ * (V.card - w₁).choose w₂ := by
    have hm := Nat.choose_mul (n := V.card) (Nat.le_add_right w₁ w₂)
    simpa [Nat.add_sub_cancel_left] using hm
  have hc1_pos : (0 : ℝ) < (V.card.choose (w₁ + w₂) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hw)
  have hc2_pos : (0 : ℝ) < ((w₁ + w₂).choose w₁ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right w₁ w₂))
  have hprod_pos : (0 : ℝ) < (V.card.choose w₁ : ℝ) * ((V.card - w₁).choose w₂ : ℝ) := by
    have hcmul_r : (V.card.choose (w₁ + w₂) : ℝ) * ((w₁ + w₂).choose w₁ : ℝ) =
        (V.card.choose w₁ : ℝ) * ((V.card - w₁).choose w₂ : ℝ) := by exact_mod_cast hcmul
    rw [← hcmul_r]
    exact mul_pos hc1_pos hc2_pos
  rw [← Nat.cast_sum, ← hS₁_card, hScard_eq, hS₂_card]
  rw [div_eq_div_iff (ne_of_gt hc1_pos) (ne_of_gt hprod_pos)]
  have hcmul_r : (V.card.choose (w₁ + w₂) : ℝ) * ((w₁ + w₂).choose w₁ : ℝ) =
      (V.card.choose w₁ : ℝ) * ((V.card - w₁).choose w₂ : ℝ) := by exact_mod_cast hcmul
  push_cast
  rw [← hcmul_r]
  ring

theorem park_pham_inductive_step {α : Type*} [DecidableEq α]
    (V : Finset α) (ℋ : Finset (Finset α)) {ℓ w₁ w₂ m₀ : ℕ} {p θ δ L ε₂ : ℝ}
    (hℋ : ∀ S ∈ ℋ, S ⊆ V ∧ S.card ≤ ℓ)
    (hm₀ : 1 ≤ m₀) (hm₀ℓ : m₀ ≤ ℓ) (hwℓ : w₁ + ℓ ≤ V.card) (hw12 : w₁ + w₂ ≤ V.card)
    (hp : 0 < p) (hL : 0 < L) (hδ : 0 < δ)
    (hw₁ : L * p * (V.card : ℝ) ≤ (w₁ : ℝ))
    (hnot_small : ¬ IsPSmall p θ ℋ)
    (hε₂_nonneg : 0 ≤ ε₂)
    (hnext : ∀ (V' : Finset α) (ℋ' : Finset (Finset α)),
      V'.card = V.card - w₁ →
      (∀ E ∈ ℋ', E ⊆ V' ∧ E.card ≤ m₀ - 1) →
      ¬ IsPSmall p (θ - δ) ℋ' →
      (((V'.powersetCard w₂).filter (fun W₂ ↦ ∀ E ∈ ℋ', ¬ E ⊆ W₂)).card : ℝ) /
        (V'.card.choose w₂ : ℝ) ≤ ε₂) :
    (((V.powersetCard (w₁ + w₂)).filter (fun W ↦ ∀ S ∈ ℋ, ¬ S ⊆ W)).card : ℝ) /
      (V.card.choose (w₁ + w₂) : ℝ) ≤
      (1 / δ) * (2 : ℝ) ^ ℓ * (∑ m ∈ Finset.Icc m₀ ℓ, (1 / L) ^ m) + ε₂ := by
  rw [two_slice_avoid_eq V ℋ hw12]
  have hw₁V : w₁ ≤ V.card := by omega
  have hw₂V' : w₂ ≤ V.card - w₁ := by omega
  have hc₁_pos : (0 : ℝ) < (V.card.choose w₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw₁V)
  have hc₂_pos : (0 : ℝ) < ((V.card - w₁).choose w₂ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw₂V')
  let Wexp : Finset (Finset α) :=
    (V.powersetCard w₁).filter (fun W₁ ↦ δ < ∑ U ∈ cheapCover ℋ m₀ W₁, p ^ U.card)
  have hmarkov : (Wexp.card : ℝ) ≤
      (1 / δ) * ((V.card.choose w₁ : ℝ) * (2 : ℝ) ^ ℓ *
        ∑ m ∈ Finset.Icc m₀ ℓ, (1 / L) ^ m) := by
    have hsum_ge : δ * (Wexp.card : ℝ) ≤
        ∑ W₁ ∈ V.powersetCard w₁, ∑ U ∈ cheapCover ℋ m₀ W₁, p ^ U.card := by
      have hsub : Wexp ⊆ V.powersetCard w₁ := Finset.filter_subset _ _
      have hnn : ∀ W₁ ∈ V.powersetCard w₁, W₁ ∉ Wexp →
          0 ≤ ∑ U ∈ cheapCover ℋ m₀ W₁, p ^ U.card :=
        fun _ _ _ ↦ Finset.sum_nonneg (fun U _ ↦ pow_nonneg (le_of_lt hp) U.card)
      calc
        δ * (Wexp.card : ℝ) = ∑ _W₁ ∈ Wexp, δ := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ W₁ ∈ Wexp, ∑ U ∈ cheapCover ℋ m₀ W₁, p ^ U.card :=
              Finset.sum_le_sum (fun W₁ hW₁ ↦ le_of_lt (Finset.mem_filter.mp hW₁).2)
        _ ≤ ∑ W₁ ∈ V.powersetCard w₁, ∑ U ∈ cheapCover ℋ m₀ W₁, p ^ U.card :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    have hcov := park_pham_cover_bound V ℋ ℓ w₁ m₀ hℋ hm₀ hm₀ℓ hwℓ p L hp hL hw₁
    have hcomb := le_trans hsum_ge hcov
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]
    exact hcomb
  have hterm_bound : ∀ W₁ ∈ V.powersetCard w₁,
      ((((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ S ∈ ℋ, ¬ S ⊆ W₁ ∪ W₂)).card : ℝ) ≤
        (if W₁ ∈ Wexp then (1 : ℝ) else ε₂) * ((V.card - w₁).choose w₂ : ℝ) := by
    intro W₁ hW₁
    rcases Finset.mem_powersetCard.mp hW₁ with ⟨hW₁V, hW₁c⟩
    have hV'c : (V \ W₁).card = V.card - w₁ := by
      have h1 := Finset.card_sdiff_add_card_inter V W₁
      rw [Finset.inter_eq_right.mpr hW₁V, hW₁c] at h1
      omega
    by_cases hmem_exp : W₁ ∈ Wexp
    · simp only [if_pos hmem_exp, one_mul]
      have hle : (((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ S ∈ ℋ, ¬ S ⊆ W₁ ∪ W₂)).card ≤
          (V.card - w₁).choose w₂ := by
        calc
          (((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ S ∈ ℋ, ¬ S ⊆ W₁ ∪ W₂)).card
              ≤ ((V \ W₁).powersetCard w₂).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = (V.card - w₁).choose w₂ := by rw [Finset.card_powersetCard, hV'c]
      exact_mod_cast hle
    · simp only [if_neg hmem_exp]
      have hcheap_le : ∑ U ∈ cheapCover ℋ m₀ W₁, p ^ U.card ≤ δ := by
        by_contra hgt
        apply hmem_exp
        exact Finset.mem_filter.mpr ⟨hW₁, by linarith⟩
      by_cases hhit : ∃ S ∈ ℋ, S ⊆ W₁
      · rcases hhit with ⟨S₀, hS₀, hS₀W₁⟩
        have hempty : ((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ S ∈ ℋ, ¬ S ⊆ W₁ ∪ W₂) = ∅ := by
          ext W₂
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          intro h
          exact h.2 S₀ hS₀ (Finset.Subset.trans hS₀W₁ Finset.subset_union_left)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg hε₂_nonneg (le_of_lt hc₂_pos)
      · let ℋ' := remHypergraph ℋ m₀ W₁
        have hℋ'_bound : ∀ E ∈ ℋ', E ⊆ V \ W₁ ∧ E.card ≤ m₀ - 1 := by
          intro E hE
          rcases Finset.mem_image.mp hE with ⟨S, hSsdiff, rfl⟩
          have hSℋ : S ∈ ℋ := (Finset.mem_sdiff.mp hSsdiff).1
          have hstep := (park_pham_step ℋ m₀ W₁).2.2.1 S hSsdiff
          refine ⟨Finset.Subset.trans (minFrag_subset_sdiff ℋ W₁ S)
            (Finset.sdiff_subset_sdiff (hℋ S hSℋ).1 (Finset.Subset.refl W₁)), ?_⟩
          omega
        have hnot_small' : ¬ IsPSmall p (θ - δ) ℋ' := by
          rintro ⟨𝒢', hcov', hcost'⟩
          apply hnot_small
          refine ⟨cheapCover ℋ m₀ W₁ ∪ 𝒢', ?_, ?_⟩
          · intro S hS
            by_cases hSg : S ∈ goodSet ℋ m₀ W₁
            · rcases (park_pham_step ℋ m₀ W₁).2.1 S hSg with ⟨U, hU, hUS⟩
              exact ⟨U, Finset.mem_union_left _ hU, hUS⟩
            · have hE : minFrag ℋ W₁ S ∈ ℋ' :=
                Finset.mem_image.mpr ⟨S, Finset.mem_sdiff.mpr ⟨hS, hSg⟩, rfl⟩
              rcases hcov' _ hE with ⟨U, hU, hUE⟩
              exact ⟨U, Finset.mem_union_right _ hU,
                Finset.Subset.trans hUE (minFrag_subset ℋ W₁ S)⟩
          · have hunion_le : ∑ U ∈ cheapCover ℋ m₀ W₁ ∪ 𝒢', p ^ U.card ≤
                (∑ U ∈ cheapCover ℋ m₀ W₁, p ^ U.card) + ∑ U ∈ 𝒢', p ^ U.card := by
              have hiu := Finset.sum_union_inter (f := fun U : Finset α ↦ p ^ U.card)
                (s₁ := cheapCover ℋ m₀ W₁) (s₂ := 𝒢')
              have hinn : 0 ≤ ∑ U ∈ cheapCover ℋ m₀ W₁ ∩ 𝒢', p ^ U.card :=
                Finset.sum_nonneg (fun U _ ↦ pow_nonneg (le_of_lt hp) U.card)
              linarith
            linarith
        have hsub_W₂ : ((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ S ∈ ℋ, ¬ S ⊆ W₁ ∪ W₂) ⊆
            ((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ E ∈ ℋ', ¬ E ⊆ W₂) := by
          intro W₂ hW₂
          rw [Finset.mem_filter] at hW₂ ⊢
          refine ⟨hW₂.1, ?_⟩
          intro E hE hEW₂
          rcases Finset.mem_image.mp hE with ⟨S, hSsdiff, rfl⟩
          have hSℋ : S ∈ ℋ := (Finset.mem_sdiff.mp hSsdiff).1
          rcases minFrag_exists_edge (W := W₁) hSℋ with ⟨S', hS'ℋ, _, hfrag⟩
          apply hW₂.2 S' hS'ℋ
          intro x hxS'
          by_cases hxW₁ : x ∈ W₁
          · exact Finset.mem_union_left _ hxW₁
          · apply Finset.mem_union_right
            apply hEW₂
            rw [hfrag]
            exact Finset.mem_sdiff.mpr ⟨hxS', hxW₁⟩
        have hnext_app := hnext (V \ W₁) ℋ' hV'c hℋ'_bound hnot_small'
        rw [hV'c, div_le_iff₀ hc₂_pos] at hnext_app
        have hcard_le : ((((V \ W₁).powersetCard w₂).filter
              (fun W₂ ↦ ∀ S ∈ ℋ, ¬ S ⊆ W₁ ∪ W₂)).card : ℝ) ≤
            ((((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ E ∈ ℋ', ¬ E ⊆ W₂)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_W₂
        exact le_trans hcard_le hnext_app
  have hsum_le : (∑ W₁ ∈ V.powersetCard w₁,
        ((((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ S ∈ ℋ, ¬ S ⊆ W₁ ∪ W₂)).card : ℝ)) ≤
      ((Wexp.card : ℝ) + ε₂ * (V.card.choose w₁ : ℝ)) * ((V.card - w₁).choose w₂ : ℝ) := by
    calc
      (∑ W₁ ∈ V.powersetCard w₁,
          ((((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ S ∈ ℋ, ¬ S ⊆ W₁ ∪ W₂)).card : ℝ))
          ≤ ∑ W₁ ∈ V.powersetCard w₁,
              (if W₁ ∈ Wexp then (1 : ℝ) else ε₂) * ((V.card - w₁).choose w₂ : ℝ) :=
            Finset.sum_le_sum hterm_bound
      _ = (∑ W₁ ∈ V.powersetCard w₁, (if W₁ ∈ Wexp then (1 : ℝ) else ε₂)) *
            ((V.card - w₁).choose w₂ : ℝ) := by rw [← Finset.sum_mul]
      _ ≤ ((Wexp.card : ℝ) + ε₂ * (V.card.choose w₁ : ℝ)) *
            ((V.card - w₁).choose w₂ : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt hc₂_pos)
            have hsplit := (Finset.sum_filter_add_sum_filter_not (V.powersetCard w₁)
              (fun W₁ ↦ W₁ ∈ Wexp) (fun W₁ ↦ if W₁ ∈ Wexp then (1 : ℝ) else ε₂)).symm
            rw [hsplit]
            have h1_eq : ∑ x ∈ (V.powersetCard w₁).filter (fun W₁ ↦ W₁ ∈ Wexp),
                (if x ∈ Wexp then (1 : ℝ) else ε₂) = (Wexp.card : ℝ) := by
              have hf : (V.powersetCard w₁).filter (fun W₁ ↦ W₁ ∈ Wexp) = Wexp := by
                ext W₁; simp only [Wexp, Finset.mem_filter]; tauto
              rw [hf, Finset.sum_congr rfl (fun x hx ↦ if_pos hx)]
              simp
            have h2_le : ∑ x ∈ (V.powersetCard w₁).filter (fun W₁ ↦ W₁ ∉ Wexp),
                (if x ∈ Wexp then (1 : ℝ) else ε₂) ≤ ε₂ * (V.card.choose w₁ : ℝ) := by
              have hg : ∑ x ∈ (V.powersetCard w₁).filter (fun W₁ ↦ W₁ ∉ Wexp),
                  (if x ∈ Wexp then (1 : ℝ) else ε₂) =
                  (((V.powersetCard w₁).filter (fun W₁ ↦ W₁ ∉ Wexp)).card : ℝ) * ε₂ := by
                rw [Finset.sum_congr rfl (fun x hx ↦ if_neg (Finset.mem_filter.mp hx).2)]
                simp [Finset.sum_const, nsmul_eq_mul]
              rw [hg, mul_comm]
              apply mul_le_mul_of_nonneg_left _ hε₂_nonneg
              have hc_le : ((V.powersetCard w₁).filter (fun W₁ ↦ W₁ ∉ Wexp)).card ≤
                  V.card.choose w₁ := by
                calc
                  ((V.powersetCard w₁).filter (fun W₁ ↦ W₁ ∉ Wexp)).card
                      ≤ (V.powersetCard w₁).card := Finset.card_le_card (Finset.filter_subset _ _)
                  _ = V.card.choose w₁ := Finset.card_powersetCard _ _
              exact_mod_cast hc_le
            linarith
  rw [div_le_iff₀ (mul_pos hc₁_pos hc₂_pos)]
  calc
    (∑ W₁ ∈ V.powersetCard w₁,
        ((((V \ W₁).powersetCard w₂).filter (fun W₂ ↦ ∀ S ∈ ℋ, ¬ S ⊆ W₁ ∪ W₂)).card : ℝ))
        ≤ ((Wexp.card : ℝ) + ε₂ * (V.card.choose w₁ : ℝ)) * ((V.card - w₁).choose w₂ : ℝ) :=
          hsum_le
    _ ≤ ((1 / δ) * ((V.card.choose w₁ : ℝ) * (2 : ℝ) ^ ℓ *
          ∑ m ∈ Finset.Icc m₀ ℓ, (1 / L) ^ m) + ε₂ * (V.card.choose w₁ : ℝ)) *
          ((V.card - w₁).choose w₂ : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hc₂_pos)
          linarith [hmarkov]
    _ = ((1 / δ) * (2 : ℝ) ^ ℓ * (∑ m ∈ Finset.Icc m₀ ℓ, (1 / L) ^ m) + ε₂) *
          ((V.card.choose w₁ : ℝ) * ((V.card - w₁).choose w₂ : ℝ)) := by ring

theorem park_pham_threshold_gen {α : Type*} [DecidableEq α]
    (t : ℕ) (V : Finset α) (ℋ : Finset (Finset α))
    (ℓ_seq w : ℕ → ℕ) (w_final : ℕ) (p θ : ℝ) (L δ : ℕ → ℝ)
    (hℋ : ∀ S ∈ ℋ, S ⊆ V ∧ S.card ≤ ℓ_seq 0)
    (hℓ_dec : ∀ r < t, ℓ_seq (r + 1) + 1 ≤ ℓ_seq r)
    (hm_stop : 1 ≤ ℓ_seq t) (hm_w : ℓ_seq t ≤ w_final)
    (hw_tot : (∑ r ∈ Finset.range t, w r) + w_final ≤ V.card)
    (hw_step : ∀ r < t, (∑ j ∈ Finset.range (r + 1), w j) + ℓ_seq r ≤ V.card)
    (hp : 0 < p) (hL : ∀ r < t, 0 < L r) (hδ : ∀ r < t, 0 < δ r)
    (hL_w : ∀ r < t, L r * p * ((V.card - ∑ j ∈ Finset.range r, w j : ℕ) : ℝ) ≤ (w r : ℝ))
    (hθ_rem : ∑ r ∈ Finset.range t, δ r < θ)
    (hnot_small : ¬ IsPSmall p θ ℋ) :
    let w_tot := (∑ r ∈ Finset.range t, w r) + w_final
    let n_rem := V.card - ∑ r ∈ Finset.range t, w r
    let θ_rem := θ - ∑ r ∈ Finset.range t, δ r
    (((V.powersetCard w_tot).filter (fun W ↦ ∀ S ∈ ℋ, ¬ S ⊆ W)).card : ℝ) /
      (V.card.choose w_tot : ℝ) ≤
      (∑ r ∈ Finset.range t,
        (1 / δ r) * (2 : ℝ) ^ (ℓ_seq r) *
          ∑ m ∈ Finset.Icc (ℓ_seq (r + 1) + 1) (ℓ_seq r), (1 / L r) ^ m) +
      Real.exp (- ((((w_final - ℓ_seq t : ℕ) : ℝ) / (n_rem : ℝ)) ^ (ℓ_seq t) * θ_rem) /
        ((ℓ_seq t : ℝ) * p)) := by
  induction t generalizing V ℋ ℓ_seq w θ L δ with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, sub_zero] at hw_tot ⊢
    exact park_pham_greedy_base V ℋ hm_stop hm_w hw_tot hℋ hp hnot_small
  | succ t ih =>
    intro w_tot n_rem θ_rem
    have hw_split : w_tot = w 0 + ((∑ r ∈ Finset.range t, w (r + 1)) + w_final) := by
      dsimp [w_tot]
      rw [Finset.sum_range_succ']
      omega
    let ε₂ : ℝ :=
      (∑ r ∈ Finset.range t,
        (1 / δ (r + 1)) * (2 : ℝ) ^ (ℓ_seq (r + 1)) *
          ∑ m ∈ Finset.Icc (ℓ_seq (r + 2) + 1) (ℓ_seq (r + 1)), (1 / L (r + 1)) ^ m) +
      Real.exp (- ((((w_final - ℓ_seq (t + 1) : ℕ) : ℝ) / (n_rem : ℝ)) ^ (ℓ_seq (t + 1)) * θ_rem) /
        ((ℓ_seq (t + 1) : ℝ) * p))
    have hε₂_nonneg : 0 ≤ ε₂ := by
      apply add_nonneg
      · apply Finset.sum_nonneg
        intro r hr
        have hr' : r + 1 < t + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hr)
        have hδr : 0 < δ (r + 1) := hδ (r + 1) hr'
        have hLr : 0 < L (r + 1) := hL (r + 1) hr'
        apply mul_nonneg (mul_nonneg (by positivity) (by positivity))
        exact Finset.sum_nonneg (fun m _ ↦ by positivity)
      · exact le_of_lt (Real.exp_pos _)
    have hw0_ℓ : w 0 + ℓ_seq 0 ≤ V.card := by
      simpa using hw_step 0 (Nat.zero_lt_succ t)
    have hw0_12 : w 0 + ((∑ r ∈ Finset.range t, w (r + 1)) + w_final) ≤ V.card := by
      rw [← hw_split]
      exact hw_tot
    have hL0_w : L 0 * p * (V.card : ℝ) ≤ (w 0 : ℝ) := by
      simpa using hL_w 0 (Nat.zero_lt_succ t)
    have hstep0 := park_pham_inductive_step V ℋ hℋ
      (Nat.le_add_left 1 (ℓ_seq 1)) (hℓ_dec 0 (Nat.zero_lt_succ t)) hw0_ℓ hw0_12
      hp (hL 0 (Nat.zero_lt_succ t)) (hδ 0 (Nat.zero_lt_succ t)) hL0_w hnot_small hε₂_nonneg
      (fun V' ℋ' hV'c hℋ' hnot_small' ↦ by
        have hn_rem_eq : V'.card - ∑ r ∈ Finset.range t, w (r + 1) = n_rem := by
          dsimp [n_rem]
          rw [hV'c, Finset.sum_range_succ']
          omega
        have hθ_rem_eq : (θ - δ 0) - ∑ r ∈ Finset.range t, δ (r + 1) = θ_rem := by
          dsimp [θ_rem]
          rw [Finset.sum_range_succ']
          ring
        have hih := ih V' ℋ' (fun r ↦ ℓ_seq (r + 1)) (fun r ↦ w (r + 1)) (θ - δ 0)
          (fun r ↦ L (r + 1)) (fun r ↦ δ (r + 1))
          (by simpa using hℋ')
          (fun r hr ↦ hℓ_dec (r + 1) (Nat.succ_lt_succ hr))
          hm_stop hm_w
          (by omega)
          (fun r hr ↦ by
            have hs := hw_step (r + 1) (Nat.succ_lt_succ hr)
            rw [Finset.sum_range_succ' w (r + 1)] at hs
            omega)
          (fun r hr ↦ hL (r + 1) (Nat.succ_lt_succ hr))
          (fun r hr ↦ hδ (r + 1) (Nat.succ_lt_succ hr))
          (fun r hr ↦ by
            have hl := hL_w (r + 1) (Nat.succ_lt_succ hr)
            have hsub_eq : V'.card - ∑ j ∈ Finset.range r, w (j + 1) =
                V.card - ∑ j ∈ Finset.range (r + 1), w j := by
              rw [hV'c, Finset.sum_range_succ' w r]
              omega
            rwa [hsub_eq])
          (by
            rw [Finset.sum_range_succ'] at hθ_rem
            linarith)
          hnot_small'
        dsimp at hih
        rwa [hn_rem_eq, hθ_rem_eq] at hih)
    rw [hw_split]
    calc
      (((V.powersetCard (w 0 + ((∑ r ∈ Finset.range t, w (r + 1)) + w_final))).filter
          (fun W ↦ ∀ S ∈ ℋ, ¬ S ⊆ W)).card : ℝ) /
          (V.card.choose (w 0 + ((∑ r ∈ Finset.range t, w (r + 1)) + w_final)) : ℝ)
          ≤ (1 / δ 0) * (2 : ℝ) ^ (ℓ_seq 0) *
              (∑ m ∈ Finset.Icc (ℓ_seq 1 + 1) (ℓ_seq 0), (1 / L 0) ^ m) + ε₂ := hstep0
      _ = (∑ r ∈ Finset.range (t + 1),
            (1 / δ r) * (2 : ℝ) ^ (ℓ_seq r) *
              ∑ m ∈ Finset.Icc (ℓ_seq (r + 1) + 1) (ℓ_seq r), (1 / L r) ^ m) +
            Real.exp (- ((((w_final - ℓ_seq (t + 1) : ℕ) : ℝ) / (n_rem : ℝ)) ^ (ℓ_seq (t + 1)) *
              θ_rem) / ((ℓ_seq (t + 1) : ℝ) * p)) := by
            dsimp [ε₂]
            rw [Finset.sum_range_succ']
            ring

/-- **Iterated Park–Pham Quantitative Threshold Corollary (`park_pham_threshold`)**:
if an `ℓ_seq 0`-bounded hypergraph `ℋ` on `V` is not `(p, 1 / 2)`-small, iterating `t` fragment-cover
steps down to `m_stop = ℓ_seq t` (`1 ≤ m_stop`) followed by greedy disjoint hitting-set extraction
on a final slice `w_final` bounds the fraction of `W ∈ V.powersetCard w_tot` containing no edge
of `ℋ`. -/
theorem park_pham_threshold {α : Type*} [DecidableEq α]
    (t : ℕ) (V : Finset α) (ℋ : Finset (Finset α))
    (ℓ_seq w : ℕ → ℕ) (w_final : ℕ) (p : ℝ) (L δ : ℕ → ℝ)
    (hℋ : ∀ S ∈ ℋ, S ⊆ V ∧ S.card ≤ ℓ_seq 0)
    (hℓ_dec : ∀ r < t, ℓ_seq (r + 1) + 1 ≤ ℓ_seq r)
    (hm_stop : 1 ≤ ℓ_seq t) (hm_w : ℓ_seq t ≤ w_final)
    (hw_tot : (∑ r ∈ Finset.range t, w r) + w_final ≤ V.card)
    (hw_step : ∀ r < t, (∑ j ∈ Finset.range (r + 1), w j) + ℓ_seq r ≤ V.card)
    (hp : 0 < p) (hL : ∀ r < t, 0 < L r) (hδ : ∀ r < t, 0 < δ r)
    (hL_w : ∀ r < t, L r * p * (V.card : ℝ) ≤ (w r : ℝ))
    (hδ_sum : ∑ r ∈ Finset.range t, δ r ≤ 1 / 4)
    (hnot_small : ¬ IsPSmall p (1 / 2) ℋ) :
    let w_tot := (∑ r ∈ Finset.range t, w r) + w_final
    let m_stop := ℓ_seq t
    (((V.powersetCard w_tot).filter (fun W ↦ ∀ S ∈ ℋ, ¬ S ⊆ W)).card : ℝ) /
      (V.card.choose w_tot : ℝ) ≤
      (∑ r ∈ Finset.range t,
        (1 / δ r) * (2 : ℝ) ^ (ℓ_seq r) *
          ∑ m ∈ Finset.Icc (ℓ_seq (r + 1) + 1) (ℓ_seq r), (1 / L r) ^ m) +
      Real.exp (- (((w_final - m_stop : ℕ) : ℝ) / (V.card : ℝ)) ^ m_stop /
        (4 * (m_stop : ℝ) * p)) := by
  intro w_tot m_stop
  have hL_w_sub : ∀ r < t,
      L r * p * ((V.card - ∑ j ∈ Finset.range r, w j : ℕ) : ℝ) ≤ (w r : ℝ) := by
    intro r hr
    have hsub_le : ((V.card - ∑ j ∈ Finset.range r, w j : ℕ) : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast Nat.sub_le V.card _
    have hLr_pos : 0 < L r := hL r hr
    exact le_trans (mul_le_mul_of_nonneg_left hsub_le (by positivity)) (hL_w r hr)
  have hθ_rem_lt : ∑ r ∈ Finset.range t, δ r < 1 / 2 := by linarith
  have hgen := park_pham_threshold_gen t V ℋ ℓ_seq w w_final p (1 / 2) L δ
    hℋ hℓ_dec hm_stop hm_w hw_tot hw_step hp hL hδ hL_w_sub hθ_rem_lt hnot_small
  dsimp at hgen
  refine le_trans hgen (add_le_add_right ?_ _)
  apply Real.exp_le_exp.mpr
  let n_rem := V.card - ∑ r ∈ Finset.range t, w r
  have hn_rem_pos_nat : 1 ≤ n_rem := by omega
  have hn_rem_pos : (0 : ℝ) < (n_rem : ℝ) := Nat.cast_pos.mpr hn_rem_pos_nat
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ V.card)
  have hn_le_V : (n_rem : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast Nat.sub_le V.card _
  have hq_le : ((w_final - m_stop : ℕ) : ℝ) / (V.card : ℝ) ≤
      ((w_final - m_stop : ℕ) / (n_rem : ℝ)) := by
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn_rem_pos hn_le_V
  have hpow_le : (((w_final - m_stop : ℕ) : ℝ) / (V.card : ℝ)) ^ m_stop ≤
      (((w_final - m_stop : ℕ) : ℝ) / (n_rem : ℝ)) ^ m_stop :=
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (le_of_lt hV_pos)) hq_le m_stop
  have hθ_ge : (1 : ℝ) / 4 ≤ 1 / 2 - ∑ r ∈ Finset.range t, δ r := by linarith
  have hnum_le : (((w_final - m_stop : ℕ) : ℝ) / (V.card : ℝ)) ^ m_stop * (1 / 4) ≤
      (((w_final - m_stop : ℕ) : ℝ) / (n_rem : ℝ)) ^ m_stop *
        (1 / 2 - ∑ r ∈ Finset.range t, δ r) := by
    apply mul_le_mul hpow_le hθ_ge (by norm_num)
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_rem_pos)) m_stop
  have hmp_pos : (0 : ℝ) < (m_stop : ℝ) * p := mul_pos (Nat.cast_pos.mpr hm_stop) hp
  have hdiv_le := div_le_div_of_nonneg_right hnum_le (le_of_lt hmp_pos)
  have heq_lhs : - (((w_final - m_stop : ℕ) : ℝ) / (V.card : ℝ)) ^ m_stop /
      (4 * (m_stop : ℝ) * p) =
      - ((((w_final - m_stop : ℕ) : ℝ) / (V.card : ℝ)) ^ m_stop * (1 / 4) /
        ((m_stop : ℝ) * p)) := by ring
  have heq_rhs : - ((((w_final - m_stop : ℕ) : ℝ) / (n_rem : ℝ)) ^ m_stop *
      (1 / 2 - ∑ r ∈ Finset.range t, δ r)) / ((m_stop : ℝ) * p) =
      - ((((w_final - m_stop : ℕ) : ℝ) / (n_rem : ℝ)) ^ m_stop *
        (1 / 2 - ∑ r ∈ Finset.range t, δ r) / ((m_stop : ℝ) * p)) := by ring
  rw [heq_lhs, heq_rhs]
  exact neg_le_neg hdiv_le

/-- Spread version of `park_pham_threshold`: if `ℋ` admits a `(p / 2)`-spread probability
distribution `ν`, the exact same upper bound holds on the fraction of `W ∈ V.powersetCard w_tot`
containing no edge of `ℋ`. -/
theorem park_pham_threshold_spread {α : Type*} [DecidableEq α]
    (t : ℕ) (V : Finset α) (ℋ : Finset (Finset α)) (ν : Finset α → ℝ)
    (ℓ_seq w : ℕ → ℕ) (w_final : ℕ) (p : ℝ) (L δ : ℕ → ℝ)
    (hℋ : ∀ S ∈ ℋ, S ⊆ V ∧ S.card ≤ ℓ_seq 0)
    (hℓ_dec : ∀ r < t, ℓ_seq (r + 1) + 1 ≤ ℓ_seq r)
    (hm_stop : 1 ≤ ℓ_seq t) (hm_w : ℓ_seq t ≤ w_final)
    (hw_tot : (∑ r ∈ Finset.range t, w r) + w_final ≤ V.card)
    (hw_step : ∀ r < t, (∑ j ∈ Finset.range (r + 1), w j) + ℓ_seq r ≤ V.card)
    (hp : 0 < p) (hspread : IsSpread (p / 2) ℋ ν)
    (hL : ∀ r < t, 0 < L r) (hδ : ∀ r < t, 0 < δ r)
    (hL_w : ∀ r < t, L r * p * (V.card : ℝ) ≤ (w r : ℝ))
    (hδ_sum : ∑ r ∈ Finset.range t, δ r ≤ 1 / 4) :
    let w_tot := (∑ r ∈ Finset.range t, w r) + w_final
    let m_stop := ℓ_seq t
    (((V.powersetCard w_tot).filter (fun W ↦ ∀ S ∈ ℋ, ¬ S ⊆ W)).card : ℝ) /
      (V.card.choose w_tot : ℝ) ≤
      (∑ r ∈ Finset.range t,
        (1 / δ r) * (2 : ℝ) ^ (ℓ_seq r) *
          ∑ m ∈ Finset.Icc (ℓ_seq (r + 1) + 1) (ℓ_seq r), (1 / L r) ^ m) +
      Real.exp (- (((w_final - m_stop : ℕ) : ℝ) / (V.card : ℝ)) ^ m_stop /
        (4 * (m_stop : ℝ) * p)) :=
  park_pham_threshold t V ℋ ℓ_seq w w_final p L δ hℋ hℓ_dec hm_stop hm_w hw_tot hw_step hp
    hL hδ hL_w hδ_sum (not_isPSmall_half_of_isSpread_half (le_of_lt hp) hspread)

end Erdos181
