import Submission.EG184.Sparse184Sampling

/-!
# A cheap spanning bank preserving sampled degrees

The binomial graph is sampled on all non-diagonal edges and then intersected
with a fixed host.  At a vertex we test only its **host** incidence finset.
The tests need not be independent of one another or of hereditary sparsity.
-/

open MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped Classical ENNReal

namespace EG184Work

section Bernoulli
variable {α : Type*}

/-- The marginal pattern on finite coordinates of a Bernoulli set.  The
ambient support `u` need not be finite. -/
private theorem setBernoulli_pattern_real (u : Set α) (p : I) (D S : Finset α)
    (hD : (D : Set α) ⊆ u) (hS : S ⊆ D) :
    (setBernoulli u p).real {X | D.filter (· ∈ X) = S} =
      (p : ℝ)^S.card * (1 - p : ℝ)^(D.card - S.card) := by
  let ν (i : α) : Measure Prop :=
    toNNReal p • dirac (i ∈ u) + toNNReal (σ p) • dirac False
  have cyl : (fun f : α → Prop ↦ {i | f i}) ⁻¹' {X : Set α | D.filter (· ∈ X) = S} =
      (D : Set α).pi (fun i ↦ {i ∈ S}) := by
    ext f
    change D.filter (fun i ↦ f i) = S ↔ ∀ i ∈ D, f i ∈ ({i ∈ S} : Set Prop)
    simp only [Set.mem_singleton_iff, eq_iff_iff, Finset.ext_iff, Finset.mem_filter]
    constructor
    · intro h i hi
      simpa [hi] using h i
    · intro h i
      by_cases hi : i ∈ D
      · simpa [hi] using h i hi
      · have hs : i ∉ S := fun hs ↦ hi (hS hs)
        simp [hi, hs]
  have fac (i : α) (hi : i ∈ D) : ν i {i ∈ S} =
      if i ∈ S then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞) := by
    by_cases h : i ∈ S <;> simp [ν, hD hi, h]
  calc
    _ = (∏ i ∈ D, if i ∈ S then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞)).toReal := by
      rw [measureReal_def, setBernoulli_apply', cyl, infinitePi_pi _ (by simp)]
      exact congrArg ENNReal.toReal (Finset.prod_congr rfl fac)
    _ = _ := by
      simp [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS,
        ← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset hS]

/-- Multiplicative Chernoff lower tail: the probability that fewer than half
the expected number of points of `D` survive is at most `exp(-p|D|/8)`.
Only the finite coordinate law on `D` is used. -/
theorem setBernoulli_lt_half_mean_le (u : Set α) (p : I) (D : Finset α)
    (hD : (D : Set α) ⊆ u) :
    (setBernoulli u p).real {X | ((D.filter (· ∈ X)).card : ℝ) < (p : ℝ) * D.card / 2} ≤
      Real.exp (-(p : ℝ) * D.card / 8) := by
  let r := (p : ℝ) * D.card / 2
  let B := D.powerset.filter fun S ↦ (S.card : ℝ) < r
  let ev (S : Finset α) := {X : Set α | D.filter (· ∈ X) = S}
  let w (S : Finset α) := ((p : ℝ) * Real.exp (-1))^S.card * (1 - p : ℝ)^(D.card - S.card)
  have hp := p.2.1
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hsub : {X : Set α | ((D.filter (· ∈ X)).card : ℝ) < r} ⊆ ⋃ S ∈ B, ev S := by
    intro X hX
    exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hX⟩, rfl⟩
  have ht (S : Finset α) (hS : S ∈ B) : (setBernoulli u p).real (ev S) ≤ w S * Real.exp r := by
    obtain ⟨hsub,hcard⟩ := Finset.mem_filter.mp hS
    rw [show (setBernoulli u p).real (ev S) = _ from
      setBernoulli_pattern_real u p D S hD (Finset.mem_powerset.mp hsub)]
    have he : 1 ≤ Real.exp (r - S.card) := by simpa using Real.exp_le_exp.mpr (sub_nonneg.mpr hcard.le)
    calc
      _ ≤ ((p : ℝ)^S.card * (1 - p : ℝ)^(D.card - S.card)) * Real.exp (r - S.card) :=
        le_mul_of_one_le_right (by positivity) he
      _ = _ := by
        dsimp only [w]; rw [mul_pow, ← Real.exp_nat_mul, sub_eq_add_neg r (S.card : ℝ), Real.exp_add]
        simp only [mul_neg, mul_one]; ring
  have hbase : (p : ℝ) * Real.exp (-1) + (1 - p) ≤ Real.exp (-(5/8 : ℝ)*p) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have h : Real.exp (-1) ≤ 3/8 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h hp]
  calc
    _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ B, (setBernoulli u p).real (ev S) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ B, w S * Real.exp r := Finset.sum_le_sum ht
    _ ≤ ∑ S ∈ D.powerset, w S * Real.exp r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; dsimp [w]; positivity)
    _ = ((p : ℝ) * Real.exp (-1) + (1 - p))^D.card * Real.exp r := by
      rw [← Finset.sum_mul, show (∑ S ∈ D.powerset, w S) = _ from
        Finset.sum_pow_mul_eq_add_pow ((p : ℝ) * Real.exp (-1)) (1 - p : ℝ) D]
    _ ≤ (Real.exp (-(5/8 : ℝ)*p))^D.card * Real.exp r :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp only [r]; ring

/-- Simultaneous half-mean tests for a fixed family.  In particular, `|ι|`
may be polynomial in the ambient order; no disjointness hypothesis is needed. -/
theorem setBernoulli_some_lt_half_mean_le {ι : Type*} [Fintype ι]
    (u : Set α) (p : I) (D : ι → Finset α) (hD : ∀ i, (D i : Set α) ⊆ u)
    (m : ℝ) (hm : ∀ i, m ≤ (D i).card) :
    (setBernoulli u p).real {X | ∃ i,
      (((D i).filter (· ∈ X)).card : ℝ) < (p : ℝ) * (D i).card / 2} ≤
      Fintype.card ι * Real.exp (-(p : ℝ) * m / 8) := by
  let miss (i : ι) := {X : Set α |
    (((D i).filter (· ∈ X)).card : ℝ) < (p : ℝ) * (D i).card / 2}
  calc
    _ = (setBernoulli u p).real (⋃ i, miss i) := by congr 1; ext; simp [miss]
    _ ≤ _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, Real.exp (-(p : ℝ) * m / 8) := by
      refine Finset.sum_le_sum fun i _ ↦ (setBernoulli_lt_half_mean_le u p (D i) (hD i)).trans ?_
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left (hm i) p.2.1]
    _ = _ := by simp

end Bernoulli

section Graph
variable {V : Type*} [Fintype V]

/-- On intersecting the binomial graph with `A`, the degree at `v` counts
exactly the sampled coordinates in `A.incidenceFinset v`. A union bound
controls every vertex of the original vertex type. -/
theorem binomialRandom_host_degree_bad_le (A : SimpleGraph V) [DecidableRel A.Adj] (p : I) (m : ℝ)
    (hm : ∀ v, m ≤ (A.degree v : ℝ)) :
    (binomialRandom V p).real {H | ∃ v, ((A ⊓ H).degree v : ℝ) < (p : ℝ) * A.degree v / 2} ≤
      Fintype.card V * Real.exp (-(p : ℝ) * m / 8) := by
  let D (v : V) := A.incidenceFinset v
  have legal (v : V) : (D v : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    simpa only [D, coe_incidenceFinset] using (A.incidenceSet_subset v).trans A.edgeSet_subset_compl_diagSet
  let sampled (X : Set (Sym2 V)) (v : V) := (D v).filter (· ∈ X)
  have hits (H : SimpleGraph V) (v : V) :
      sampled H.edgeSet v = (A ⊓ H).incidenceFinset v := by
    ext e
    simp only [sampled, D, Finset.mem_filter, mem_incidenceFinset, incidenceSet, edgeSet_inf,
      Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  let bad := {H : SimpleGraph V | ∃ v, ((A ⊓ H).degree v : ℝ) < (p : ℝ) * A.degree v / 2}
  let miss := {X : Set (Sym2 V) | ∃ v,
    ((sampled X v).card : ℝ) < (p : ℝ) * (D v).card / 2}
  have sub : edgeSet '' bad ⊆ miss := by
    rintro _ ⟨H, ⟨v,hv⟩, rfl⟩
    refine ⟨v, ?_⟩
    rw [hits H v]
    simpa only [D, card_incidenceFinset_eq_degree] using hv
  calc
    _ = (setBernoulli Sym2.diagSetᶜ p).real (edgeSet '' bad) := by
      simp only [bad, measureReal_def, binomialRandom_apply']
    _ ≤ (setBernoulli Sym2.diagSetᶜ p).real miss := measureReal_mono sub (measure_ne_top _ _)
    _ ≤ _ := setBernoulli_some_lt_half_mean_le _ _ D legal m (by simpa [D] using hm)

/-- Quantitative bank selection: simultaneously preserve at least half of
*each vertex's own* expected degree and certify all future subgraphs cheap. -/
theorem exists_sparse_bank_half_degrees (A : SimpleGraph V) [DecidableRel A.Adj] (p : I) (m : ℝ)
    (hm : ∀ v, m ≤ (A.degree v : ℝ)) (hn : 2 ≤ Fintype.card V)
    (hp : (p : ℝ) ≤ (Fintype.card V : ℝ)^(-(1/100 : ℝ)))
    (htail : 1 / ((Fintype.card V : ℝ) - 1) < 1 - Fintype.card V * Real.exp (-(p : ℝ) * m / 8)) :
    ∃ R ≤ A, (∀ v, (p : ℝ) * A.degree v / 2 ≤ (R.degree v : ℝ)) ∧
      HereditarySparse R 400 (1/400) ∧ ∀ J ≤ R, cost J ≤ ⌈sparseCostCoeff 400 (1/400)⌉₊ * Fintype.card V := by
  let bad := {H : SimpleGraph V | ∃ v, ((A ⊓ H).degree v : ℝ) < (p : ℝ) * A.degree v / 2}
  have hb : (binomialRandom V p).real bad ≤ _ := binomialRandom_host_degree_bad_le A p m hm
  have hmeas : MeasurableSet bad := measurableEmbedding_edgeSet.measurableSet_image.mp
    ((Set.toFinite bad).image edgeSet).measurableSet
  let P (R : SimpleGraph V) := ∀ v, (p : ℝ) * A.degree v / 2 ≤ (R.degree v : ℝ)
  refine exists_sparse_bank_with A p (c := 1/100) (Real.exp_one_lt_three.le.trans (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) hn hp P ?_
  have heq : {H : SimpleGraph V | P (A ⊓ H)} = badᶜ := by
    ext H
    simp only [P, bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_lt,
      ← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  calc
    _ < _ := htail
    _ ≤ 1 - (binomialRandom V p).real bad := sub_le_sub_left hb _
    _ = _ := by
      rw [← probReal_compl_eq_one_sub hmeas]
      exact congrArg (binomialRandom V p).real heq.symm

/-- The third Taylor term at `n^.989/32` already pays for the union over all
`n` vertices. This gives an explicit sufficient order without any limits. -/
private theorem degree_bank_tail {n : ℝ} (hn : 400000 ≤ n) :
    n * Real.exp (-(n^(989/1000 : ℝ) / 32)) ≤ 1/2 := by
  have h1 : 1 ≤ n := by linarith
  have h0 : 0 ≤ n := by linarith
  have hpow : n^2 ≤ (n^(989/1000 : ℝ))^3 := by
    rw [← Real.rpow_mul_natCast h0, ← Real.rpow_two n]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have ht := Real.pow_div_factorial_le_exp (n^(989/1000 : ℝ) / 32) (by positivity) 3
  norm_num [Nat.factorial] at ht
  have hdom : 2*n ≤ Real.exp (n^(989/1000 : ℝ) / 32) := by
    nlinarith only [ht, hpow, mul_le_mul_of_nonneg_right hn h0, h0]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- **Degree-bank kernel.** On its original `n` vertices, any host with
`δ ≥ n^.999/4`, `n ≥ 400000`, has a spanning subgraph of minimum degree at
least `n^.989/8` whose every spanning subgraph has cost at most `C n`.
The natural coefficient `C` is absolute. -/
theorem exists_degree_bank184 (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 400000 ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ)^(999/1000 : ℝ) / 4 ≤ (G.minDegree : ℝ)) :
    ∃ R ≤ G, (Fintype.card V : ℝ)^(989/1000 : ℝ) / 8 ≤ (R.minDegree : ℝ) ∧
      ∀ J ≤ R, cost J ≤ ⌈sparseCostCoeff 400 (1/400)⌉₊ * Fintype.card V := by
  let n : ℝ := Fintype.card V
  have hn' : 400000 ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  let p : I := ⟨n^(-(1/100 : ℝ)), Real.rpow_nonneg hn0.le _,
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)⟩
  let m := n^(999/1000 : ℝ) / 4
  have hmprod : (p : ℝ) * m = n^(989/1000 : ℝ) / 4 := by
    dsimp only [p, m, Subtype.coe_mk]
    rw [← mul_div_assoc, ← Real.rpow_add hn0]; norm_num
  have hbad : n * Real.exp (-(p : ℝ) * m / 8) ≤ 1/2 := by
    rw [neg_mul, hmprod, show -(n^(989/1000 : ℝ) / 4) / 8 = -(n^(989/1000 : ℝ) / 32) by ring]
    exact degree_bank_tail hn'
  have hsmall : 1 / (n-1) < 1/2 := by
    rw [div_lt_iff₀ (by linarith : 0 < n-1)]; linarith
  have hm (v : V) : m ≤ (G.degree v : ℝ) := hδ.trans (Nat.cast_le.mpr (G.minDegree_le_degree v))
  obtain ⟨R,hRG,hs,_,hcheap⟩ := exists_sparse_bank_half_degrees G p m hm (by omega) le_rfl
    (show 1 / (n-1) < 1 - n * Real.exp (-(p : ℝ) * m / 8) by linarith)
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,hv⟩ := R.exists_minimal_degree_vertex
  refine ⟨R, hRG, ?_, hcheap⟩
  calc
    n^(989/1000 : ℝ) / 8 = (p : ℝ) * m / 2 := by rw [hmprod]; ring
    _ ≤ (p : ℝ) * G.degree v / 2 := by gcongr; exact hm v
    _ ≤ _ := by rw [hv]; exact hs v

end Graph

universe u

/-- Uniform absolute-constant version of the degree-bank kernel. -/
theorem degree_bank184 : ∃ C N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → (Fintype.card V : ℝ)^(999/1000 : ℝ) / 4 ≤ (G.minDegree : ℝ) →
    ∃ R ≤ G, (Fintype.card V : ℝ)^(989/1000 : ℝ) / 8 ≤ (R.minDegree : ℝ) ∧
      ∀ J ≤ R, cost J ≤ C * Fintype.card V :=
  ⟨_, 400000, fun _ ↦ exists_degree_bank184 _⟩


end EG184Work
