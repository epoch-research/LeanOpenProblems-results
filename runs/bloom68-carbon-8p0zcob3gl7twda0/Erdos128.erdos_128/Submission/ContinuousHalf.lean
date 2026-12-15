import FormalConjecturesUtil

/-!
# Continuous Half Relaxation, Concavity Rounding, and Blowup Amplification for Erdős Problem 128

This module develops the continuous fractional relaxation `IsHalf` and quadratic edge functional
`halfWeight` for Erdős Problem 128, establishes coordinate-pair concavity rounding down to an
integral induced subgraph on at least `⌈n/2⌉`-equivalent (`2 * V'.ncard + 1 ≥ n`) vertices, and
proves uniform blowup amplification reducing exact Erdős 128 to an asymptotic even-order bound.
-/

open scoped BigOperators

namespace Erdos128

/- ## 1. Continuous Half Definitions -/

/-- A `[0, 1]`-valued vertex weight function of total mass `|V| / 2`. -/
def IsHalf {V : Type*} [Fintype V] (μ : V → ℝ) : Prop :=
  (∀ v, 0 ≤ μ v ∧ μ v ≤ 1) ∧ (∑ v : V, μ v) = (Fintype.card V : ℝ) / 2

open Classical in
/-- The fractional edge weight `(1 / 2) * ∑ u, ∑ v, 1_{u ~ v} μ(u) μ(v)`. -/
noncomputable def halfWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then μ u * μ v else 0

/- ## 2. Connection Between `halfWeight` and Induced Edge Counts -/

open Classical in
/-- Double-counting formula expressing `(G.induce S).edgeSet.ncard` as half the ordered-pair
adjacency sum over `S`. -/
theorem induce_edgeSet_ncard_eq_sum {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    ((G.induce (S : Set V)).edgeSet.ncard : ℝ) =
      (1 / 2 : ℝ) * ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0 := by
  set H : SimpleGraph ↥S := G.induce (S : Set V)
  have hcard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset]
  have hdeg : ∀ u : ↥S,
      H.degree u = ∑ v ∈ S, if G.Adj u.1 v then 1 else 0 := by
    intro u
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
    exact Finset.sum_coe_sort S (fun v => if G.Adj u.1 v then 1 else 0)
  have htwice : 2 * H.edgeSet.ncard = ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0 := by
    rw [hcard, ← SimpleGraph.sum_degrees_eq_twice_card_edges H]
    simp_rw [hdeg]
    exact Finset.sum_coe_sort S (fun u => ∑ v ∈ S, if G.Adj u v then 1 else 0)
  have htwiceR : (2 : ℝ) * (H.edgeSet.ncard : ℝ) =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0 := by
    have hcast := congrArg (Nat.cast (R := ℝ)) htwice
    push_cast [Nat.cast_ite] at hcast
    exact hcast
  change (H.edgeSet.ncard : ℝ) = _
  rw [← htwiceR]
  ring

/-- Any nonnegative weight function `μ` taking value `1` on `S` has `halfWeight G μ` at least
the number of edges induced by `S`. -/
theorem induce_edgeSet_ncard_le_halfWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : V → ℝ) (S : Finset V) (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_one : ∀ v ∈ S, μ v = 1) :
    ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ halfWeight G μ := by
  classical
  rw [induce_edgeSet_ncard_eq_sum, halfWeight]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have heq : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0) =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then μ u * μ v else 0 := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    rw [hμ_one u hu, hμ_one v hv, mul_one]
  rw [heq]
  have hterm_nonneg : ∀ u v : V, 0 ≤ (if G.Adj u v then μ u * μ v else 0) := by
    intro u v
    split_ifs
    · exact mul_nonneg (hμ_nonneg u) (hμ_nonneg v)
    · exact le_rfl
  calc
    (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then μ u * μ v else 0)
      ≤ ∑ u ∈ S, ∑ v : V, if G.Adj u v then μ u * μ v else 0 := by
          refine Finset.sum_le_sum fun u _ => ?_
          exact Finset.sum_le_univ_sum_of_nonneg (fun v => hterm_nonneg u v)
    _ ≤ ∑ u : V, ∑ v : V, if G.Adj u v then μ u * μ v else 0 := by
          refine Finset.sum_le_univ_sum_of_nonneg fun u => ?_
          exact Finset.sum_nonneg fun v _ => hterm_nonneg u v

/- ## 3. Coordinate-Pair Concavity Rounding -/

open Classical in
/-- Number of strictly fractional coordinates `0 < μ v < 1`. -/
noncomputable def fracCount {V : Type*} [Fintype V] (μ : V → ℝ) : ℕ :=
  (Finset.univ.filter (fun v => 0 < μ v ∧ μ v < 1)).card

section RoundingHelpers

open Classical in
/-- Signed unit perturbation `+1` at `u` and `-1` at `w`. -/
private noncomputable def pairDir {V : Type*} (u w v : V) : ℝ :=
  (if v = u then (1 : ℝ) else 0) - (if v = w then (1 : ℝ) else 0)

open Classical in
/-- Linear directional derivative coefficient along `pairDir u w`. -/
private noncomputable def pairLin {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : V → ℝ) (u w : V) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
    if G.Adj x y then μ x * pairDir u w y + pairDir u w x * μ y else 0

private lemma pairDir_swap {V : Type*} (u w v : V) :
    pairDir w u v = -pairDir u w v := by
  classical
  simp only [pairDir]
  ring

private lemma pairLin_swap {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : V → ℝ) (u w : V) :
    pairLin G μ w u = -pairLin G μ u w := by
  classical
  unfold pairLin
  have hinner : ∀ x y : V,
      (if G.Adj x y then μ x * pairDir w u y + pairDir w u x * μ y else 0) =
        -(if G.Adj x y then μ x * pairDir u w y + pairDir u w x * μ y else 0) := by
    intro x y
    rw [pairDir_swap w u y, pairDir_swap w u x]
    split_ifs <;> ring
  simp_rw [hinner, Finset.sum_neg_distrib]
  ring

private lemma halfWeight_shift_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : V → ℝ) (u w : V) (t : ℝ) :
    halfWeight G (fun v => μ v + t * pairDir u w v) ≤
      halfWeight G μ + t * pairLin G μ u w := by
  classical
  let Q : ℝ := (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
    if G.Adj x y then pairDir u w x * pairDir u w y else 0
  have hexpand : halfWeight G (fun v => μ v + t * pairDir u w v) =
      halfWeight G μ + t * pairLin G μ u w + t ^ 2 * Q := by
    unfold halfWeight pairLin Q
    have hpt : ∀ x y : V,
        (if G.Adj x y then (μ x + t * pairDir u w x) * (μ y + t * pairDir u w y) else 0) =
          (if G.Adj x y then μ x * μ y else 0) +
          t * (if G.Adj x y then μ x * pairDir u w y + pairDir u w x * μ y else 0) +
          t ^ 2 * (if G.Adj x y then pairDir u w x * pairDir u w y else 0) := by
      intro x y
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hQ_nonpos : Q ≤ 0 := by
    unfold Q
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    refine Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => ?_
    split_ifs with hxy
    · have hne : x ≠ y := G.ne_of_adj hxy
      simp only [pairDir]
      split_ifs <;> subst_vars <;> first | contradiction | norm_num
    · exact le_rfl
  have htQ : t ^ 2 * Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hQ_nonpos
  linarith

private lemma step_of_pairLin_nonpos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : V → ℝ) (hμ : IsHalf μ) {u w : V} (huw : u ≠ w)
    (hu : 0 < μ u ∧ μ u < 1) (hw : 0 < μ w ∧ μ w < 1)
    (hL : pairLin G μ u w ≤ 0) :
    ∃ μ' : V → ℝ, IsHalf μ' ∧ halfWeight G μ' ≤ halfWeight G μ ∧ fracCount μ' < fracCount μ := by
  classical
  let t : ℝ := min (1 - μ u) (μ w)
  have ht_pos : 0 < t := lt_min (sub_pos.mpr hu.2) hw.1
  have ht_le_u : t ≤ 1 - μ u := min_le_left _ _
  have ht_le_w : t ≤ μ w := min_le_right _ _
  let μ' : V → ℝ := fun v => μ v + t * pairDir u w v
  have hμ'_u : μ' u = μ u + t := by
    simp [μ', pairDir, huw]
  have hμ'_w : μ' w = μ w - t := by
    have hwu : w ≠ u := huw.symm
    simp [μ', pairDir, hwu]
    ring
  have hμ'_other : ∀ v : V, v ≠ u → v ≠ w → μ' v = μ v := by
    intro v hvu hvw
    simp [μ', pairDir, hvu, hvw]
  have hIsHalf : IsHalf μ' := by
    refine ⟨?_, ?_⟩
    · intro v
      by_cases hvu : v = u
      · rw [hvu, hμ'_u]
        constructor <;> linarith [hu.1]
      · by_cases hvw : v = w
        · rw [hvw, hμ'_w]
          constructor <;> linarith [hw.2]
        · rw [hμ'_other v hvu hvw]
          exact hμ.1 v
    · have hsum_dir : (∑ v : V, pairDir u w v) = 0 := by
        simp only [pairDir, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          sub_self]
      calc
        (∑ v : V, μ' v) = (∑ v : V, μ v) + t * (∑ v : V, pairDir u w v) := by
          simp only [μ', Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (Fintype.card V : ℝ) / 2 := by
          rw [hsum_dir, mul_zero, add_zero, hμ.2]
  have hWeight : halfWeight G μ' ≤ halfWeight G μ := by
    have h1 := halfWeight_shift_le G μ u w t
    have h2 : t * pairLin G μ u w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hL
    linarith
  have hFrac : fracCount μ' < fracCount μ := by
    unfold fracCount
    set F' := Finset.univ.filter (fun v => 0 < μ' v ∧ μ' v < 1)
    set F := Finset.univ.filter (fun v => 0 < μ v ∧ μ v < 1)
    have hsub : F' ⊆ F := by
      intro v hv
      simp only [F', F, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      by_cases hvu : v = u
      · rwa [hvu]
      · by_cases hvw : v = w
        · rwa [hvw]
        · rwa [← hμ'_other v hvu hvw]
    have hssub : F' ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hsub, fun heq => ?_⟩
      rcases min_choice (1 - μ u) (μ w) with htu | htw
      · have hu_in : u ∈ F := by simp [F, hu]
        have hu_out : u ∉ F' := by
          simp only [F', Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt]
          right
          have : t = 1 - μ u := htu
          linarith [hμ'_u]
        exact hu_out (heq ▸ hu_in)
      · have hw_in : w ∈ F := by simp [F, hw]
        have hw_out : w ∉ F' := by
          simp only [F', Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt]
          left
          have : t = μ w := htw
          linarith [hμ'_w]
        exact hw_out (heq ▸ hw_in)
    exact Finset.card_lt_card hssub
  exact ⟨μ', hIsHalf, hWeight, hFrac⟩

end RoundingHelpers

/-- One rounding step: if `IsHalf μ` has at least two strictly fractional coordinates, we can
perturb a pair of fractional coordinates to strictly decrease `fracCount` without increasing
`halfWeight`. -/
theorem exists_isHalf_fracCount_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : V → ℝ) (hμ : IsHalf μ) (hfrac : fracCount μ ≥ 2) :
    ∃ μ' : V → ℝ, IsHalf μ' ∧ halfWeight G μ' ≤ halfWeight G μ ∧ fracCount μ' < fracCount μ := by
  classical
  have hone_lt : 1 < (Finset.univ.filter (fun v => 0 < μ v ∧ μ v < 1)).card := by
    unfold fracCount at hfrac
    convert lt_of_lt_of_le (by decide : 1 < 2) hfrac
  rcases Finset.one_lt_card.mp hone_lt with ⟨u, hu_mem, w, hw_mem, huw⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem hw_mem
  rcases le_total (pairLin G μ u w) 0 with hL | hL
  · exact step_of_pairLin_nonpos G μ hμ huw hu_mem hw_mem hL
  · have hLw : pairLin G μ w u ≤ 0 := by
      rw [pairLin_swap]
      linarith
    exact step_of_pairLin_nonpos G μ hμ huw.symm hw_mem hu_mem hLw

/-- Iterating coordinate-pair concavity rounding yields an extreme `IsHalf` vector with at most one
strictly fractional coordinate and no larger `halfWeight`. -/
theorem exists_extreme_isHalf {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : V → ℝ) (hμ : IsHalf μ) :
    ∃ μ_star : V → ℝ, IsHalf μ_star ∧ halfWeight G μ_star ≤ halfWeight G μ ∧
      fracCount μ_star ≤ 1 := by
  suffices h : ∀ k : ℕ, ∀ μ : V → ℝ, fracCount μ = k → IsHalf μ →
      ∃ μ_star : V → ℝ, IsHalf μ_star ∧ halfWeight G μ_star ≤ halfWeight G μ ∧
        fracCount μ_star ≤ 1 from
    h (fracCount μ) μ rfl hμ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro μ hk hμ
    by_cases hle : k ≤ 1
    · exact ⟨μ, hμ, le_rfl, hk ▸ hle⟩
    · have hge2 : fracCount μ ≥ 2 := by omega
      rcases exists_isHalf_fracCount_lt G μ hμ hge2 with ⟨μ', hμ', hw', hlt'⟩
      have hlt_k : fracCount μ' < k := hk ▸ hlt'
      rcases ih (fracCount μ') hlt_k μ' rfl hμ' with ⟨μ_star, hμ_star, hw_star, hfrac_star⟩
      exact ⟨μ_star, hμ_star, hw_star.trans hw', hfrac_star⟩

/-- Rounding theorem: from any fractional half `μ`, there exists an induced vertex set `V'`
satisfying `2 * V'.ncard + 1 ≥ Fintype.card V` and `((G.induce V').edgeSet.ncard : ℝ) ≤ halfWeight G μ`. -/
theorem exists_induced_set_le_halfWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ : V → ℝ) (hμ : IsHalf μ) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      ((G.induce V').edgeSet.ncard : ℝ) ≤ halfWeight G μ := by
  classical
  rcases exists_extreme_isHalf G μ hμ with ⟨μ_star, hμ_star, hw_star, hfrac_star⟩
  let S : Finset V := Finset.univ.filter (fun v => μ_star v = 1)
  let F : Finset V := Finset.univ.filter (fun v => 0 < μ_star v ∧ μ_star v < 1)
  have hF_card : F.card ≤ 1 := by
    unfold fracCount at hfrac_star
    convert hfrac_star
  refine ⟨(S : Set V), ?_, ?_⟩
  · rw [Set.ncard_coe_finset]
    have hdecomp : ∀ v : V,
        μ_star v = (if v ∈ S then (1 : ℝ) else 0) + (if v ∈ F then μ_star v else 0) := by
      intro v
      have hb := hμ_star.1 v
      rcases eq_or_lt_of_le hb.1 with h0 | hpos
      · have hvS : v ∉ S := by simp [S, ← h0]
        have hvF : v ∉ F := by simp [F, ← h0]
        simp [hvS, hvF, ← h0]
      · rcases eq_or_lt_of_le hb.2 with h1 | hlt1
        · have hvS : v ∈ S := by simp [S, h1]
          have hvF : v ∉ F := by simp [F, h1]
          simp [hvS, hvF, h1]
        · have hvS : v ∉ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            linarith
          have hvF : v ∈ F := by simp [F, hpos, hlt1]
          simp [hvS, hvF]
    have hsum_eq : (∑ v : V, μ_star v) = (S.card : ℝ) + ∑ v ∈ F, μ_star v := by
      calc
        (∑ v : V, μ_star v)
          = ∑ v : V, ((if v ∈ S then (1 : ℝ) else 0) + (if v ∈ F then μ_star v else 0)) := by
              refine Finset.sum_congr rfl fun v _ => hdecomp v
        _ = (∑ v : V, if v ∈ S then (1 : ℝ) else 0) +
              (∑ v : V, if v ∈ F then μ_star v else 0) := Finset.sum_add_distrib
        _ = (S.card : ℝ) + ∑ v ∈ F, μ_star v := by
              congr 1
              · simp
              · rw [← Finset.sum_filter]
                congr 1
                ext v
                simp
    have hF_lt_one : (∑ v ∈ F, μ_star v) < 1 := by
      rcases F.eq_empty_or_nonempty with hF0 | hne
      · simp [hF0]
      · have hcard1 : F.card = 1 := le_antisymm hF_card (Finset.one_le_card.mpr hne)
        rcases Finset.card_eq_one.mp hcard1 with ⟨x, hx⟩
        have hxF : x ∈ F := by simp [hx]
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hxF
        rw [hx, Finset.sum_singleton]
        exact hxF.2
    have hcard_lt_real : (Fintype.card V : ℝ) < 2 * (S.card : ℝ) + 2 := by
      have hhalf := hμ_star.2
      linarith
    have hcard_lt_nat : Fintype.card V < 2 * S.card + 2 := by
      exact_mod_cast hcard_lt_real
    omega
  · exact (induce_edgeSet_ncard_le_halfWeight G μ_star S
      (fun v => (hμ_star.1 v).1)
      (fun v hv => (Finset.mem_filter.mp hv).2)).trans hw_star

/-- Alias for `exists_induced_set_le_halfWeight`. -/
alias exists_induced_half_of_isHalf := exists_induced_set_le_halfWeight

/- ## 4. Uniform Blowup Amplification and Asymptotic-to-Exact Reductions -/

/-- The uniform `b`-blowup of a graph `G`, replacing each vertex by an independent fiber of size `b`. -/
def blowup {V : Type*} (G : SimpleGraph V) (b : ℕ) : SimpleGraph (V × Fin b) where
  Adj p q := G.Adj p.1 q.1
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun p h => G.loopless.irrefl p.1 h⟩

/-- Blowups preserve triangle-freeness (`CliqueFree 3`). -/
theorem blowup_cliqueFree {V : Type*} (G : SimpleGraph V) (b : ℕ) (hG : G.CliqueFree 3) :
    (blowup G b).CliqueFree 3 := by
  classical
  intro s hs
  rw [SimpleGraph.isNClique_iff] at hs
  rcases hs with ⟨hclique, hcard⟩
  have hinj : Set.InjOn Prod.fst (s : Set (V × Fin b)) := by
    intro p hp q hq heq
    by_contra hpq
    have hadj : G.Adj p.1 q.1 := hclique hp hq hpq
    exact G.ne_of_adj hadj heq
  let t : Finset V := s.image Prod.fst
  have ht_clique : G.IsNClique 3 t := by
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [t, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
      rcases hu with ⟨p, hp, rfl⟩
      rcases hv with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h => huv (congrArg Prod.fst h)
      exact hclique hp hq hpq
    · rw [Finset.card_image_of_injOn hinj, hcard]
  exact hG t ht_clique

/-- Fiberwise average of a weight function on `V × Fin b` down to `V`. -/
noncomputable def avgHalf {V : Type*} (b : ℕ) (μ' : V × Fin b → ℝ) (v : V) : ℝ :=
  (∑ i : Fin b, μ' (v, i)) / (b : ℝ)

/-- Fiberwise averaging preserves `IsHalf` for `0 < b`. -/
theorem isHalf_avgHalf {V : Type*} [Fintype V] (b : ℕ) (hb : 0 < b)
    (μ' : V × Fin b → ℝ) (hμ' : IsHalf μ') :
    IsHalf (avgHalf b μ') := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine ⟨?_, ?_⟩
  · intro v
    unfold avgHalf
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hμ'.1 (v, i)).1) hbR.le, ?_⟩
    rw [div_le_one hbR]
    calc
      (∑ i : Fin b, μ' (v, i)) ≤ ∑ _i : Fin b, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (hμ'.1 (v, i)).2
      _ = (b : ℝ) := by simp
  · unfold avgHalf
    rw [← Finset.sum_div, ← Fintype.sum_prod_type, hμ'.2]
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hb_ne : (b : ℝ) ≠ 0 := hbR.ne'
    field_simp

/-- Fiberwise averaging scales `halfWeight` by `1 / b^2`. -/
theorem halfWeight_avgHalf {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℕ)
    (μ' : V × Fin b → ℝ) :
    halfWeight G (avgHalf b μ') = halfWeight (blowup G b) μ' / ((b : ℝ) ^ 2) := by
  classical
  unfold halfWeight avgHalf
  have hterm : ∀ u v : V,
      (if G.Adj u v then
          ((∑ i : Fin b, μ' (u, i)) / (b : ℝ)) * ((∑ j : Fin b, μ' (v, j)) / (b : ℝ))
        else 0) =
        (∑ i : Fin b, ∑ j : Fin b,
          if (blowup G b).Adj (u, i) (v, j) then μ' (u, i) * μ' (v, j) else 0) / ((b : ℝ) ^ 2) := by
    intro u v
    change (if G.Adj u v then _ else 0) =
      (∑ i : Fin b, ∑ j : Fin b, if G.Adj u v then μ' (u, i) * μ' (v, j) else 0) / ((b : ℝ) ^ 2)
    split_ifs with huv
    · rw [← Finset.sum_mul_sum]
      ring
    · simp
  simp_rw [hterm, ← Finset.sum_div]
  have hprod :
      (∑ u : V, ∑ v : V, ∑ i : Fin b, ∑ j : Fin b,
          if (blowup G b).Adj (u, i) (v, j) then μ' (u, i) * μ' (v, j) else 0) =
        ∑ p : V × Fin b, ∑ q : V × Fin b,
          if (blowup G b).Adj p q then μ' p * μ' q else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Fintype.sum_prod_type fun q : V × Fin b =>
      if (blowup G b).Adj (u, i) q then μ' (u, i) * μ' q else 0).symm
  rw [hprod]
  ring

open Classical in
/-- Indicator function of an exact half-sized `Finset` satisfies `IsHalf` and matches the ordered
pair adjacency sum. -/
theorem isHalf_of_finset_even {W : Type*} [Fintype W] (H : SimpleGraph W)
    (S : Finset W) (hS : 2 * S.card = Fintype.card W) :
    let μ : W → ℝ := fun w => if w ∈ S then (1 : ℝ) else 0
    IsHalf μ ∧
      halfWeight H μ = (1 / 2 : ℝ) * ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 : ℝ) else 0 := by
  classical
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro w
    dsimp only
    split_ifs <;> constructor <;> norm_num
  · have hcardR : (2 : ℝ) * (S.card : ℝ) = (Fintype.card W : ℝ) := by
      exact_mod_cast hS
    have hsum : (∑ w : W, if w ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
      simp
    rw [hsum]
    linarith
  · unfold halfWeight
    congr 1
    have houter :
        (∑ u : W, ∑ v : W,
            if H.Adj u v then (if u ∈ S then (1 : ℝ) else 0) * (if v ∈ S then (1 : ℝ) else 0)
            else 0) =
          ∑ u : W, if u ∈ S then (∑ v ∈ S, if H.Adj u v then (1 : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hu
      · have hinner :
            (∑ v : W, if H.Adj u v then (1 : ℝ) * (if v ∈ S then (1 : ℝ) else 0) else 0) =
              ∑ v : W, if v ∈ S then (if H.Adj u v then (1 : ℝ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
        rw [hinner, ← Finset.sum_filter]
        congr 1
        ext v
        simp
      · refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs <;> ring
    rw [houter, ← Finset.sum_filter]
    congr 1
    ext u
    simp

/-- Exact continuous-half reduction for Erdős Problem 128: if every finite triangle-free graph
admits a fractional half `μ` with `50 * halfWeight H μ ≤ |W|^2`, then `Erdos128.erdos_128` holds. -/
theorem erdos_128_of_isHalf
    (h : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.CliqueFree 3 →
      ∃ μ : W → ℝ, IsHalf μ ∧ 50 * halfWeight H μ ≤ (Fintype.card W : ℝ) ^ 2) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro V _ G hdense hcf
  rcases h V G hcf with ⟨μ, hμ, hweight⟩
  rcases exists_induced_set_le_halfWeight G μ hμ with ⟨V', hcard, hedge⟩
  have h50R : (50 : ℝ) * ((G.induce V').edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    linarith
  have h50 : 50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
    exact_mod_cast h50R
  exact not_lt_of_ge h50 (hdense V' hcard)

/-- Asymptotic even-order reduction (fractional `IsHalf` hypothesis): a linear-error upper bound
`50 * halfWeight H μ ≤ |W|^2 + C * |W|` on sufficiently large even-order triangle-free graphs
implies the exact induced subgraph bound `50 * e(G[V']) ≤ |V|^2` for all finite triangle-free
graphs. -/
theorem erdos_128_of_even_asymptotic (N₀ : ℕ) (C : ℝ)
    (h : ∀ (W : Type) [Fintype W], Even (Fintype.card W) → Fintype.card W ≥ N₀ →
      ∀ (H : SimpleGraph W), H.CliqueFree 3 →
        ∃ μ : W → ℝ, IsHalf μ ∧
          50 * halfWeight H μ ≤ (Fintype.card W : ℝ) ^ 2 + C * (Fintype.card W : ℝ)) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  intro V _ G hG
  set n : ℕ := Fintype.card V
  by_cases hn0 : n = 0
  · refine ⟨(∅ : Set V), ?_, ?_⟩
    · simp [hn0]
    · have hemptyR := induce_edgeSet_ncard_eq_sum G (∅ : Finset V)
      rw [Finset.coe_empty, Finset.sum_empty, mul_zero] at hemptyR
      have hempty : (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
        exact_mod_cast hemptyR
      simp [hempty]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let K : ℕ := Nat.ceil (max C 0 * (n : ℝ))
    let b : ℕ := 2 * (N₀ + K + 1)
    have hb_pos : 0 < b := by positivity
    have hbR_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have hcard_prod : Fintype.card (V × Fin b) = n * b := by
      simp [n, Fintype.card_prod]
    have heven : Even (Fintype.card (V × Fin b)) := by
      rw [hcard_prod]
      exact Even.mul_left ⟨N₀ + K + 1, by ring⟩ n
    have hgeN0 : Fintype.card (V × Fin b) ≥ N₀ := by
      rw [hcard_prod]
      have hb_ge : N₀ ≤ b := by omega
      exact le_trans hb_ge (Nat.le_mul_of_pos_left b hn_pos)
    have hblow_cf : (blowup G b).CliqueFree 3 := blowup_cliqueFree G b hG
    rcases h (V × Fin b) heven hgeN0 (blowup G b) hblow_cf with ⟨μ', hμ', hbound'⟩
    let μ : V → ℝ := avgHalf b μ'
    have hμ : IsHalf μ := isHalf_avgHalf b hb_pos μ' hμ'
    have havg_wt : halfWeight G μ = halfWeight (blowup G b) μ' / ((b : ℝ) ^ 2) :=
      halfWeight_avgHalf G b μ'
    have hW_real : (Fintype.card (V × Fin b) : ℝ) = (n : ℝ) * (b : ℝ) := by
      exact_mod_cast hcard_prod
    have hC_le : C * ((n : ℝ) * (b : ℝ)) ≤ (max C 0 * (n : ℝ)) * (b : ℝ) := by
      have hnb_nonneg : 0 ≤ (n : ℝ) * (b : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right (le_max_left C 0) hnb_nonneg
      linarith
    have h50_div : 50 * halfWeight G μ ≤ (n : ℝ) ^ 2 + (max C 0 * (n : ℝ)) / (b : ℝ) := by
      rw [havg_wt]
      have hnum : 50 * halfWeight (blowup G b) μ' ≤
          ((n : ℝ) * (b : ℝ)) ^ 2 + (max C 0 * (n : ℝ)) * (b : ℝ) := by
        rw [hW_real] at hbound'
        linarith
      have hdiv : (50 * halfWeight (blowup G b) μ') / ((b : ℝ) ^ 2) ≤
          (((n : ℝ) * (b : ℝ)) ^ 2 + (max C 0 * (n : ℝ)) * (b : ℝ)) / ((b : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
      have hsimp : (((n : ℝ) * (b : ℝ)) ^ 2 + (max C 0 * (n : ℝ)) * (b : ℝ)) / ((b : ℝ) ^ 2) =
          (n : ℝ) ^ 2 + (max C 0 * (n : ℝ)) / (b : ℝ) := by
        have hb_ne : (b : ℝ) ≠ 0 := hbR_pos.ne'
        field_simp
      linarith [show 50 * (halfWeight (blowup G b) μ' / ((b : ℝ) ^ 2)) =
          (50 * halfWeight (blowup G b) μ') / ((b : ℝ) ^ 2) by ring]
    have herr_lt_one : (max C 0 * (n : ℝ)) / (b : ℝ) < 1 := by
      rw [div_lt_one hbR_pos]
      have hleK : max C 0 * (n : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
      have hKb : (K : ℝ) < (b : ℝ) := by
        have : K < b := by omega
        exact_mod_cast this
      exact hleK.trans_lt hKb
    have h50_lt : 50 * halfWeight G μ < (n : ℝ) ^ 2 + 1 := by linarith
    rcases exists_induced_set_le_halfWeight G μ hμ with ⟨V', hV'_card, hV'_edge⟩
    have hedge_lt_real : (50 : ℝ) * ((G.induce V').edgeSet.ncard : ℝ) < (n : ℝ) ^ 2 + 1 := by
      linarith
    have hedge_lt_nat : 50 * (G.induce V').edgeSet.ncard < n ^ 2 + 1 := by
      exact_mod_cast hedge_lt_real
    exact ⟨V', hV'_card, by omega⟩

/-- Asymptotic even-order reduction specialized to exact half-sized `Finset` witnesses
`2 * S.card = Fintype.card W`. -/
theorem erdos_128_of_even_finset_asymptotic (N₀ : ℕ) (C : ℝ)
    (h : ∀ (W : Type) [Fintype W], Even (Fintype.card W) → Fintype.card W ≥ N₀ →
      ∀ (H : SimpleGraph W), H.CliqueFree 3 →
        ∃ S : Finset W, 2 * S.card = Fintype.card W ∧
          50 * ((H.induce (S : Set W)).edgeSet.ncard : ℝ) ≤
            (Fintype.card W : ℝ) ^ 2 + C * (Fintype.card W : ℝ)) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
        50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  refine erdos_128_of_even_asymptotic N₀ C fun W _ heven hge H hcf => ?_
  rcases h W heven hge H hcf with ⟨S, hScard, hSedge⟩
  rcases isHalf_of_finset_even H S hScard with ⟨hHalf, hWeight⟩
  rw [← induce_edgeSet_ncard_eq_sum H S] at hWeight
  exact ⟨fun w => if w ∈ S then (1 : ℝ) else 0, hHalf, by linarith⟩

/-- Contrapositive wrapper deriving the exact `Erdos128.erdos_128` statement from the asymptotic
even-order bound. -/
theorem erdos_128_of_even_asymptotic_imp (N₀ : ℕ) (C : ℝ)
    (h : ∀ (W : Type) [Fintype W], Even (Fintype.card W) → Fintype.card W ≥ N₀ →
      ∀ (H : SimpleGraph W), H.CliqueFree 3 →
        ∃ μ : W → ℝ, IsHalf μ ∧
          50 * halfWeight H μ ≤ (Fintype.card W : ℝ) ^ 2 + C * (Fintype.card W : ℝ)) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3 := by
  intro V _ G hdense hcf
  rcases erdos_128_of_even_asymptotic N₀ C h V G hcf with ⟨V', hcard, hedge⟩
  exact not_lt_of_ge hedge (hdense V' hcard)

end Erdos128
