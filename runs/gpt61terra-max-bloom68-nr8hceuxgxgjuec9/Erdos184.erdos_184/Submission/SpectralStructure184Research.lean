import Mathlib

/-!
# Finite certificates for spectral community accounting

These theorems check the finite matching-lift layer-cake identity, the
weighted-incidence Cauchy--Schwarz step, the disjoint-template cycle count,
and the shared-rank arithmetic. They do not formalize spectral mixing,
probabilistic routing, graph covers, CFS, the Hamming theorem, or Erdos 184.
-/

open scoped BigOperators

namespace Erdos184.SpectralStructureResearch

/-- The minimum of two fiber counts is the number of common occupied layers. -/
theorem min_eq_common_layers (a b N : ℕ) (ha : a ≤ N) (_hb : b ≤ N) :
    min a b = ∑ j ∈ Finset.range N, (if j < a ∧ j < b then 1 else 0) := by
  have hmin : min a b ≤ N := le_trans (min_le_left a b) ha
  have hfilter : (Finset.range N).filter (fun j ↦ j < a ∧ j < b) =
      Finset.range (min a b) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    constructor
    · intro h
      exact ⟨h.2.1, h.2.2⟩
    · intro h
      exact ⟨lt_of_lt_of_le (lt_min_iff.mpr h) hmin, h⟩
  calc
    min a b = (Finset.range (min a b)).card := by simp
    _ = ((Finset.range N).filter (fun j ↦ j < a ∧ j < b)).card := by rw [hfilter]
    _ = ∑ j ∈ Finset.range N, (if j < a ∧ j < b then 1 else 0) := by
      simp

/-- A matching between two fibers contributes at most the number of common
occupied layers. Summing holds for an arbitrary finite edge-owner set. -/
theorem matching_layer_cake {ι : Type*} [DecidableEq ι]
    (E : Finset (ι × ι)) (a : ι → ℕ) (N : ℕ)
    (ha : ∀ v, a v ≤ N) (m : ι × ι → ℕ)
    (hm : ∀ e ∈ E, m e ≤ min (a e.1) (a e.2)) :
    (∑ e ∈ E, m e) ≤
      ∑ j ∈ Finset.range N, ∑ e ∈ E,
        (if j < a e.1 ∧ j < a e.2 then 1 else 0) := by
  calc
    (∑ e ∈ E, m e) ≤ ∑ e ∈ E, min (a e.1) (a e.2) :=
      Finset.sum_le_sum hm
    _ = ∑ e ∈ E, ∑ j ∈ Finset.range N,
        (if j < a e.1 ∧ j < a e.2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      exact min_eq_common_layers _ _ _ (ha e.1) (ha e.2)
    _ = _ := Finset.sum_comm

/-- The weighted-incidence Cauchy step. The numbers `p`, `m`, `z` and
`phi` may represent path counts, clipped path incidences, heat profiles,
and original inverse-strength mass, but the statement is purely finite
arithmetic and makes no assertion that such graph data exist. -/
theorem weighted_incidence_cauchy {ι : Type*} (s : Finset ι)
    (p m z phi : ι → ℝ) (A B : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hA : 0 ≤ A)
    (hweight : ∀ i ∈ s, m i * z i ^ 2 ≤ A * (p i + 2 * phi i))
    (hphi : (∑ i ∈ s, phi i) ≤ B) :
    (∑ i ∈ s, Real.sqrt (p i * m i) * z i) ^ 2 ≤
      (∑ i ∈ s, p i) * (A * ((∑ i ∈ s, p i) + 2 * B)) := by
  have hsum : (∑ i ∈ s, m i * z i ^ 2) ≤
      A * ((∑ i ∈ s, p i) + 2 * B) := by
    calc
      _ ≤ ∑ i ∈ s, A * (p i + 2 * phi i) := Finset.sum_le_sum hweight
      _ = A * ((∑ i ∈ s, p i) + 2 * (∑ i ∈ s, phi i)) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      _ ≤ _ := by nlinarith [mul_nonneg hA (sub_nonneg.mpr hphi)]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i ↦ Real.sqrt (p i * m i) * z i)
    (f := p) (g := fun i ↦ m i * z i ^ 2)
    hp (fun i hi ↦ mul_nonneg (hm i hi) (sq_nonneg (z i)))
    (fun i hi ↦ by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hp i hi) (hm i hi))]
      nlinarith)
  exact le_trans hcs (mul_le_mul_of_nonneg_left hsum (Finset.sum_nonneg hp))

/-- A finite family of disjoint edge sets, each with at least `b` edges,
can be counted against one ambient nonnegative weight budget if every edge
has weight at least `1 / K`. This checks the combinatorial arithmetic used
for the lifted long-cycle templates; it does not assert they exist. -/
theorem rank_paid_disjoint_sets {ι ε : Type*} [DecidableEq ε]
    (s : Finset ι) (E : Finset ε) (part : ι → Finset ε) (w : ε → ℝ)
    (b K : ℝ) (hb : 0 < b) (hK : 0 < K)
    (hdisj : (↑s : Set ι).PairwiseDisjoint part)
    (hsub : ∀ i ∈ s, part i ⊆ E)
    (hw : ∀ e ∈ E, 1 / K ≤ w e)
    (hlen : ∀ i ∈ s, b ≤ ((part i).card : ℝ)) :
    (s.card : ℝ) ≤ (K / b) * ∑ e ∈ E, w e := by
  have hnonneg : ∀ e ∈ E, 0 ≤ w e := by
    intro e he
    exact le_trans (by positivity) (hw e he)
  have hpart : ∀ i ∈ s, b / K ≤ ∑ e ∈ part i, w e := by
    intro i hi
    calc
      b / K = b * (1 / K) := by ring
      _ ≤ ((part i).card : ℝ) * (1 / K) :=
        mul_le_mul_of_nonneg_right (hlen i hi) (by positivity)
      _ = ∑ _e ∈ part i, (1 / K) := by simp
      _ ≤ ∑ e ∈ part i, w e :=
        Finset.sum_le_sum (fun e he ↦ hw e (hsub i hi he))
  have hsum : (s.card : ℝ) * (b / K) ≤
      ∑ i ∈ s, ∑ e ∈ part i, w e := by
    calc
      _ = ∑ _i ∈ s, b / K := by simp
      _ ≤ _ := Finset.sum_le_sum hpart
  have hunion : s.biUnion part ⊆ E := by
    intro e he
    obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
    exact hsub i hi hei
  have htotal : (∑ i ∈ s, ∑ e ∈ part i, w e) ≤ ∑ e ∈ E, w e := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hunion (fun e he _ ↦ hnonneg e he)
  have hratio : 0 < b / K := div_pos hb hK
  have hdiv : (s.card : ℝ) ≤ (∑ e ∈ E, w e) / (b / K) :=
    (le_div_iff₀ hratio).2 (le_trans hsum htotal)
  convert hdiv using 1
  field_simp

/-- The disjoint source and template masses can share one global budget. -/
theorem shared_rank_budget {ι : Type*} (s : Finset ι) (mass rate : ι → ℝ)
    (x A C B : ℝ) (hA : 0 ≤ A)
    (hmass : ∀ i ∈ s, 0 ≤ mass i) (hrate : ∀ i ∈ s, rate i ≤ C)
    (hx : 0 ≤ x) (hbudget : x + ∑ i ∈ s, mass i ≤ B) :
    A*x + ∑ i ∈ s, rate i * mass i ≤ max A C * B := by
  have hsum : (∑ i ∈ s, rate i * mass i) ≤ C * ∑ i ∈ s, mass i := by
    calc
      _ ≤ ∑ i ∈ s, C * mass i :=
        Finset.sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_right (hrate i hi) (hmass i hi))
      _ = _ := by rw [Finset.mul_sum]
  have hCmax : C ≤ max A C := le_max_right _ _
  have hAmax : A ≤ max A C := le_max_left _ _
  have hmasssum : 0 ≤ ∑ i ∈ s, mass i := Finset.sum_nonneg hmass
  have hmax : 0 ≤ max A C := le_trans hA hAmax
  have h1 := mul_le_mul_of_nonneg_right hAmax hx
  have h2 := mul_le_mul_of_nonneg_right hCmax hmasssum
  have h3 := mul_le_mul_of_nonneg_left hbudget hmax
  nlinarith

/-- Nonuniform template ratios are paid by a baseline plus their positive
weighted excess; this is the finite arithmetic of equation (3.6b). -/
theorem shared_rank_budget_excess {ι : Type*} (s : Finset ι)
    (mass rate : ι → ℝ) (x A B : ℝ) (hA : 0 ≤ A)
    (hmass : ∀ i ∈ s, 0 ≤ mass i) (hbudget : x + ∑ i ∈ s, mass i ≤ B) :
    A*x + ∑ i ∈ s, rate i * mass i ≤
      A*B + ∑ i ∈ s, max (rate i - A) 0 * mass i := by
  have hsum : (∑ i ∈ s, rate i * mass i) ≤
      A * (∑ i ∈ s, mass i) + ∑ i ∈ s, max (rate i - A) 0 * mass i := by
    calc
      _ ≤ ∑ i ∈ s, (A + max (rate i - A) 0) * mass i := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_right _ (hmass i hi)
        have h := le_max_left (rate i - A) (0 : ℝ)
        linarith
      _ = _ := by simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hbudget' := mul_le_mul_of_nonneg_left hbudget hA
  nlinarith

#print axioms min_eq_common_layers
#print axioms matching_layer_cake
#print axioms weighted_incidence_cauchy
#print axioms rank_paid_disjoint_sets
#print axioms shared_rank_budget
#print axioms shared_rank_budget_excess

end Erdos184.SpectralStructureResearch
