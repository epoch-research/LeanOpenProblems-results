import Mathlib

/-!
# Finite weighted overlap incidence

A two-element finset is an unordered pair of distinct vertices.  The first
identity is a weighted double count of incidences of such pairs with labels;
labels can represent arbitrary prime-power layers, but no arithmetic or
independence assumption is used.  The second result is the algebraic dense
layer projection from the accompanying research note.  No asymptotic or
Carmichael-number assertion is made here.
-/

open Finset
open scoped BigOperators

namespace OverlapIncidence1057

variable {V L : Type*}

/-- Vertices in the ambient set incident to a given label. -/
noncomputable def carriers (vertices : Finset V) (inc : V → L → Prop) (q : L) : Finset V := by
  classical
  exact vertices.filter (fun v => inc v q)

/-- The ambient labels incident to every vertex in an unordered pair. -/
noncomputable def commonLabels (labels : Finset L) (inc : V → L → Prop)
    (e : Finset V) : Finset L := by
  classical
  exact labels.filter (fun q => ∀ v ∈ e, inc v q)

/-- Exact weighted pair-incidence double count, valid even for signed weights.
The elements of `vertices.powersetCard 2` are precisely unordered distinct pairs. -/
theorem weighted_pair_incidence {A : Type*} [CommSemiring A]
    (vertices : Finset V) (labels : Finset L) (inc : V → L → Prop) (weight : L → A) :
    ∑ q ∈ labels, weight q * ((carriers vertices inc q).card.choose 2 : A) =
      ∑ e ∈ vertices.powersetCard 2, ∑ q ∈ commonLabels labels inc e, weight q := by
  classical
  have hsets (q : L) :
      (vertices.powersetCard 2).filter (fun e => ∀ v ∈ e, inc v q) =
        (carriers vertices inc q).powersetCard 2 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hinc⟩
      refine ⟨?_, hcard⟩
      intro v hv
      exact Finset.mem_filter.mpr ⟨hsub hv, hinc v hv⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨?_, hcard⟩, ?_⟩
      · intro v hv
        exact (Finset.mem_filter.mp (hsub hv)).1
      · intro v hv
        exact (Finset.mem_filter.mp (hsub hv)).2
  calc
    ∑ q ∈ labels, weight q * ((carriers vertices inc q).card.choose 2 : A) =
        ∑ q ∈ labels, ∑ e ∈ vertices.powersetCard 2,
          if ∀ v ∈ e, inc v q then weight q else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [← Finset.sum_filter, hsets]
      simp [Finset.card_powersetCard, mul_comm]
    _ = ∑ e ∈ vertices.powersetCard 2, ∑ q ∈ labels,
          if ∀ v ∈ e, inc v q then weight q else 0 := Finset.sum_comm
    _ = ∑ e ∈ vertices.powersetCard 2, ∑ q ∈ commonLabels labels inc e, weight q := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_filter]
      rfl

/-- The numerical inequality for a layer of load at least three and at least
`κ` times the number of vertices.  The variables are real, so it applies in
particular to natural cardinalities after coercion. -/
theorem dense_ratio (κ m k : ℝ) (_hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hm : 3 ≤ m) (hkm : κ * k ≤ m) (hk : 1 < k) :
    2 * κ / (3 - κ) ≤ (m - 1) / (k - 1) := by
  have hd₁ : 0 < 3 - κ := by linarith
  have hd₂ : 0 < k - 1 := by linarith
  apply (div_le_div_iff₀ hd₁ hd₂).2
  have hp : 0 ≤ (1 - κ) * (m - 3) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The selected dense layers, with the paper's two conditions. -/
noncomputable def denseLabels (vertices : Finset V) (labels : Finset L)
    (inc : V → L → Prop) (κ : ℝ) : Finset L := by
  classical
  exact labels.filter (fun q => 3 ≤ (carriers vertices inc q).card ∧
    κ * (vertices.card : ℝ) ≤ ((carriers vertices inc q).card : ℝ))

/-- Weighted dense-layer projection: the total common-label weight over
unordered pairs dominates `β (k-1)/2` times the dense weighted incidence
mass, with `β = 2κ/(3-κ)`. -/
theorem dense_layer_projection
    (vertices : Finset V) (labels : Finset L) (inc : V → L → Prop)
    (weight : L → ℝ) (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hk : 1 < (vertices.card : ℝ)) (hw : ∀ q ∈ labels, 0 ≤ weight q) :
    (2 * κ / (3 - κ)) * ((vertices.card : ℝ) - 1) / 2 *
      (∑ q ∈ denseLabels vertices labels inc κ,
        weight q * ((carriers vertices inc q).card : ℝ)) ≤
      ∑ e ∈ vertices.powersetCard 2, ∑ q ∈ commonLabels labels inc e, weight q := by
  classical
  rw [← weighted_pair_incidence vertices labels inc weight]
  let β : ℝ := 2 * κ / (3 - κ)
  have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  have hk0 : 0 ≤ (vertices.card : ℝ) - 1 := by linarith
  have hterm : ∀ q ∈ denseLabels vertices labels inc κ,
      (β * ((vertices.card : ℝ) - 1) / 2) *
          (weight q * ((carriers vertices inc q).card : ℝ)) ≤
        weight q * ((carriers vertices inc q).card.choose 2 : ℝ) := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqL : q ∈ labels := hq'.1
    have hm : 3 ≤ ((carriers vertices inc q).card : ℝ) := by exact_mod_cast hq'.2.1
    have hratio := dense_ratio κ ((carriers vertices inc q).card : ℝ)
      (vertices.card : ℝ) hκ hκ1 hm hq'.2.2 hk
    have hmul : β * ((vertices.card : ℝ) - 1) ≤
        ((carriers vertices inc q).card : ℝ) - 1 := by
      dsimp [β]
      exact (le_div_iff₀ (by linarith : 0 < (vertices.card : ℝ) - 1)).mp hratio
    rw [Nat.cast_choose_two]
    have hn : 0 ≤ ((carriers vertices inc q).card : ℝ) := Nat.cast_nonneg _
    have hprod := mul_nonneg (hw q hqL) hn
    nlinarith
  calc
    (2 * κ / (3 - κ)) * ((vertices.card : ℝ) - 1) / 2 *
        (∑ q ∈ denseLabels vertices labels inc κ,
          weight q * ((carriers vertices inc q).card : ℝ)) =
      ∑ q ∈ denseLabels vertices labels inc κ,
        (β * ((vertices.card : ℝ) - 1) / 2) *
          (weight q * ((carriers vertices inc q).card : ℝ)) := by
        simp only [Finset.mul_sum, β]
    _ ≤ ∑ q ∈ denseLabels vertices labels inc κ,
          weight q * ((carriers vertices inc q).card.choose 2 : ℝ) :=
      Finset.sum_le_sum hterm
    _ ≤ ∑ q ∈ labels, weight q * ((carriers vertices inc q).card.choose 2 : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro q hq hn
        exact mul_nonneg (hw q hq) (Nat.cast_nonneg _)

#print axioms weighted_pair_incidence
#print axioms dense_ratio
#print axioms dense_layer_projection

end OverlapIncidence1057
