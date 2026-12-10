import Submission.Trident.TrimLocal

/-!
# Unconditional second-moment and rough extremal bounds for every fan

Write `W = ∑ d(v)²`. In `N(x)` keep the neighbors of degree at most `4 d(x)`. The
occurrences of pairs lost to that restriction cost at most `W/2`, summed over all
masters `x`. Low-weight occurrences cost at most `B n²` by double counting. The
remaining occurrences cost at most `W/4` by `master_local_bound`. Thus `W ≤ 4 B n²`.
In particular the rough `O(n^{3/2})` bound is hereditary and needs no cap hypothesis.
-/

namespace Trident.Trim
open SimpleGraph Finset

variable {V : Type*} [Fintype V] {r b p : ℕ}

/-- A uniform second-moment constant for the fan. -/
def momentConst (T : Fan r b p) : ℕ := 4 * momentWeight T

open Classical in
private theorem master_cost (T : Fan r b p) (G : SimpleGraph V) (hg : T.graph.Free G) (x : V) :
    3 * G.degree x ^ 2 ≤
      4 * (Reserve.relPairs (fun u v => w G u v < momentWeight T) (G.neighborFinset x)
        (G.neighborFinset x)).card + 2 * ∑ u ∈ G.neighborFinset x, G.degree u := by
  classical
  let N := G.neighborFinset x
  let d := G.degree x
  let B := momentWeight T
  let S := N.filter (fun u => G.degree u ≤ 4*d)
  let E := N \ S
  let H := Reserve.relPairs (fun u v => B ≤ w G u v) S S
  let L := Reserve.relPairs (fun u v => w G u v < B) N N
  have hdN : N.card = d := rfl
  have hsub : N ×ˢ N ⊆ ((E ×ˢ N) ∪ (N ×ˢ E)) ∪ (H ∪ L) := by
    rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    by_cases hus : u ∈ S
    · by_cases hvs : v ∈ S
      · apply mem_union_right
        by_cases h : B ≤ w G u v
        · apply mem_union_left
          simp only [H, Reserve.relPairs, mem_filter, mem_product]
          exact ⟨⟨hus,hvs⟩,h⟩
        · apply mem_union_right
          simp only [L, Reserve.relPairs, mem_filter, mem_product]
          exact ⟨⟨hu,hv⟩,lt_of_not_ge h⟩
      · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hu,mem_sdiff.mpr ⟨hv,hvs⟩⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hu,hus⟩,hv⟩))
  have hc : d^2 ≤ E.card*d + d*E.card + (H.card + L.card) := by
    have h := (card_le_card hsub).trans ((card_union_le ..).trans
      (Nat.add_le_add (card_union_le ..) (card_union_le ..)))
    simpa only [card_product, hdN, pow_two] using h
  have hE : 4*d*E.card ≤ ∑ u ∈ N, G.degree u := calc
    _ = ∑ _ ∈ E, 4*d := by simp [mul_comm]
    _ ≤ ∑ u ∈ E, G.degree u := by
      apply sum_le_sum
      intro u hu
      obtain ⟨huN,huS⟩ := mem_sdiff.mp hu
      exact (lt_of_not_ge (fun hh => huS (mem_filter.mpr ⟨huN,hh⟩))).le
    _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  have hH : 4*H.card ≤ d^2 := master_local_bound T G hg S d (card_filter_le ..)
    (fun _ hu => (mem_filter.mp hu).2)
  change 3*d^2 ≤ 4*L.card + 2*∑ u ∈ N, G.degree u
  nlinarith only [hc,hE,hH]

/-- No maximum degree, minimum degree, or cap restriction on the input graph or fan. -/
theorem degreeMoment_le (T : Fan r b p) (G : SimpleGraph V) (hg : T.graph.Free G) :
    degreeMoment G ≤ momentConst T * Fintype.card V ^ 2 := by
  classical
  let R := fun u v => w G u v < momentWeight T
  have hlow : (∑ x, (Reserve.relPairs R (G.neighborFinset x) (G.neighborFinset x)).card) ≤
      momentWeight T * Fintype.card V ^ 2 := by
    rw [sum_master_pairs]
    calc
      _ ≤ ∑ _ ∈ Reserve.relPairs R univ univ, momentWeight T := by
        apply sum_le_sum
        intro a ha
        simp only [Reserve.relPairs, mem_filter] at ha
        exact ha.2.le
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_left _ ((card_le_univ _).trans_eq (by simp [pow_two]))
  have h := sum_le_sum (s := univ) (fun x _ => master_cost T G hg x)
  simp only [sum_add_distrib, ← mul_sum, sum_neighbors_degree] at h
  change 3*degreeMoment G ≤ 4*(∑ x, (Reserve.relPairs R (G.neighborFinset x)
    (G.neighborFinset x)).card) + 2*degreeMoment G at h
  unfold momentConst
  nlinarith only [hlow,h]

/-- The edge normalization, also equal to `n * sqrt n`. -/
noncomputable def edgeScale (n : ℕ) : ℝ := (n:ℝ)^(3/2 : ℝ)

theorem edgeScale_eq (n : ℕ) : edgeScale n = n * Real.sqrt n := by
  rw [edgeScale, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add' (by positivity) (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

open Classical in
/-- A usable rough edge inequality on every vertex type, including all induced subgraphs. -/
theorem rough_edges (T : Fan r b p) (G : SimpleGraph V) (hg : T.graph.Free G) :
    2 * (G.edgeFinset.card : ℝ) ≤ Real.sqrt (momentConst T) * edgeScale (Fintype.card V) := by
  classical
  let n := Fintype.card V
  let C := momentConst T
  have h : (2 * G.edgeFinset.card)^2 ≤ n * (C*n^2) :=
    (twice_edges_sq_le G).trans (Nat.mul_le_mul_left _ (degreeMoment_le T G hg))
  rw [edgeScale_eq]
  change 2 * (G.edgeFinset.card : ℝ) ≤ Real.sqrt C * ((n:ℝ) * Real.sqrt n)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hr : (2 * (G.edgeFinset.card:ℝ))^2 ≤ (n:ℝ) * (C*n^2) := by exact_mod_cast h
  nlinarith only [hr]

/-- The hereditary hypothesis of the rough-tail argument, expressed using mathlib's
ordinary `extremalNumber`, on **all** sizes. -/
theorem rough_extremalNumber (T : Fan r b p) (n : ℕ) :
    (extremalNumber n T.graph : ℝ) ≤ Real.sqrt (momentConst T) / 2 * edgeScale n := by
  classical
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg T.graph (by rw [edgeScale_eq]; positivity)).mpr
  intro G _ hg
  have h := rough_edges T G hg
  rw [Fintype.card_fin] at h
  have h' : 2 * (G.edgeFinset.card : ℝ) ≤ Real.sqrt (momentConst T) * edgeScale n := by
    convert! h using 4
    ext e; simp
  linarith

end Trident.Trim
