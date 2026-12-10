import Submission.KeyProb

/-! # Grouping ordered representations by their (unordered) activation supports -/

namespace Erdos66.KeyEdges

open Finset Erdos66.ProductBernoulli
variable {I V : Type*} [DecidableEq I] [LinearOrder V]

variable (C : Finset I) (r : I → I) (k : I → V)

/-- Two distinct activation keys, canonically oriented by their order. -/
def small : Finset I := C.filter (fun i ↦ k i < k (r i))
/-- The diagonal in key space (which may include off-diagonal representations). -/
def loops : Finset I := C.filter (fun i ↦ k i = k (r i))
/-- Vertex support of a representation. -/
def support (i : I) : Finset V := {k i, k (r i)}
/-- Simple graph with edge set given by the distinct unordered pairs of keys. -/
def edges := (small C r k).image (support r k)
/-- Multiplicity of an unoriented edge. For distinct keys, there are twice as many ordered reps. -/
def mult (e : Finset V) : ℕ := ((small C r k).filter (fun i ↦ support r k i = e)).card
/-- Unweighted part of the key graph. -/
def units := (edges C r k).filter (fun e ↦ mult C r k e = 1)
/-- Edges with an additional representation. -/
def heavy := (edges C r k).filter (fun e ↦ mult C r k e ≠ 1)

lemma edge_card {e : Finset V} (he : e ∈ edges C r k) : e.card = 2 := by
  rcases mem_image.mp he with ⟨i,hi,rfl⟩
  have hh := mem_filter.mp hi |>.2
  simp [support, ne_of_lt hh]

lemma mult_pos {e : Finset V} (he : e ∈ edges C r k) : 0 < mult C r k e := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  exact card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,rfl⟩⟩

lemma edge_sum (f : Finset V → ℝ) :
    ∑ e ∈ edges C r k, (mult C r k e : ℝ) * f e = ∑ i ∈ small C r k, f (support r k i) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := edges C r k) (g := support r k)
    (fun i hi ↦ mem_image_of_mem _ hi) (fun i ↦ f (support r k i))]
  apply sum_congr rfl
  intro e he
  calc (mult C r k e : ℝ) * f e = ∑ _i ∈ (small C r k).filter (fun i ↦ support r k i = e), f e := by simp [mult]
    _ = _ := sum_congr rfl (fun i hi ↦ by rw [(mem_filter.mp hi).2])

lemma split_edges (f : Finset V → ℝ) :
    (∑ e ∈ units C r k, f e) + ∑ e ∈ heavy C r k, (mult C r k e : ℝ) * f e =
      ∑ i ∈ small C r k, f (support r k i) := by
  rw [← edge_sum, units, heavy, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  by_cases h : mult C r k e = 1 <;> simp [h]

/-- Summing a symmetric weight over ordered representations counts it twice off the diagonal. -/
lemma split_ordered (hr : ∀ i ∈ C, r i ∈ C) (hrr : ∀ i ∈ C, r (r i) = i)
    (f : I → ℝ) (hf : ∀ i ∈ C, f (r i) = f i) :
    ∑ i ∈ C, f i = 2 * (∑ i ∈ small C r k, f i) + ∑ i ∈ loops C r k, f i := by
  let big := C.filter (fun i ↦ k (r i) < k i)
  have hb : ∑ i ∈ big, f i = ∑ i ∈ small C r k, f i := by
    apply sum_nbij' r r
    · intro i hi
      obtain ⟨hi,hh⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hr _ hi, by simpa [hrr i hi] using hh⟩
    · intro i hi
      obtain ⟨hi,hh⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hr _ hi, by simpa [hrr i hi] using hh⟩
    · intro i hi; exact hrr _ (mem_filter.mp hi).1
    · intro i hi; exact hrr _ (mem_filter.mp hi).1
    · intro i hi; exact (hf i (mem_filter.mp hi).1).symm
  calc _ = (∑ i ∈ big, f i) + (∑ i ∈ small C r k, f i) + ∑ i ∈ loops C r k, f i := by
          simp only [big, small, loops, sum_filter, ← sum_add_distrib]
          apply sum_congr rfl; intro i hi
          rcases lt_trichotomy (k i) (k (r i)) with h | h | h
          · simp [h, not_lt_of_ge h.le, ne_of_lt h]
          · simp [h]
          · simp [h, not_lt_of_ge h.le, ne_of_gt h]
    _ = _ := by rw [hb, two_mul]

/-- True discrete activation count, including the loop contribution. -/
theorem selected_sum (hr : ∀ i ∈ C, r i ∈ C) (hrr : ∀ i ∈ C, r (r i) = i) (A : Finset V) :
    (∑ i ∈ C, hit (support r k i) A) =
    2 * ((∑ e ∈ units C r k, hit e A) + ∑ e ∈ heavy C r k, (mult C r k e : ℝ) * hit e A) +
      ∑ i ∈ loops C r k, hit (support r k i) A := by
  rw [split_edges]
  apply split_ordered _ _ _ hr hrr
  intro i hi; simp [support, hrr i hi, Finset.pair_comm]

/-- Baseline mean with independent endpoint probabilities, before pinning loops. -/
theorem baseline_sum (hr : ∀ i ∈ C, r i ∈ C) (hrr : ∀ i ∈ C, r (r i) = i) (p : V → ℝ) :
    (∑ i ∈ C, p (k i)*p (k (r i))) =
    2 * ((∑ e ∈ units C r k, coeff p e) + ∑ e ∈ heavy C r k, (mult C r k e : ℝ) * coeff p e) +
      ∑ i ∈ loops C r k, p (k i) * p (k (r i)) := by
  rw [split_ordered C r k hr hrr (fun i ↦ p (k i)*p (k (r i)))
    (fun i hi ↦ by rw [hrr i hi, mul_comm]), split_edges]
  congr 2
  apply sum_congr rfl; intro i hi
  exact (Finset.prod_pair (f := p) (ne_of_lt (mem_filter.mp hi).2)).symm

/-- Mass of multiple edges is bounded by the raw mass on any flag that detects every
collision between distinct canonically directed representations. -/
lemma heavy_mean_le_raw_bad (P : I → Prop) [DecidablePred P] (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hb : ∀ i ∈ small C r k, ∀ j ∈ small C r k, i ≠ j → support r k i = support r k j → P i) :
    (∑ e ∈ heavy C r k, (mult C r k e : ℝ) * coeff p e) ≤
      ∑ i ∈ C.filter P, p (k i)*p (k (r i)) := by
  classical
  let B := (small C r k).filter (fun i ↦ support r k i ∈ heavy C r k)
  have hb' (i : I) (hi : i ∈ B) : P i := by
    obtain ⟨hsi,he⟩ := mem_filter.mp hi
    have hpos := mult_pos C r k (mem_filter.mp he).1
    have htwo : 1 < mult C r k (support r k i) := by have := (mem_filter.mp he).2; omega
    have hi' : i ∈ (small C r k).filter (fun j ↦ support r k j = support r k i) := mem_filter.mpr ⟨hsi,rfl⟩
    have hother : ∃ j ∈ (small C r k).filter (fun j ↦ support r k j = support r k i), j ≠ i := by
      by_contra! h0
      have hle : (small C r k).filter (fun j ↦ support r k j = support r k i) ⊆ {i} :=
        fun j hj ↦ mem_singleton.mpr (h0 j hj)
      exact (not_le_of_gt htwo) (by simpa [mult] using Finset.card_le_card hle)
    obtain ⟨j,hj,hn⟩ := hother
    exact hb i hsi j (mem_filter.mp hj).1 hn.symm (mem_filter.mp hj).2.symm
  have hbsub : B ⊆ C.filter P := fun i hi ↦ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1, hb' i hi⟩
  calc _ = ∑ e ∈ heavy C r k, ∑ i ∈ (small C r k).filter (fun i ↦ support r k i = e), coeff p (support r k i) := by
          apply sum_congr rfl; intro e he
          trans ∑ _i ∈ (small C r k).filter (fun i ↦ support r k i = e), coeff p e
          · simp [mult]
          · apply sum_congr rfl; intro i hi; rw [(mem_filter.mp hi).2]
    _ = ∑ i ∈ B, coeff p (support r k i) := sum_fiberwise_eq_sum_filter ..
    _ = ∑ i ∈ B, p (k i)*p (k (r i)) := by
      apply sum_congr rfl; intro i hi
      exact Finset.prod_pair (f := p) (ne_of_lt (mem_filter.mp (mem_filter.mp hi).1).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hbsub (fun i _ _ ↦ mul_nonneg (hp _) (hp _))

end Erdos66.KeyEdges
