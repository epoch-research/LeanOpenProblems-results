import Submission.SeamRemote

/-!
# Aggregating finite covers of incidence graphs

Only the edge pools and the index set need to be finite. The cover may overlap,
need not be a partition, and may over-cover the target. All bounds use the same
vertex weights and the same free set at each center. No simplicity, looplessness,
or disjointness of the two orientations is assumed.
-/

namespace Erdos66.Far.GraphCover
open Finset Erdos66.Seam
open scoped BigOperators

variable {E V ι : Type*}

/-- Pointwise cover, without requiring decidable equality on edges or indices. -/
def Covers (q : Finset E) (J : Finset ι) (Q : ι → Finset E) : Prop :=
  ∀ e ∈ q, ∃ i ∈ J, e ∈ Q i

variable {q : Finset E} {J : Finset ι} {Q : ι → Finset E}

theorem covers_iff_subset_biUnion [DecidableEq E] : Covers q J Q ↔ q ⊆ J.biUnion Q :=
  ⟨fun h _ he ↦ mem_biUnion.mpr (h _ he), fun h _ he ↦ mem_biUnion.mp (h he)⟩

/-- Project the tagged occurrences `(i,e)` to edges: every target edge occurs
at least once, and repetitions can only increase a nonnegative sum. -/
theorem Covers.sum_le (h : Covers q J Q) {f : E → ℝ} (hf : ∀ e, 0 ≤ f e) :
    ∑ e ∈ q, f e ≤ ∑ i ∈ J, ∑ e ∈ Q i, f e := by
  classical
  let pr : (Σ _ : ι, E) → E := fun t ↦ t.2
  have hs : q ⊆ (J.sigma Q).image pr := by
    intro e he
    obtain ⟨i, hi, he'⟩ := h e he
    exact mem_image.mpr ⟨⟨i, e⟩, mem_sigma.mpr ⟨hi, he'⟩, rfl⟩
  calc
    _ ≤ ∑ e ∈ (J.sigma Q).image pr, f e := sum_le_sum_of_subset_of_nonneg hs fun e _ _ ↦ hf e
    _ ≤ ∑ t ∈ J.sigma Q, f (pr t) := sum_image_le_of_nonneg fun e _ ↦ hf e
    _ = _ := sum_sigma J Q (fun t ↦ f (pr t))

private theorem Covers.sum_le_card_mul (h : Covers q J Q) {f : E → ℝ} (hf : ∀ e, 0 ≤ f e)
    {b : ℝ} (hb : ∀ i ∈ J, ∑ e ∈ Q i, f e ≤ b) : ∑ e ∈ q, f e ≤ (J.card : ℝ) * b :=
  (h.sum_le hf).trans (by simpa only [nsmul_eq_mul] using J.sum_le_card_nsmul _ _ hb)

variable [DecidableEq V] (p : V → unitInterval) (l r : E → V) (free : V → Finset V)

/-- The distinct opposite endpoints when the first endpoint map is fixed at `v`.
Swapping the two maps gives the other half of `Seam.nbrs`. -/
abbrev oriented (l r : E → V) (s : Finset E) (v : V) : Finset V :=
  (s.filter fun e ↦ l e = v).image r

private theorem mem_nbrs_iff {v w : V} : w ∈ nbrs l r q v ↔
    ∃ e ∈ q, (l e = v ∧ r e = w) ∨ (r e = v ∧ l e = w) := by
  simp only [nbrs, mem_union, mem_image, mem_filter]
  grind

/-- A nonfree neighbor has a witnessing edge and so is a nonfree neighbor in at
least one local pool. In particular, `free v` must not change from bin to bin. -/
theorem Covers.nonfree (h : Covers q J Q) (v : V) :
    Covers (nbrs l r q v \ free v) J (fun i ↦ nbrs l r (Q i) v \ free v) := by
  intro w hw
  obtain ⟨hn, hf⟩ := mem_sdiff.mp hw
  obtain ⟨e, he, hedge⟩ := (mem_nbrs_iff l r).mp hn
  obtain ⟨i, hi, hei⟩ := h e he
  exact ⟨i, hi, mem_sdiff.mpr ⟨(mem_nbrs_iff l r).mpr ⟨e, hei, hedge⟩, hf⟩⟩

/-- Use this sharp version when a pool estimate already treats the entire
nonfree neighborhood. Mass and star budgets may be different. -/
theorem bounds_of_nbrs (h : Covers q J Q) {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 ≤ δ)
    (hlocal : ∀ i ∈ J, (Q i).Nonempty →
      mass p (endsOf l r) (Q i) ≤ μ ∧
      ∀ v, ∑ w ∈ nbrs l r (Q i) v \ free v, (p w : ℝ) ≤ δ) :
    mass p (endsOf l r) q ≤ (J.card : ℝ) * μ ∧
    ∀ v, ∑ w ∈ nbrs l r q v \ free v, (p w : ℝ) ≤ (J.card : ℝ) * δ := by
  have hall (i) (hi : i ∈ J) : mass p (endsOf l r) (Q i) ≤ μ ∧
      ∀ v, ∑ w ∈ nbrs l r (Q i) v \ free v, (p w : ℝ) ≤ δ := by
    rcases (Q i).eq_empty_or_nonempty with he | hn
    · simp [he, mass, nbrs, hμ, hδ]
    · exact hlocal i hi hn
  constructor
  · exact h.sum_le_card_mul (fun e ↦ prod_nonneg fun v _ ↦ (p v).2.1) fun i hi ↦ (hall i hi).1
  · intro v
    exact (h.nonfree l r free v).sum_le_card_mul (fun w ↦ (p w).2.1) fun i hi ↦ (hall i hi).2 v

/-- The two oriented sums majorize the distinct nonfree neighborhood. We need
not subtract the free vertices in the first summand. -/
theorem nonfree_le_oriented (s : Finset E) (v : V) :
    ∑ w ∈ nbrs l r s v \ free v, (p w : ℝ) ≤
      (∑ w ∈ oriented l r s v, (p w : ℝ)) + ∑ w ∈ oriented r l s v \ free v, (p w : ℝ) := by
  let A := oriented l r s v
  let B := oriented r l s v \ free v
  have hs : nbrs l r s v \ free v ⊆ A ∪ B := by
    intro w hw
    obtain ⟨hw, hf⟩ := mem_sdiff.mp hw
    rcases mem_union.mp hw with ha | hb
    · exact mem_union_left B ha
    · exact mem_union_right A (mem_sdiff.mpr ⟨hb, hf⟩)
  calc
    _ ≤ ∑ w ∈ A ∪ B, (p w : ℝ) := sum_le_sum_of_subset_of_nonneg hs fun w _ _ ↦ (p w).2.1
    _ ≤ _ := (le_add_of_nonneg_right (sum_nonneg (s := A ∩ B) fun w _ ↦ (p w).2.1)).trans_eq
      sum_union_inter

/-- Cover bound from *distinct* oriented neighbor sums on occupied pools. -/
theorem bounds_of_oriented (h : Covers q J Q) {μ : ℝ} (hμ : 0 ≤ μ)
    (hm : ∀ i ∈ J, (Q i).Nonempty → mass p (endsOf l r) (Q i) ≤ μ)
    (hl : ∀ i ∈ J, (Q i).Nonempty → ∀ v, ∑ w ∈ oriented l r (Q i) v, (p w : ℝ) ≤ μ)
    (hr : ∀ i ∈ J, (Q i).Nonempty → ∀ v, ∑ w ∈ oriented r l (Q i) v \ free v, (p w : ℝ) ≤ μ) :
    mass p (endsOf l r) q ≤ (J.card : ℝ) * μ ∧
    ∀ v, ∑ w ∈ nbrs l r q v \ free v, (p w : ℝ) ≤ 2 * (J.card : ℝ) * μ := by
  have H := bounds_of_nbrs p l r free h hμ (add_nonneg hμ hμ) fun i hi hn ↦
    ⟨hm i hi hn, fun v ↦ (nonfree_le_oriented p l r free (Q i) v).trans
      (add_le_add (hl i hi hn v) (hr i hi hn v))⟩
  exact ⟨H.1, fun v ↦ (H.2 v).trans_eq (by ring)⟩

/-- Removing free vertices from an oriented image is exactly a filter on the
opposite endpoint before taking the image. No injectivity is needed. -/
theorem oriented_sdiff (s : Finset E) (v : V) (F : Finset V) :
    oriented l r s v \ F = (s.filter fun e ↦ l e = v ∧ r e ∉ F).image r := by
  ext w
  simp only [oriented, mem_sdiff, mem_image, mem_filter]
  grind

/-- Edge-sum interface. Parallel copies may be charged repeatedly in the local
bounds; the global neighborhood is still `Seam.nbrs`, counted without repetition. -/
theorem bounds_of_edges (h : Covers q J Q) {μ : ℝ} (hμ : 0 ≤ μ)
    (hm : ∀ i ∈ J, (Q i).Nonempty → mass p (endsOf l r) (Q i) ≤ μ)
    (hl : ∀ i ∈ J, (Q i).Nonempty → ∀ v,
      ∑ e ∈ (Q i).filter (fun e ↦ l e = v), (p (r e) : ℝ) ≤ μ)
    (hr : ∀ i ∈ J, (Q i).Nonempty → ∀ v,
      ∑ e ∈ (Q i).filter (fun e ↦ r e = v ∧ l e ∉ free v), (p (l e) : ℝ) ≤ μ) :
    mass p (endsOf l r) q ≤ (J.card : ℝ) * μ ∧
    ∀ v, ∑ w ∈ nbrs l r q v \ free v, (p w : ℝ) ≤ 2 * (J.card : ℝ) * μ := by
  apply bounds_of_oriented p l r free h hμ hm
  · intro i hi hn v
    exact (sum_image_le_of_nonneg (fun w _ ↦ (p w).2.1)).trans (hl i hi hn v)
  · intro i hi hn v
    rw [oriented_sdiff]
    exact (sum_image_le_of_nonneg (fun w _ ↦ (p w).2.1)).trans (hr i hi hn v)

/-- In a local right-fiber estimate it suffices to pay for the `Big` edges if
all the other left endpoints are free at their right endpoint. -/
theorem nonfree_edges_le_big (s : Finset E) (Big : E → Prop) [DecidablePred Big]
    (htiny : ∀ e ∈ s, ¬ Big e → l e ∈ free (r e)) (v : V) :
    ∑ e ∈ s.filter (fun e ↦ r e = v ∧ l e ∉ free v), (p (l e) : ℝ) ≤
    ∑ e ∈ s.filter (fun e ↦ r e = v ∧ Big e), (p (l e) : ℝ) := by
  apply sum_le_sum_of_subset_of_nonneg _ fun e _ _ ↦ (p (l e)).2.1
  intro e he
  obtain ⟨hes, hv, hf⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hes, hv, not_not.mp (fun h ↦ hf (hv ▸ htiny e hes h))⟩

/-- One can use ordinary products of left and right weights in a loopless pool.
Without looplessness the factor of a loop in `Seam.mass` is just `p (l e)`. -/
theorem mass_eq_sum_mul_of_ne (s : Finset E) (hne : ∀ e ∈ s, l e ≠ r e) :
    mass p (endsOf l r) s = ∑ e ∈ s, (p (l e) : ℝ) * (p (r e) : ℝ) :=
  sum_congr rfl fun e he ↦ by simp [endsOf, hne e he]

/-- For parallel multiplicity, the *single ordered fiber* at `(a,b)` need only
lie in the comparison pool. No factor for the number of pools is incurred. -/
theorem parallelCount_le_of_fiber_subset (a b : V) {s : Finset E}
    (hs : ∀ e ∈ q, l e = a → r e = b → e ∈ s) :
    parallelCount l r q a b ≤ parallelCount l r s a b := by
  apply card_le_card
  intro e he
  obtain ⟨he, hl, hr⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hs e he hl hr, hl, hr⟩

/-- If endpoint tags locate each edge's comparison pool, its multiplicity at
fixed keys is bounded using only the pool for those two tags. -/
theorem parallelCount_le_tagged {S T : Type*} (L : V → S) (R : V → T) (pool : S → T → Finset E)
    (hs : ∀ e ∈ q, e ∈ pool (L (l e)) (R (r e))) (a b : V) :
    parallelCount l r q a b ≤ parallelCount l r (pool (L a) (R b)) a b :=
  parallelCount_le_of_fiber_subset l r a b fun e he hl hr ↦ by simpa [hl, hr] using hs e he

/-- Number of centers in the `Seam.remote_upper` endpoint sum. -/
theorem card_ends_le (q : Finset E) : (q.biUnion (endsOf l r)).card ≤ 2 * q.card := by
  rw [Nat.mul_comm]
  exact card_biUnion_le_card_mul q (endsOf l r) 2 fun e _ ↦
    (card_insert_le (l e) {r e}).trans (by simp)

end Erdos66.Far.GraphCover
