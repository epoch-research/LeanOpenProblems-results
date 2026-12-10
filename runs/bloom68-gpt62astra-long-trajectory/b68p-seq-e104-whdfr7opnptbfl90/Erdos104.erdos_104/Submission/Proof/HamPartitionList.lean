import Submission.Proof.HamPartitionPool

/-! # Direct weighted-list interface

No conversion of the list of points to a set. Both the filter and the sum in
the conclusion count every occurrence with its original real weight.
-/
namespace HamPartition
noncomputable section
open scoped Classical
variable {d n : ℕ}

def listLeaf (l : List (V d × ℝ)) (f : Fin n → Poly d) (b : Bin n) : List (V d × ℝ) :=
  l.filter fun z => decide (z.1 ∈ leaf f b)

private theorem sum_filter_read {α : Type*} (l : List α) (g : α → ℝ) (p : α → Prop) :
    ((l.filter (fun a => decide (p a))).map g).sum = (l.map fun a => if p a then g a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

private theorem sum_list_read {α : Type*} (l : List α) (g : α → ℝ) :
    (l.map g).sum = ∑ i : Fin l.length, g (l.get i) := by
  rw [← List.sum_ofFn, ← List.ofFn_getElem_eq_map l g]; rfl

/-- Partition an actual weighted point list in coordinates in `ℝ^d`. -/
theorem weighted_list_partition (l : List (V d × ℝ)) (hw : ∀ z ∈ l, 0 ≤ z.2)
    {r : ℕ} (hr : 0 < r) : ∃ f : Fin (steps d r) → Poly d,
      wall f ≠ 0 ∧ (wall f).totalDegree ≤ 4*d^2*r ∧
      ∀ b, ((listLeaf l f b).map Prod.snd).sum ≤ (l.map Prod.snd).sum / (r:ℝ)^d := by
  obtain ⟨f,h⟩ := finite_pool_partition Finset.univ (fun i => (l.get i).1) (fun i => (l.get i).2)
    (fun i _ => hw _ (l.get_mem i)) hr
  refine ⟨f, h.nonzero, h.degree, fun b => ?_⟩
  rw [listLeaf, sum_filter_read]
  simpa only [sum_list_read, leafPool, Finset.sum_filter, Nat.cast_pow] using h.cap b

end
end HamPartition
