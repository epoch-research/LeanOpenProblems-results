import Submission.Lower.Defs

/-! For an array of distinct edge inputs one of the linear projections
separates the whole array. Any two unequal input vectors can give equal
projections in fewer than `card (Inp u v)` directions, by Vandermonde. -/

namespace Erdos571.Alg
open Fintype Finset

open Classical in
private theorem card_equal_lin_le {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    {u v : ℕ} {x y : Inp u v → K} (hxy : x ≠ y) :
    (univ.filter fun d : k => lin d x = lin d y).card ≤ card (Inp u v) := by
  let A := univ.filter fun d : k => lin d x = lin d y
  change A.card ≤ _
  by_contra! h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (card (Inp u v))) (β := A)
    (by simpa using h.le)
  let eqv := equivFin (Inp u v)
  let nodes (i : Fin (card (Inp u v))) := algebraMap k K (f i).val
  have hinj : Function.Injective nodes :=
    (algebraMap k K).injective.comp (Subtype.val_injective.comp f.injective)
  have hsum (d : k) (hd : lin d x = lin d y) :
      (∑ j, (x j - y j) * (algebraMap k K d) ^ (eqv j).val) = 0 := by
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr hd
  have hz := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (v := fun i => x (eqv.symm i) - y (eqv.symm i)) hinj (fun i => by
      have hi := (Finset.mem_filter.mp (f i).property).2
      simpa [nodes, ← eqv.sum_comp] using hsum (f i).val hi)
  apply hxy
  funext j
  apply sub_eq_zero.mp
  simpa using congrFun hz (eqv j)

open Classical in
theorem exists_direction {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    {u v m : ℕ} (w : Fin m → Inp u v → K) (hw : Function.Injective w)
    (hk : m ^ 2 * card (Inp u v) < card k) :
    ∃ d : k, Function.Injective (fun i => lin d (w i)) := by
  let A (z : Fin m × Fin m) := univ.filter fun d : k => z.1 ≠ z.2 ∧ lin d (w z.1) = lin d (w z.2)
  have ha (z : Fin m × Fin m) : (A z).card ≤ card (Inp u v) := by
    by_cases h : z.1 = z.2
    · simp [A, h]
    · simpa [A, h] using card_equal_lin_le (k := k) (hw.ne h)
  let B := univ.biUnion A
  have hB : B.card < card k := calc
    B.card ≤ ∑ z, (A z).card := card_biUnion_le
    _ ≤ ∑ _ : Fin m × Fin m, card (Inp u v) := sum_le_sum fun z _ => ha z
    _ = m^2 * card (Inp u v) := by simp [sq]
    _ < _ := hk
  have hn : B ≠ univ := by intro e; simp [e] at hB
  obtain ⟨d, _, hd⟩ := not_subset.mp (show ¬univ ⊆ B by simpa using hn)
  refine ⟨d, fun i j heq => ?_⟩
  by_contra h
  exact hd (mem_biUnion.mpr ⟨(i,j), mem_univ _, mem_filter.mpr ⟨mem_univ _, h, heq⟩⟩)

end Erdos571.Alg
