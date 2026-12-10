import Submission.RoutingDefs
import Submission.PayScheduleBudget

/-! # Paying for schedules

For a set of processed indices `I`, the purchased graph is `I.sup s.item ⊔ F`.
Only `F`, the union of the return links, is passed as the fault graph for the
next purchase. Thus the fault degree grows with the batch count, regardless of
the degrees of the targets.
-/

open SimpleGraph Finset

namespace EGSolve.Pool
namespace Schedule

variable {V : Type*} [Fintype V] {G A B : SimpleGraph V} {R : Finset V} {D : ℕ}

theorem item_le (s : Schedule G R D A) (i : Fin s.m) : s.item i ≤ A :=
  (le_iSup s.item i).trans_eq s.total

open Classical in
/-- Pay for any set of batches. The witness `F` contains only the accumulated links:
it avoids *all* targets, including the ones not yet processed. -/
theorem pay_finset (s : Schedule G R D A)
    (outside : ∀ ⦃v w⦄, A.Adj v w → v ∉ R ∧ w ∉ R)
    (I : Finset (Fin s.m)) (hf : 200 * I.card ≤ D) :
    ∃ F : SimpleGraph V, F ≤ G ∧ Disjoint A F ∧ F.maxDegree ≤ 2 * I.card ∧
      Budget (I.sup s.item ⊔ F) (∑ i ∈ I, s.price i) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨⊥, bot_le, disjoint_bot_right, ?_, ?_⟩
    · simp only [card_empty, Nat.mul_zero, Nat.le_zero, maxDegree_eq_zero_iff]
    · simp only [sup_empty, sup_bot_eq, sum_empty]
      exact ⟨∅, by simp, by simp [IsDecomposition], by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hf ⊢
    obtain ⟨F, hF, avoidF, degF, paid⟩ := ih (by omega)
    obtain ⟨L, hL, fresh, degL, touch, bought⟩ := s.buy i F (by omega)
    have avoidL : Disjoint A L := SimpleGraph.disjoint_left.mpr fun _ _ ha hl =>
      (touch hl).elim (outside ha).1 (outside ha).2
    have old_le : I.sup s.item ≤ A := Finset.sup_le fun j _ => s.item_le j
    have new_old : Disjoint (s.item i) (I.sup s.item) := Finset.disjoint_sup_right.mpr
      fun _ hj => s.disj (fun h => hi (h.symm ▸ hj))
    have sep : Disjoint (s.item i ⊔ L) (I.sup s.item ⊔ F) :=
      (new_old.sup_right (avoidF.mono_left (s.item_le i))).sup_left
        ((avoidL.mono_left old_le).symm.sup_right fresh)
    refine ⟨L ⊔ F, sup_le hL hF, avoidL.sup_right avoidF, ?_, ?_⟩
    · apply (maxDegree_sup_le_add L F (dSup := fun _ _ => propDecidable _)).trans
      omega
    · rw [sup_insert, sum_insert hi, sup_sup_sup_comm]
      exact budget_sup_of_disjoint sep bought paid

/-- The whole schedule pays for a spanning subgraph of `G` covering `A`, at the
sum of its batch prices. -/
theorem pay (s : Schedule G R D A) (hA : A ≤ G)
    (outside : ∀ ⦃v w⦄, A.Adj v w → v ∉ R ∧ w ∉ R) (hf : 200 * s.m ≤ D) :
    ∃ P' : SimpleGraph V, A ≤ P' ∧ P' ≤ G ∧ Budget P' (∑ i, s.price i) := by
  obtain ⟨F, hF, _, _, paid⟩ := s.pay_finset outside univ
    (by simpa only [card_univ, Fintype.card_fin] using hf)
  rw [sup_univ_eq_iSup, s.total] at paid
  exact ⟨A ⊔ F, le_sup_left, sup_le hA hF, paid⟩

/-- Concatenate schedules for disjoint targets. The left and right indices retain
their respective items and prices, so both totals are exact. -/
theorem append (s : Schedule G R D A) (t : Schedule G R D B) (hd : Disjoint A B) :
    ∃ u : Schedule G R D (A ⊔ B), u.m = s.m + t.m ∧
      (∑ i, u.price i) = (∑ i, s.price i) + ∑ j, t.price j := by
  let e : Fin (s.m + t.m) ≃ Fin s.m ⊕ Fin t.m := finSumFinEquiv.symm
  let item := Sum.elim s.item t.item
  let price := Sum.elim s.price t.price
  have cross (i j) : Disjoint (s.item i) (t.item j) := hd.mono (s.item_le i) (t.item_le j)
  have sep : Pairwise fun i j => Disjoint (item i) (item j) := by
    rintro (i | i) (j | j) hij
    · exact s.disj fun h => hij (congrArg Sum.inl h)
    · exact cross i j
    · exact (cross j i).symm
    · exact t.disj fun h => hij (congrArg Sum.inr h)
  have total : (⨆ i, item i) = A ⊔ B := by
    rw [iSup_sum]
    exact congrArg₂ (· ⊔ ·) s.total t.total
  have buy : ∀ i, Buy G R D (item i) (price i) := by
    rintro (i | j)
    · exact s.buy i
    · exact t.buy j
  refine ⟨{ m := s.m + t.m
            item := fun i => item (e i)
            price := fun i => price (e i)
            disj := fun _ _ hij => sep (e.injective.ne hij)
            total := e.iSup_comp.trans total
            buy := fun i => buy (e i) }, rfl, ?_⟩
  exact (e.sum_comp price).trans (Fintype.sum_sum_type price)

end Schedule

alias pay_schedule := Schedule.pay

end EGSolve.Pool
