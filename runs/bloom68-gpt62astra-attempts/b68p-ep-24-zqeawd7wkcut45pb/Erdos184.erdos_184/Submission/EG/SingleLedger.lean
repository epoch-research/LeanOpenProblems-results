import Submission.EG.SingleColor
import Submission.EG.Scales

/-! # Exact assembly of the three colors

Subtract the union `T` of the returns from the reserved stock, *not* from a
new induced graph. Thus what is left is precisely the unused arms together
with the unused edges of the three original interiors.
-/
namespace EG.Single
open Arms

private theorem join_cover {A B : Edges} {u v : ℝ} (hd : Disjoint A B) (ca : Cover A u) (cb : Cover B v) :
    Cover (A ∪ B) (u + v) := by
  obtain ⟨P, ha, ea, na⟩ := ca
  obtain ⟨Q, hb, eb, nb⟩ := cb
  refine ⟨P + Q, fun e he => (Multiset.mem_add.mp he).elim (ha e) (hb e), ?_, by simpa using add_le_add na nb⟩
  rw [Multiset.add_bind, ea, eb]
  exact congrArg Finset.val (Finset.disjUnion_eq_union _ _ hd)

private theorem cover_colors (F : Fin 3 → Edges) {b : ℝ}
    (hd : Pairwise fun i j => Disjoint (F i) (F j)) (cov : ∀ i, Cover (F i) b) :
    Cover (Finset.univ.biUnion F) (3*b) := by
  choose D atom ledger budget using cov
  refine ⟨Finset.univ.val.bind D, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨i, _, hi⟩ := Multiset.mem_bind.mp hP
    exact atom i P hi
  · rw [Multiset.bind_assoc]
    calc _ = Finset.univ.val.bind (fun i => (F i).val) := Multiset.bind_congr (fun i _ => ledger i)
         _ = _ := (Body.bind_eq_iff _ _ _).mpr ⟨fun _ _ _ _ h => hd h, rfl⟩
  · rw [Multiset.card_bind, Finset.sum_map_val, Nat.cast_sum]
    calc _ ≤ ∑ _i : Fin 3, b := Finset.sum_le_sum fun i _ => budget i
         _ = _ := by simp

private theorem by_edges {S : VSet} {E : Edges} (h : On S E) : Cover E (E.card : ℝ) := by
  apply Body.cover_of_atoms E (fun e => {e}) _ _ Finset.biUnion_singleton_eq_self le_rfl
  · intro e he
    induction e using Sym2.inductionOn with | _ x y => exact .inl ⟨x, y, (h he).2.2, rfl⟩
  · exact fun _ _ _ _ hij => Finset.disjoint_singleton.mpr hij

/-- After at most `3*n` body cycles and `6*n` singleton arms, only a subset
of the original color interiors remains. Lifting a cover of that subset
restores an exact multiset partition of `E`. -/
theorem finish_allocation {S : VSet} {E : Edges} {U : Fin 3 → VSet} (a : Allocation E S U) (onE : On S E) :
    ∃ F ⊆ interiors E U, ∀ {b : ℝ}, Cover F b → Cover E (9*S.card + b) := by
  classical
  choose m hm R hR cov using close_color a
  let T := Finset.univ.biUnion R
  have sub : T ⊆ a.arms.edges ∪ interiors E U := Finset.biUnion_subset.mpr fun i _ => (hR i).trans (reserve_subset a i)
  have mixed (i j) := (body_disjoint_reserve a i j).mono_right (hR j)
  have disj : Pairwise fun i j => Disjoint (a.body i ∪ R i) (a.body j ∪ R j) := fun i j hij =>
    disjoint_unions (a.body_disjoint hij) (mixed i j) (mixed j i).symm ((reserve_disjoint a hij).mono (hR i) (hR j))
  have paid : Cover (Finset.univ.biUnion a.body ∪ T) (3*S.card) := by
    simpa only [Finset.biUnion_union] using cover_colors (fun i => a.body i ∪ R i) disj
      (fun i => Scales.cover_mono (cov i) (Nat.cast_le.mpr (hm i)))
  have arms : On S (a.arms.edges \ T) := fun _ _ he => onE (a.arms.edges_subset (Finset.sdiff_subset he))
  have armPaid : Cover (a.arms.edges \ T) (6*S.card) := by
    apply Scales.cover_mono (by_edges arms)
    exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset : a.arms.edges \ T ⊆ _)).trans a.arms.card_edges_le
  refine ⟨interiors E U \ T, Finset.sdiff_subset, ?_⟩
  intro b interiorPaid
  have rest : Cover ((a.arms.edges ∪ interiors E U) \ T) (6*S.card + b) := by
    rw [Finset.union_sdiff_distrib]
    exact join_cover (a.arms_disjoint_interiors.mono Finset.sdiff_subset Finset.sdiff_subset) armPaid interiorPaid
  have full := join_cover (Finset.disjoint_union_left.mpr
    ⟨a.reserved_disjoint_bodies.symm.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩) paid rest
  rw [Finset.union_assoc, Finset.union_sdiff_of_subset sub, Finset.union_comm, a.total] at full
  exact Scales.cover_mono full (by linarith)

end EG.Single
