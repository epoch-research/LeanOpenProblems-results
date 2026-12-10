import Submission.Proof.SecantField
import Submission.Proof.SecantRank

/-! # Coordinate dimension of blocks

The coordinate field of a joint tuple is a tower of two coordinate fields. This
computes the gain from adjoining blocks relative to any previously fixed tuple.
In characteristic zero, block ranks can also be computed by taking finite suprema
of differential spans. Only these spans, not the ambient Kähler module, need be
finite-dimensional.
-/

namespace Erdos1083.SecantBlocks

open SecantField Module KaehlerDifferential

noncomputable section

variable (K : Type*) {A : Type*} [Field K] [Field A] [Algebra K A]

section Tower

variable {P Z : Type*}


theorem coordinateDim_eq_of_range_eq {p : P → A} {z : Z → A} (h : Set.range p = Set.range z) :
    coordinateDim K p = coordinateDim K z :=
  congrArg (fun s : Set A => (Algebra.trdeg K (IntermediateField.adjoin K s)).toNat) h


theorem coordinateField_sum (p : P → A) (z : Z → A) :
    coordinateField K (Sum.elim p z) =
      (coordinateField (coordinateField K p) z).restrictScalars K := by
  simpa only [coordinateField, Set.Sum.elim_range] using
    (IntermediateField.adjoin_adjoin_left K (Set.range p) (Set.range z)).symm


theorem trdeg_coordinateField_sum (p : P → A) (z : Z → A) :
    Algebra.trdeg K (coordinateField K (Sum.elim p z)) =
      Algebra.trdeg K (coordinateField K p) +
        Algebra.trdeg (coordinateField K p) (coordinateField (coordinateField K p) z) := by
  rw [coordinateField_sum]
  let F := coordinateField K p
  let E := coordinateField F z
  have : FaithfulSMul F E :=
    (faithfulSMul_iff_algebraMap_injective F E).mpr (algebraMap F E).injective
  exact (trdeg_add_eq K F (A := E)).symm


theorem trdeg_coordinateField_lt_aleph0 [Finite P] (p : P → A) :
    Algebra.trdeg K (coordinateField K p) < Cardinal.aleph0 := by
  have : Algebra.EssFiniteType K (coordinateField K p) :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range p))
  exact trdeg_lt_aleph0 K _


theorem coordinateDim_sum_of_trdeg_lt_aleph0 (p : P → A) (z : Z → A)
    (hp : Algebra.trdeg K (coordinateField K p) < Cardinal.aleph0)
    (hz : Algebra.trdeg (coordinateField K p) (coordinateField (coordinateField K p) z) <
      Cardinal.aleph0) :
    coordinateDim K (Sum.elim p z) = coordinateDim K p + coordinateDim (coordinateField K p) z :=
  (congrArg Cardinal.toNat (trdeg_coordinateField_sum K p z)).trans (Cardinal.toNat_add hp hz)


theorem coordinateDim_sum [Finite P] [Finite Z] (p : P → A) (z : Z → A) :
    coordinateDim K (Sum.elim p z) = coordinateDim K p + coordinateDim (coordinateField K p) z :=
  coordinateDim_sum_of_trdeg_lt_aleph0 K p z (trdeg_coordinateField_lt_aleph0 K p)
    (trdeg_coordinateField_lt_aleph0 (coordinateField K p) z)


theorem coordinateDim_sum_rev [Finite P] [Finite Z] (p : P → A) (z : Z → A) :
    coordinateDim K (Sum.elim p z) = coordinateDim K z + coordinateDim (coordinateField K z) p := by
  calc
    _ = coordinateDim K (Sum.elim z p) := coordinateDim_eq_of_range_eq K (by simp [Set.union_comm])
    _ = _ := coordinateDim_sum K z p

end Tower

section FiniteSpan

variable {V ι : Type*} [AddCommGroup V] [Module K V]



theorem rank_add_two_le_of_every_deletion_of_finite_sup [DecidableEq ι]
    (p : ι → Submodule K V) (S : Finset ι) [FiniteDimensional K ↥(S.sup p)]
    (hS : S.Nonempty) (j : ℕ)
    (hbad : ∀ i ∈ S, finrank K ↥((S.erase i).sup p) < (S.card - 1) * j) :
    finrank K ↥(S.sup p) + 2 ≤ S.card * j := by
  let W := S.sup p
  let q (i : ι) := (p i).submoduleOf W
  have hmap {T : Finset ι} (hT : T ⊆ S) : (T.sup q).map W.subtype = T.sup p := by
    rw [Finset.apply_sup_eq_sup_comp (Submodule.map W.subtype)
      (fun u v => Submodule.map_sup u v _) (Submodule.map_bot _)]
    apply Finset.sup_congr rfl
    intro i hi
    change ((p i).comap W.subtype).map W.subtype = p i
    exact (W.map_comap_subtype (p i)).trans (inf_eq_right.mpr (Finset.le_sup (hT hi)))
  have hr {T : Finset ι} (hT : T ⊆ S) : finrank K ↥(T.sup q) = finrank K ↥(T.sup p) := by
    rw [← W.finrank_map_subtype_eq (T.sup q), hmap hT]
  rw [← hr (Finset.Subset.refl S)]
  exact SecantRank.rank_add_two_le_of_every_deletion q S hS j fun i hi =>
    (hr (Finset.erase_subset i S)).trans_lt (hbad i hi)


theorem finrank_sup_le_sum_finrank (p : ι → Submodule K V) [∀ i, FiniteDimensional K (p i)]
    (S : Finset ι) : finrank K ↥(S.sup p) ≤ ∑ i ∈ S, finrank K (p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

end FiniteSpan

variable {ι N : Type*}


def tuple (x : ι → N → A) (S : Finset ι) (h : S × N) : A := x h.1 h.2


def blockRank (x : ι → N → A) (S : Finset ι) : ℕ := coordinateDim K (tuple x S)


theorem dSpan_tuple (x : ι → N → A) (S : Finset ι) :
    dSpan K (tuple x S) = S.sup (fun i => dSpan K (x i)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Finset.sup_le ?_)
  · rintro _ ⟨⟨⟨i, hi⟩, n⟩, rfl⟩
    exact (Finset.le_sup (f := fun i => dSpan K (x i)) hi) (d_mem_dSpan K (x i) n)
  · intro i hi
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact d_mem_dSpan K (tuple x S) (⟨i, hi⟩, n)


theorem blockRank_eq_finrank_sup_dSpan [CharZero A] (x : ι → N → A) (S : Finset ι) :
    blockRank K x S = finrank A ↥(S.sup (fun i => dSpan K (x i))) := by
  rw [blockRank, ← dSpan_tuple, finrank_dSpan_eq_trdeg]


theorem blockRank_add_two_le_of_every_deletion [CharZero A] [Finite N] [DecidableEq ι]
    (x : ι → N → A) (S : Finset ι) (hS : S.Nonempty) (j : ℕ)
    (hbad : ∀ i ∈ S, blockRank K x (S.erase i) < (S.card - 1) * j) :
    blockRank K x S + 2 ≤ S.card * j := by
  simp only [blockRank_eq_finrank_sup_dSpan] at hbad ⊢
  exact rank_add_two_le_of_every_deletion_of_finite_sup A _ S hS j hbad

omit [Field A] in

theorem range_tuple (x : ι → N → A) (S : Finset ι) :
    Set.range (tuple x S) = ⋃ i ∈ S, Set.range (x i) := by
  ext a
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨i, n⟩, rfl⟩
    exact ⟨i, i.property, n, rfl⟩
  · rintro ⟨i, hi, n, rfl⟩
    exact ⟨(⟨i, hi⟩, n), rfl⟩


theorem blockRank_singleton (x : ι → N → A) (i : ι) :
    blockRank K x {i} = coordinateDim K (x i) :=
  coordinateDim_eq_of_range_eq K (by rw [range_tuple, Finset.set_biUnion_singleton])



theorem blockRank_union [Finite N] [DecidableEq ι] (x : ι → N → A) (S T : Finset ι) :
    blockRank K x (S ∪ T) = blockRank K x S + blockRank (coordinateField K (tuple x S)) x T := by
  calc
    _ = coordinateDim K (Sum.elim (tuple x S) (tuple x T)) := coordinateDim_eq_of_range_eq K (by
      simp only [Set.Sum.elim_range, range_tuple, Finset.set_biUnion_union])
    _ = _ := coordinateDim_sum K _ _



theorem blockRank_insert [Finite N] [DecidableEq ι] (x : ι → N → A) (S : Finset ι) (i : ι) :
    blockRank K x (insert i S) =
      blockRank K x S + coordinateDim (coordinateField K (tuple x S)) (x i) := by
  rw [← Finset.union_singleton, blockRank_union, blockRank_singleton]


theorem blockRank_eq_anchor_add_sdiff [Finite N] [DecidableEq ι] (x : ι → N → A)
    {S T : Finset ι} (hST : S ⊆ T) :
    blockRank K x T = blockRank K x S + blockRank (coordinateField K (tuple x S)) x (T \ S) := by
  simpa only [Finset.union_sdiff_of_subset hST] using blockRank_union K x S (T \ S)


theorem blockRank_le_sum [CharZero A] [Finite N] (x : ι → N → A) (S : Finset ι) :
    blockRank K x S ≤ ∑ i ∈ S, coordinateDim K (x i) := by
  rw [blockRank_eq_finrank_sup_dSpan]
  simpa only [finrank_dSpan_eq_trdeg] using finrank_sup_le_sum_finrank A (fun i => dSpan K (x i)) S


theorem blockRank_le_anchor_add_sum [CharZero A] [Finite N] [DecidableEq ι] (x : ι → N → A)
    {S T : Finset ι} (hST : S ⊆ T) :
    blockRank K x T ≤ blockRank K x S +
      ∑ i ∈ T \ S, coordinateDim (coordinateField K (tuple x S)) (x i) := by
  rw [blockRank_eq_anchor_add_sdiff K x hST]
  exact Nat.add_le_add_left (blockRank_le_sum _ x _) _



theorem blockRank_le_anchor_add_card_mul [CharZero A] [Finite N] [DecidableEq ι] (x : ι → N → A)
    {S T : Finset ι} (hST : S ⊆ T) (b : ℕ)
    (hb : ∀ i ∈ T, i ∉ S → coordinateDim (coordinateField K (tuple x S)) (x i) ≤ b) :
    blockRank K x T ≤ blockRank K x S + (T.card - S.card) * b := by
  refine (blockRank_le_anchor_add_sum K x hST).trans (Nat.add_le_add_left ?_ _)
  simpa only [Nat.nsmul_eq_mul, Finset.card_sdiff_of_subset hST] using
    (T \ S).sum_le_card_nsmul (fun i => coordinateDim (coordinateField K (tuple x S)) (x i)) b
      (fun i hi => hb i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)


theorem blockRank_univ [Fintype ι] (x : ι → N → A) :
    blockRank K x Finset.univ = coordinateDim K (Function.uncurry x) := by
  apply coordinateDim_eq_of_range_eq
  ext a
  constructor
  · rintro ⟨⟨i, n⟩, rfl⟩
    exact ⟨(i.val, n), rfl⟩
  · rintro ⟨⟨i, n⟩, rfl⟩
    exact ⟨(⟨i, Finset.mem_univ i⟩, n), rfl⟩












end
end Erdos1083.SecantBlocks
