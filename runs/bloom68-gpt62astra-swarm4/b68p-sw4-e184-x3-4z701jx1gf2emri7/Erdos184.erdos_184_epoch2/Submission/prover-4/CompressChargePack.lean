import Submission.CompressDefs

/-! Exact assembly of `Packing` witnesses. The sets of edges must be disjoint;
there is no disjointness requirement on vertices or on the supports of cycles. -/

namespace Erdos184.Local
open Finset

namespace Charge

/-- The union of disjoint finite sets adds their underlying multisets. -/
theorem val_union {α : Type*} [DecidableEq α] {A B : Finset α} (h : Disjoint A B) :
    (A ∪ B).val = A.val + B.val := by
  rw [← disjUnion_eq_union A B h, disjUnion_val]

/-- In a disjoint family, `biUnion` forgets no multiplicities. -/
theorem val_biUnion {I α : Type*} [DecidableEq α] (s : Finset I) (A : I → Finset α)
    (h : Pairwise fun i j => Disjoint (A i) (A j)) :
    (s.biUnion A).val = ∑ i ∈ s, (A i).val := by
  have ds : (s : Set I).PairwiseDisjoint A := fun _ _ _ _ hij => h hij
  exact congrArg Finset.val (disjiUnion_eq_biUnion s A ds).symm

end Charge

namespace Packing
variable {V I : Type*} {E F : Edges V}

theorem singles_subset (p : Packing E) : p.singles ⊆ E := fun _ he =>
  Multiset.mem_of_le (p.eq_edges ▸ Multiset.le_add_left _ _) he

variable [DecidableEq V]

/-- Concatenate the cycles, and take the disjoint union of the singletons. -/
def glue (p : Packing E) (q : Packing F) (dj : Disjoint E F) : Packing (E ∪ F) where
  cycles := p.cycles ++ q.cycles
  singles := p.singles ∪ q.singles
  proper := fun l hl => (List.mem_append.mp hl).elim (p.proper l) (q.proper l)
  eq_edges := by
    rw [List.flatMap_append, ← Multiset.coe_add,
      Charge.val_union (dj.mono p.singles_subset q.singles_subset), Charge.val_union dj,
      add_add_add_comm, p.eq_edges, q.eq_edges]

theorem size_glue (p : Packing E) (q : Packing F) (dj : Disjoint E F) :
    (p.glue q dj).size = p.size + q.size := by
  simp only [Packing.size, glue, List.length_append,
    card_union_of_disjoint (dj.mono p.singles_subset q.singles_subset), add_add_add_comm]

/-- A finite disjoint family can be packed with exactly the sum of its packing sizes. -/
theorem glueBiUnion {A : I → Edges V} (p : ∀ i, Packing (A i))
    (dj : Pairwise fun i j => Disjoint (A i) (A j)) (s : Finset I) :
    ∃ z : Packing (s.biUnion A), z.size = ∑ i ∈ s, (p i).size := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty, sum_empty]
    exact ⟨⟨[], ∅, by simp, by simp⟩, rfl⟩
  | @insert i s hi ih =>
    obtain ⟨r, hr⟩ := ih
    rw [biUnion_insert, sum_insert hi]
    have sep : Disjoint (A i) (s.biUnion A) := (disjoint_biUnion_right ..).mpr
      fun j hj => dj (fun hij => hi (hij ▸ hj))
    exact ⟨(p i).glue r sep, by rw [size_glue, hr]⟩

/-- Split each `A i` at its own routed edge set `J i`. The passed packing handles
all the `J i` together with `R`; every other edge belongs to its original bank. -/
theorem glueRouted [Fintype I] {A J : I → Edges V} {R : Edges V}
    (sub : ∀ i, J i ⊆ A i) (dj : Pairwise fun i j => Disjoint (A i) (A j))
    (away : ∀ i, Disjoint (A i) R) (passed : Packing (R ∪ univ.biUnion J))
    (bank : ∀ i, Packing (A i \ J i)) :
    ∃ z : Packing (univ.biUnion A ∪ R), z.size = passed.size + ∑ i, (bank i).size := by
  classical
  let rem i := A i \ J i
  have disj : Pairwise fun i j => Disjoint (rem i) (rem j) :=
    fun _ _ hij => (dj hij).mono sdiff_subset sdiff_subset
  have sep : Disjoint (univ.biUnion rem) (R ∪ univ.biUnion J) := by
    refine (disjoint_biUnion_left ..).mpr fun i _ => disjoint_union_right.mpr
      ⟨(away i).mono_left sdiff_subset, (disjoint_biUnion_right ..).mpr fun j _ => ?_⟩
    by_cases hij : i = j
    · subst j; exact disjoint_sdiff_self_left
    · exact (dj hij).mono sdiff_subset (sub j)
  have eqn : univ.biUnion rem ∪ (R ∪ univ.biUnion J) = univ.biUnion A ∪ R := by
    rw [Finset.union_comm R, ← Finset.union_assoc, ← biUnion_union]
    simp only [rem, sdiff_union_of_subset (sub _)]
  obtain ⟨r, hr⟩ := glueBiUnion (A := rem) bank disj univ
  rw [← eqn]
  exact ⟨r.glue passed sep, by rw [size_glue, hr, Nat.add_comm]⟩

end Packing
end Erdos184.Local
