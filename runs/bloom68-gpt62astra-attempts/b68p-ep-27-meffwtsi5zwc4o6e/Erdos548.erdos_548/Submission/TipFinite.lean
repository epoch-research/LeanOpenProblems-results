import Submission.TipCore

namespace Erdos548.Tip
open SimpleGraph Finset

/-- The mass identity makes each individual list nodup. Together with the fixed
number of lists at each vertex this gives finiteness of the set of records. -/
instance finite_rec {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph V)
    [DecidableRel T.Adj] (G : SimpleGraph W) : Finite (Rec T G) := by
  classical
  let L := {l : List W // l.Nodup}
  have hall (a : Rec T G) : (∑ v, ({a.f v} + ((a.blocks v).flatten : Multiset W))).Nodup ∧
      a.free.Nodup ∧ a.tail.Nodup := by
    have h := (univ : Finset W).nodup
    rw [← a.mass] at h
    obtain ⟨h, ht, _⟩ := Multiset.nodup_add.mp h
    exact ⟨(Multiset.nodup_add.mp h).1, (Multiset.nodup_add.mp h).2.1, ht⟩
  have hslot (a : Rec T G) (v : V) : ∀ l ∈ a.blocks v, l.Nodup := by
    have hp := Multiset.nodup_of_le (Finset.single_le_sum_of_canonicallyOrdered
      (f := fun v => ({a.f v} + ((a.blocks v).flatten : Multiset W))) (mem_univ v)) (hall a).1
    exact (List.nodup_flatten.mp (Multiset.nodup_add.mp hp).2.1).1
  let slot (a : Rec T G) (v : V) (i : Fin (T.degree v - 1)) : L :=
    ⟨(a.blocks v).get (i.cast (a.lens v).symm), hslot a v _ (List.get_mem ..)⟩
  let view (a : Rec T G) : (V → W) × ((v : V) → Fin (T.degree v - 1) → L) × L × L :=
    (a.f, slot a, ⟨a.free, (hall a).2.1⟩, ⟨a.tail, (hall a).2.2⟩)
  apply Finite.of_injective view
  intro a b he
  refine Rec.ext (Copy.ext (congrFun (congrArg Prod.fst he))) ?_
    (congrArg (fun p => p.2.2.1.val) he) (congrArg (fun p => p.2.2.2.val) he)
  funext v
  apply List.ext_getElem ((a.lens v).trans (b.lens v).symm)
  intro i hi _
  exact congrArg (fun p => (p.2.1 v ⟨i, (a.lens v) ▸ hi⟩).val) he

end Erdos548.Tip
