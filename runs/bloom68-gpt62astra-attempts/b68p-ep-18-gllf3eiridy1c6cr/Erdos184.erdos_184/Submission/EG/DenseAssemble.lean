import Submission.EG.Interface

/-! Accounting for the edge partition when lifting a dense-node reduction. -/
namespace EG.Dense
open Finset

/-- The induced parts and the crossing edges partition an edge set on `V`. -/
theorem trisection {V : Vs} {R : Ed} (onR : On V R) (Q : Vs) :
    let O := inside R (V \ Q)
    let H := cross R Q (V \ Q)
    let I := inside R Q
    O ∪ H ∪ I = R ∧ Disjoint O H ∧ Disjoint O I ∧ Disjoint H I := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · ext e; induction e using Sym2.inductionOn with | _ x y =>
    simp only [mem_union, adj_inside, adj_cross, mem_sdiff]
    specialize onR x y
    tauto
  all_goals
    refine disjoint_left.mpr ?_
    intro e; induction e using Sym2.inductionOn with | _ x y =>
    simp only [adj_inside, adj_cross, mem_sdiff]
    tauto

/-- Put together the lift, the internal cover and the two types of leftover singles.
The lifting consumes `used` only out of `I`; it never touches a transferred star. -/
theorem assemble {O H I R single taken keep used : Ed} {a b q : ℕ}
    (hpart : O ∪ H ∪ I = R) (hOH : Disjoint O H) (hOI : Disjoint O I) (hHI : Disjoint H I)
    (hs : single ⊆ H) (ht : taken ⊆ H) (hst : Disjoint single taken)
    (hk : keep ⊆ H \ (single ∪ taken)) (hu : used ⊆ I)
    (outer : Covers ((O ∪ keep) ∪ used) a) (inner : Covers ((I ∪ taken) \ used) b)
    (cs : single.card ≤ q) (ck : ((H \ (single ∪ taken)) \ keep).card ≤ q) :
    Covers R ((a+b)+(q+q)) := by
  have C := outer.union inner (by
    refine disjoint_left.mpr ?_
    intro e he he'
    have oh : e ∈ O → e ∈ H → False := fun ha hb => disjoint_left.mp hOH ha hb
    have oi : e ∈ O → e ∈ I → False := fun ha hb => disjoint_left.mp hOI ha hb
    have hi : e ∈ H → e ∈ I → False := fun ha hb => disjoint_left.mp hHI ha hb
    have hh : e ∈ keep → e ∈ H \ (single ∪ taken) := @hk e
    have th : e ∈ taken → e ∈ H := @ht e
    simp only [mem_union,mem_sdiff] at *
    grind only [])
  have D := ((covers_singles single).mono cs).union ((covers_singles _).mono ck) (by
    refine disjoint_left.mpr ?_
    intro e; simp only [mem_sdiff,mem_union]; tauto)
  have CD := C.union D (by
    refine disjoint_left.mpr ?_
    intro e he he'
    have oh : e ∈ O → e ∈ H → False := fun ha hb => disjoint_left.mp hOH ha hb
    have hi : e ∈ H → e ∈ I → False := fun ha hb => disjoint_left.mp hHI ha hb
    have st : e ∈ single → e ∈ taken → False := fun ha hb => disjoint_left.mp hst ha hb
    have hh : e ∈ keep → e ∈ H \ (single ∪ taken) := @hk e
    have sh : e ∈ single → e ∈ H := @hs e
    have ui : e ∈ used → e ∈ I := @hu e
    simp only [mem_union,mem_sdiff] at *
    grind only [])
  convert CD using 1
  rw [← hpart]; ext e
  have hh : e ∈ keep → e ∈ H \ (single ∪ taken) := @hk e
  have sh : e ∈ single → e ∈ H := @hs e
  have th : e ∈ taken → e ∈ H := @ht e
  have ui : e ∈ used → e ∈ I := @hu e
  simp only [mem_union,mem_sdiff] at *
  grind only []

end EG.Dense
