import Submission.ClustersDefs
import Submission.PathFamilyChains
import Submission.PathFamilySlots

/-! A bounded-endpoint partition into nested simple paths. -/
namespace EG
open Finset Relation

private theorem PF.Routing.family {E : ES} {S : VS} (D : PF.Routing E S) :
    ∃ P : Finset (List ℕ), Part P pe E ∧ PathsOn P S ∧ P.card ≤ 4 * S.card := by
  classical
  choose l hc hsink hreach using D.trace_exists
  let p (i : E) := D.vertices i (l i)
  let z (i : E) := (i :: l i).getLast (by simp)
  let A := PF.sources D.turn
  let P := A.image p
  have edges (i : E) (a : Edge) : a ∈ pe (p i) ↔ ∃ j : E, ReflTransGen D.turn i j ∧ j.val = a := by
    change a ∈ (pel (D.vertices i (l i))).toFinset ↔ _
    rw [D.pel_vertices (hc i)]
    simp only [List.mem_toFinset, List.mem_map, hreach]
  have hz (i : E) : ReflTransGen D.turn i (z i) := (hreach i _).mp (List.getLast_mem _)
  have zi : (A : Set E).InjOn z := by
    intro i hi j hj heq
    exact D.source_unique hi hj (hz i) (heq ▸ hz j)
  have hlast (i : E) : (p i).getLast! = D.dst (z i) := D.end_vertices i (l i)
  refine ⟨P, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- A shared edge would have two sources.
    intro a ha b hb hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨u, hui, hu⟩ := (edges i e).mp he
    obtain ⟨v, hvj, hv⟩ := (edges j e).mp he'
    have heq : u = v := Subtype.ext (hu.trans hv.symm)
    exact hne (congrArg p (D.source_unique hi hj hui (heq ▸ hvj)))
  · ext e
    constructor
    · intro he
      obtain ⟨q, hq, heq⟩ := mem_biUnion.mp he
      obtain ⟨i, _, rfl⟩ := mem_image.mp hq
      obtain ⟨j, _, rfl⟩ := (edges i e).mp heq
      exact j.property
    · intro he
      obtain ⟨i, hi, hr⟩ := D.exists_source ⟨e, he⟩
      exact mem_biUnion.mpr ⟨p i, mem_image_of_mem p hi, (edges i e).mpr ⟨_, hr, rfl⟩⟩
  · intro q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    exact ⟨D.path_vertices (hc i), fun x hx => D.mem_vertices hx⟩
  · -- Charge each end either to its source edge or to its sink edge.
    intro x
    let H := A.filter (fun i => D.src i = x)
    let T := A.filter (fun i => D.dst (z i) = x)
    have sub : P.filter (fun q => x = q.head! ∨ x = q.getLast!) ⊆ (H ∪ T).image p := by
      intro q hq
      obtain ⟨hq, hend⟩ := mem_filter.mp hq
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
      apply mem_image_of_mem
      apply mem_union.mpr
      rcases hend with hh | ht
      · exact Or.inl (mem_filter.mpr ⟨hi, hh.symm⟩)
      · exact Or.inr (mem_filter.mpr ⟨hi, (hlast i).symm.trans ht.symm⟩)
    have ht : T.card ≤ 4 := by
      apply le_trans _ (D.end_bound x)
      refine card_le_card_of_injOn z ?_ ?_
      · intro i hi
        exact mem_filter.mpr ⟨hsink i, (mem_filter.mp hi).2⟩
      · exact zi.mono (Finset.filter_subset _ _)
    calc
      _ ≤ ((H ∪ T).image p).card := Finset.card_le_card sub
      _ ≤ (H ∪ T).card := card_image_le
      _ ≤ H.card + T.card := card_union_le _ _
      _ ≤ 8 := Nat.add_le_add (D.start_bound x) ht
  · calc
      P.card ≤ A.card := card_image_le
      _ = ∑ x ∈ S, (A.filter (fun i => D.src i = x)).card :=
        card_eq_sum_card_fiberwise (fun i _ => D.src_mem i)
      _ ≤ ∑ _x ∈ S, 4 := sum_le_sum (fun x _ => D.start_bound x)
      _ = 4 * S.card := by simp [Nat.mul_comm]

/-- Every edge set on `S` is partitioned into simple paths, with at most eight
paths ending at any vertex and at most `10 * S.card` paths in total. -/
theorem pathFamily {E : ES} {S : VS} (h : On E S) :
    ∃ P : Finset (List ℕ), Part P pe E ∧ PathsOn P S ∧ P.card ≤ 10 * S.card := by
  obtain ⟨D⟩ := PF.routing h
  obtain ⟨P, hp, hP, hc⟩ := D.family
  exact ⟨P, hp, hP, by omega⟩

end EG
