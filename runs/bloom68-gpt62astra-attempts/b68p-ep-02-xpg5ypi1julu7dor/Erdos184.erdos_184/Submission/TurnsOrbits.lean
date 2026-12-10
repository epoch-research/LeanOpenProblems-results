import Submission.Core

/-! Decompose a fixed-point-free permutation into cyclic lists that exhaust its domain. -/
namespace EG.Turns
open Finset
open scoped Classical

private theorem orbit_rotate {X : Type*} [Fintype X] [DecidableEq X] (p : Equiv.Perm X) (x : X) :
    (p.toList x).rotate 1 = (p.toList x).map p := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  have h : i < (p.toList x).length := by simpa using hi
  rw [List.getElem_map, List.getElem_rotate, ← List.next_getElem _ (p.nodup_toList x) i h,
    p.next_toList_eq_apply]

/-- Orbit lists in forward order. `flatten` is a repetition-free listing of the whole type. -/
theorem orbit_lists {X : Type*} [Fintype X] (p : Equiv.Perm X) (move : ∀ x, p x ≠ x) :
    ∃ L : List (List X), L.flatten.Nodup ∧ (∀ x, x ∈ L.flatten) ∧
      ∀ l ∈ L, l ≠ [] ∧ l.rotate 1 = l.map p := by
  classical
  have hx (x) : x ∈ p.support := Equiv.Perm.mem_support.mpr (move x)
  have mem (x y) : y ∈ p.toList x ↔ p.SameCycle x y := by
    simp only [Equiv.Perm.mem_toList_iff, hx, and_true]
  have aux (S : Finset X) (closed : ∀ x ∈ S, ∀ y, p.SameCycle x y → y ∈ S) :
      ∃ L : List (List X), L.flatten.Nodup ∧ (∀ x, x ∈ L.flatten ↔ x ∈ S) ∧
        ∀ l ∈ L, l ≠ [] ∧ l.rotate 1 = l.map p := by
    induction S using Finset.strongInductionOn with | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | ⟨x,hxS⟩
      · exact ⟨[], by simp, by simp, by simp⟩
      let l := p.toList x
      have hl : x ∈ l := (mem x x).mpr (Equiv.Perm.SameCycle.refl p x)
      have sub : l.toFinset ⊆ S := fun y hy => closed x hxS y ((mem x y).mp (List.mem_toFinset.mp hy))
      obtain ⟨L,hn,hL,hcy⟩ := ih (S \ l.toFinset)
        (sdiff_ssubset sub ⟨x,List.mem_toFinset.mpr hl⟩) (by
          intro a ha b hab
          obtain ⟨haS, hnot⟩ := mem_sdiff.mp ha
          refine mem_sdiff.mpr ⟨closed a haS b hab, fun hb => hnot ?_⟩
          exact List.mem_toFinset.mpr ((mem x a).mpr (((mem x b).mp (List.mem_toFinset.mp hb)).trans hab.symm)))
      refine ⟨l::L, (p.nodup_toList x).append hn ?_, ?_, ?_⟩
      · intro a ha hb
        exact (mem_sdiff.mp ((hL a).mp hb)).2 (List.mem_toFinset.mpr ha)
      · intro y
        simp only [List.flatten_cons, List.mem_append, hL, mem_sdiff, List.mem_toFinset]
        have : y ∈ l → y ∈ S := fun h => sub (List.mem_toFinset.mpr h)
        tauto
      · intro l' hl'
        rcases List.mem_cons.mp hl' with rfl | h
        · exact ⟨List.ne_nil_of_mem hl, orbit_rotate p x⟩
        · exact hcy l' h
  obtain ⟨L,hn,hm,hcy⟩ := aux univ (by simp)
  exact ⟨L,hn,fun x => (hm x).mpr (mem_univ _),hcy⟩

end EG.Turns
