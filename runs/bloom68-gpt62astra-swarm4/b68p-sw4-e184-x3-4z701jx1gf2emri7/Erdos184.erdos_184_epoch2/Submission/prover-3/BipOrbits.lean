import Submission.BipGrid

/-!
# Grid trails from the orbits of a permutation

Use one cyclic index list for each `SameCycle` class. Its rotation by one is its image
under the permutation, and its underlying multiset is exactly the fiber of the class map.
These facts determine both the blue edges and the winding with their multiplicities.
-/

namespace Erdos184.Bip

variable {I A B : Type*}

private theorem rotate_toList [Fintype I] [DecidableEq I] (p : Equiv.Perm I) (x : I) :
    (p.toList x).rotate 1 = (p.toList x).map p := by
  rw [← List.pmap_next_eq_rotate_one _ (p.nodup_toList x)]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_pmap, Equiv.Perm.next_toList_eq_apply, List.getElem_map]

/-- The orbit lists partition all indices, not just the set of their labels. -/
private theorem index_orbits [Fintype I] (p : Equiv.Perm I) (hfix : ∀ i, p i ≠ i) :
    ∃ R : Multiset (List I), (∀ L ∈ R, L ≠ [] ∧ L.rotate 1 = L.map p) ∧
      R.bind (fun L => (L : Multiset I)) = Finset.univ.val := by
  classical
  let C := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : I → C := Quotient.mk _
  let l (c : C) := p.toList c.out
  have hs (i : I) : i ∈ p.support := Equiv.Perm.mem_support.mpr (hfix i)
  have hf (c : C) : (l c : Multiset I) = (Finset.univ.filter (fun i => q i = c)).val := by
    apply (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (p.nodup_toList c.out)) (Finset.nodup _)).2
    intro i
    simp only [Multiset.mem_coe, Equiv.Perm.mem_toList_iff, hs, and_true, Finset.mem_val,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact (Quotient.sound (s := Equiv.Perm.SameCycle.setoid p) h.symm).trans c.out_eq
    · intro h
      exact Quotient.exact (c.out_eq.trans h.symm)
  refine ⟨Finset.univ.val.map l, ?_, ?_⟩
  · intro L hL
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hL
    exact ⟨fun h => Equiv.Perm.toList_eq_nil_iff.mp h (hs c.out), rotate_toList p c.out⟩
  · rw [Multiset.bind_map]
    change (∑ c : C, (l c : Multiset I)) = Finset.univ.val
    simp_rw [hf]
    simpa only [Finset.sum_multiset_singleton] using
      Finset.sum_fiberwise Finset.univ q (fun i => ({i} : Multiset I))

private theorem zip_orbit_map {X Y : Type*} {p : I → I} {L : List I}
    (hr : L.rotate 1 = L.map p) (u : I → X) (f : X → X → Y) :
    List.zipWith f (L.map u) ((L.map u).rotate 1) = L.map (fun i => f (u i) (u (p i))) := by
  simp only [← List.map_rotate, hr, List.map_map, List.zipWith_map, List.zipWith_self,
    Function.comp_apply]

/-- Decompose a fixed-point-free scheduling permutation into nonempty grid trails,
keeping all red and blue edge multiplicities and both coordinates' descent counts. -/
theorem grid_orbits [Fintype I] [LinearOrder A] [LinearOrder B]
    (p : Equiv.Perm I) (a : I → A) (b : I → B) (hfix : ∀ i, p i ≠ i) :
    ∃ F : Multiset (List (A × B)), (∀ L ∈ F, L ≠ []) ∧
      (F.map gridEdges).sum = (Finset.univ.val.map (fun i => (a i, b i))) +
        (Finset.univ.val.map (fun i => (a (p i), b i))) ∧
      (F.map gridWind).sum = ∑ i, (stepCost (a i) (a (p i)) + stepCost (b i) (b (p i))) := by
  obtain ⟨R, hR, hpart⟩ := index_orbits p hfix
  let red (i : I) := (a i, b i)
  let blue (i : I) := (a (p i), b i)
  let cost (i : I) := stepCost (a i) (a (p i)) + stepCost (b i) (b (p i))
  have hblue (L : List I) (hL : L ∈ R) : cyclicGridBlue (L.map red) = L.map blue :=
    zip_orbit_map (hR L hL).2 red (fun x y => (y.1, x.2))
  have hcost (L : List I) (hL : L ∈ R) : gridWind (L.map red) = (L.map cost).sum := by
    simp only [gridWind, loopCost, List.map_map]
    rw [zip_orbit_map (hR L hL).2, zip_orbit_map (hR L hL).2]
    exact List.sum_map_add.symm
  refine ⟨R.map (List.map red), ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp hL
    exact fun he => (hR l hl).1 (List.map_eq_nil_iff.mp he)
  · change (R.map (List.map red)).bind gridEdges = _
    rw [Multiset.bind_map]
    calc
      R.bind (fun L => gridEdges (L.map red)) =
          R.bind (fun L => (L : Multiset I).map red + (L : Multiset I).map blue) := by
        apply Multiset.bind_congr
        intro L hL
        simp only [gridEdges, hblue L hL, Multiset.map_coe]
      _ = _ := by rw [Multiset.bind_add, ← Multiset.map_bind, ← Multiset.map_bind, hpart]
  · rw [Multiset.map_map]
    calc
      _ = (R.map (fun L : List I => ((L : Multiset I).map cost).sum)).sum := by
        apply congrArg Multiset.sum
        apply Multiset.map_congr rfl
        intro L hL
        simpa only [Function.comp_apply, Multiset.map_coe, Multiset.sum_coe] using hcost L hL
      _ = _ := by rw [← Multiset.sum_bind, ← Multiset.map_bind, hpart]; rfl

end Erdos184.Bip
