import Submission.EG.Traces

/-! Cyclic words from the orbits of a permutation of the edges. -/

namespace EG

section Orbits

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Enumerate the orbit starting at `x`, including a singleton for a fixed point
(which `Equiv.Perm.toList` represents by the empty list). -/
private def orbitList (p : Equiv.Perm α) (x : α) : List α :=
  if p x = x then [x] else p.toList x

private theorem mem_orbitList (p : Equiv.Perm α) (x y : α) :
    y ∈ orbitList p x ↔ p.SameCycle x y := by
  by_cases hx : p x = x
  · rw [orbitList, if_pos hx, List.mem_singleton]
    exact ⟨fun h => h.symm.sameCycle p, fun h => (h.eq_of_left hx).symm⟩
  · simp [orbitList, hx, Equiv.Perm.mem_toList_iff, Equiv.Perm.mem_support]

private theorem nodup_orbitList (p : Equiv.Perm α) (x : α) : (orbitList p x).Nodup := by
  by_cases hx : p x = x <;> simp [orbitList, hx, Equiv.Perm.nodup_toList]

private theorem orbitList_ne_nil (p : Equiv.Perm α) (x : α) : orbitList p x ≠ [] :=
  List.ne_nil_of_mem ((mem_orbitList p x x).mpr Equiv.Perm.SameCycle.rfl)

/-- Rotation by `k` advances every entry by `k` applications of `p`. -/
private theorem rotate_orbitList (p : Equiv.Perm α) (x : α) (k : ℕ) :
    (orbitList p x).rotate k = (orbitList p x).map (p ^ k) := by
  by_cases hx : p x = x
  · simp [orbitList, hx, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx]
  · rw [orbitList, if_neg hx]
    apply List.ext_getElem (by simp)
    intro i hi hi'
    rw [List.getElem_rotate, List.getElem_map, Equiv.Perm.getElem_toList, Equiv.Perm.getElem_toList,
      Equiv.Perm.length_toList, Equiv.Perm.pow_mod_card_support_cycleOf_self_apply, Nat.add_comm i k,
      pow_add, Equiv.Perm.mul_apply]

/-- Choose one representative per `SameCycle` class. Its orbit lists, concatenated,
contain every element exactly once. -/
private theorem exists_orbit_reps (p : Equiv.Perm α) :
    ∃ R : List α, (R.flatMap (orbitList p)).Nodup ∧
      (R.flatMap (orbitList p)).toFinset = Finset.univ := by
  classical
  let S := Equiv.Perm.SameCycle.setoid p
  let Q := Quotient S
  let C := (Finset.univ : Finset Q).toList
  have mem (q : Q) (y : α) : y ∈ orbitList p q.out ↔ Quotient.mk S y = q := by
    rw [mem_orbitList]
    constructor
    · intro h
      exact (Quotient.sound (s := S) h).symm.trans q.out_eq
    · intro h
      exact Quotient.exact (q.out_eq.trans h.symm)
  have nd : C.Nodup := Finset.nodup_toList _
  refine ⟨C.map Quotient.out, ?_, ?_⟩ <;> rw [List.flatMap_map]
  · apply List.nodup_flatMap.mpr
    refine ⟨fun q _ => nodup_orbitList p q.out, nd.imp ?_⟩
    intro q r hqr y hy hr
    exact hqr (((mem q y).mp hy).symm.trans ((mem r y).mp hr))
  · apply Finset.eq_univ_iff_forall.mpr
    intro y
    exact List.mem_toFinset.mpr <| List.mem_flatMap.mpr
      ⟨Quotient.mk S y, by simp [C], (mem _ y).mpr rfl⟩

end Orbits

private theorem edges_orbitWord {E : Edges} (p : Equiv.Perm E) (s : E → ℕ) (hf : Fits p s)
    (x : E) : cEdges ((orbitList p x).map s) = (orbitList p x).map Subtype.val := by
  rw [cEdges, ← List.map_rotate, rotate_orbitList, pow_one, List.map_map, List.zipWith_map,
    List.zipWith_self]
  exact List.map_congr_left fun i _ => hf i

private theorem desc_orbitWord {E : Edges} (p : Equiv.Perm E) (s : E → ℕ) (x : E) :
    cDesc ((orbitList p x).map s) = (orbitList p x).countP (fun i => decide (s (p (p i)) < s i)) := by
  simp only [cDesc, ← List.map_rotate, rotate_orbitList, List.map_map, List.zip_eq_zipWith,
    List.zipWith_map, List.zipWith_self, List.countP_map, Function.comp_def, pow_two,
    Equiv.Perm.mul_apply]

/-- The source labels along each permutation orbit form a cyclic word. Together these
words use every edge once and record precisely the two-step descents of `p`. -/
theorem perm_words {E : Edges} (p : Equiv.Perm E) (s : E → ℕ) (hf : Fits p s) :
    ∃ L : List (List ℕ), (L.flatMap cEdges).Nodup ∧ (L.flatMap cEdges).toFinset = E ∧
      (L.map cDesc).sum = dCount p s ∧ ∀ l ∈ L, l ≠ [] := by
  classical
  obtain ⟨R, hnodup, hfull⟩ := exists_orbit_reps p
  let L := R.map fun x => (orbitList p x).map s
  have he : L.flatMap cEdges = (R.flatMap (orbitList p)).map Subtype.val := by
    simp only [L, List.flatMap_map, edges_orbitWord p s hf, List.map_flatMap]
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact hnodup.map Subtype.val_injective
  · rw [he]
    ext e
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact i.property
    · intro h
      exact ⟨⟨e, h⟩, List.mem_toFinset.mp (Finset.eq_univ_iff_forall.mp hfull _), rfl⟩
  · let P := fun i : E => s (p (p i)) < s i
    calc
      (L.map cDesc).sum = (R.flatMap (orbitList p)).countP (fun i => decide (P i)) := by
        simp only [L, List.map_map, Function.comp_def, desc_orbitWord, List.countP_flatMap, P]
      _ = dCount p s := by
        simpa only [hfull, P, dCount] using (hnodup.card_eq_countP (P := P)).symm
  · intro l hl
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    simpa only [ne_eq, List.map_eq_nil_iff] using orbitList_ne_nil p x

end EG
