import Submission.UniversalSubdivision

/-!
# Selected edges of a private path

This is the finite combinatorial core of the slack argument.  It is independent
of any extremal claim or balance theorem.  If a path has a missing position,
every edge whose two endpoints are selected injects into a selected interior
position.  The injection points away from the missing position on both sides.
-/

open Finset
open scoped Classical

namespace E571UniversalSubdivisionPath

/-- The position of a private interior vertex on a path with `d` interiors. -/
def interiorPos {d : ℕ} (j : Fin d) : Fin (d+2) := ⟨j.val+1, by have := j.isLt; omega⟩

/-- The interior positions belonging to a set of selected path positions. -/
noncomputable def selectedInterior (d : ℕ) (S : Finset (Fin (d+2))) : Finset (Fin d) :=
  univ.filter fun j => interiorPos j ∈ S

/-- Segments whose two endpoints are both selected. -/
noncomputable def selectedSegments (d : ℕ) (S : Finset (Fin (d+2))) : Finset (Fin (d+1)) :=
  univ.filter fun i => Fin.castSucc i ∈ S ∧ Fin.succ i ∈ S

@[simp] theorem mem_selectedInterior {d : ℕ} (S : Finset (Fin (d+2))) (j : Fin d) :
    j ∈ selectedInterior d S ↔ interiorPos j ∈ S := by simp [selectedInterior]

@[simp] theorem mem_selectedSegments {d : ℕ} (S : Finset (Fin (d+2))) (i : Fin (d+1)) :
    i ∈ selectedSegments d S ↔ Fin.castSucc i ∈ S ∧ Fin.succ i ∈ S := by
  simp [selectedSegments]

/-- If any position is missing, the number of induced path edges is at most
the number of selected private interiors.  This includes missing endpoints,
missing interiors, and the unsubdivided path (`d=0`). -/
theorem selectedSegments_card_le_of_missing (d : ℕ) (S : Finset (Fin (d+2)))
    (m : Fin (d+2)) (hm : m ∉ S) :
    (selectedSegments d S).card ≤ (selectedInterior d S).card := by
  let B := selectedSegments d S
  let T := selectedInterior d S
  have sep (i : ↥B) : i.val.val ≠ m.val ∧ i.val.val+1 ≠ m.val := by
    have hi : Fin.castSucc i.val ∈ S ∧ Fin.succ i.val ∈ S :=
      (mem_selectedSegments S i.val).mp i.property
    constructor
    · intro h
      apply hm
      have he : Fin.castSucc i.val = m := Fin.ext h
      simpa only [he] using hi.1
    · intro h
      apply hm
      have he : Fin.succ i.val = m := Fin.ext h
      simpa only [he] using hi.2
  let f : ↥B → ↥T := fun i => by
    have hs := sep i
    have hi : Fin.castSucc i.val ∈ S ∧ Fin.succ i.val ∈ S :=
      (mem_selectedSegments S i.val).mp i.property
    by_cases h : i.val.val < m.val
    · let j : Fin d := ⟨i.val.val, by have := i.val.isLt; have := m.isLt; omega⟩
      refine ⟨j, ?_⟩
      apply (mem_selectedInterior S j).mpr
      have he : interiorPos j = Fin.succ i.val := Fin.ext rfl
      simpa only [he] using hi.2
    · let j : Fin d := ⟨i.val.val-1, by have := i.val.isLt; have := m.isLt; omega⟩
      refine ⟨j, ?_⟩
      apply (mem_selectedInterior S j).mpr
      have he : interiorPos j = Fin.castSucc i.val := by
        apply Fin.ext
        simp only [interiorPos, Fin.val_mk, Fin.val_castSucc, j]
        omega
      simpa only [he] using hi.1
  have fval (i : ↥B) : (f i).val.val =
      if i.val.val < m.val then i.val.val else i.val.val-1 := by
    dsimp only [f]
    split_ifs <;> rfl
  have hinj : Function.Injective f := by
    intro i j hij
    have hs1 := sep i
    have hs2 := sep j
    have hh := congrArg (fun x : ↥T => x.val.val) hij
    rw [fval, fval] at hh
    apply Subtype.ext
    apply Fin.ext
    split_ifs at hh <;> omega
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, B, T] using hc

/-- The same bound whenever the selection is not the full path. -/
theorem selectedSegments_card_le_of_ne_univ (d : ℕ) (S : Finset (Fin (d+2)))
    (hS : S ≠ univ) : (selectedSegments d S).card ≤ (selectedInterior d S).card := by
  have h : ∃ m : Fin (d+2), m ∉ S := by
    by_contra hn
    apply hS
    ext m
    simp only [mem_univ, iff_true]
    by_contra hm
    exact hn ⟨m,hm⟩
  obtain ⟨m,hm⟩ := h
  exact selectedSegments_card_le_of_missing d S m hm

@[simp] theorem selectedInterior_univ (d : ℕ) :
    selectedInterior d univ = univ := by simp [selectedInterior]

@[simp] theorem selectedSegments_univ (d : ℕ) :
    selectedSegments d univ = univ := by simp [selectedSegments]

/-- Exact integral path contribution: it is `-a` only for the full path,
and nonnegative otherwise.  This is the key local inequality in Section 6. -/
theorem path_slack_lower (a b d : ℕ) (S : Finset (Fin (d+2))) :
    (if S = univ then -(a : ℤ) else 0) ≤
      ((a + (d+1)*b : ℕ) : ℤ) * (selectedInterior d S).card -
        ((a + d*b : ℕ) : ℤ) * (selectedSegments d S).card := by
  classical
  by_cases h : S = univ
  · subst S
    simp only [if_pos rfl, selectedInterior_univ, selectedSegments_univ,
      card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring_nf
    exact le_refl _
  · have hle := selectedSegments_card_le_of_ne_univ d S h
    have hleZ : ((selectedSegments d S).card : ℤ) ≤ (selectedInterior d S).card := by
      exact_mod_cast hle
    have hT : (0 : ℤ) ≤ (selectedInterior d S).card := by positivity
    have hb : (0 : ℤ) ≤ b := by positivity
    have ha : (0 : ℤ) ≤ a := by positivity
    have hd : (0 : ℤ) ≤ d := by positivity
    simp only [if_neg h, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    calc
      0 ≤ ((a : ℤ) + (d : ℤ)*b) *
          ((selectedInterior d S).card - (selectedSegments d S).card : ℤ) +
          (b : ℤ) * (selectedInterior d S).card := by
        apply add_nonneg
        · exact mul_nonneg (by positivity) (sub_nonneg.mpr hleZ)
        · exact mul_nonneg hb hT
      _ = _ := by ring

end E571UniversalSubdivisionPath
