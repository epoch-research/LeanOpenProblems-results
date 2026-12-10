import Submission.Construction.Anchored

/-!
# A division-free incidence inequality on a finite path

Every nonempty selected set meets at least one more path edge than its number of selected
internal vertices. This yields the weighted local inequality used to preserve rooted balance.
-/

open SimpleGraph

namespace Erdos571Proof

open Classical

/-- Selected internal positions of a path with `k` internal vertices. -/
noncomputable def pathSelectedInternal (k : ℕ) (P : Fin (k + 2) → Prop) : Finset (Fin k) :=
  Finset.univ.filter fun j => P ⟨j.val + 1, by omega⟩

/-- Segment positions incident with a selected vertex. -/
noncomputable def pathIncidentSegments (k : ℕ) (P : Fin (k + 2) → Prop) :
    Finset (Fin (k + 1)) := Finset.univ.filter fun i => P i.castSucc ∨ P i.succ

/-- Each selected internal position supplies its preceding incident segment. -/
theorem pathInternal_preceding_subset (k : ℕ) (P : Fin (k + 2) → Prop) :
    (pathSelectedInternal k P).image Fin.castSucc ⊆ pathIncidentSegments k P := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, Or.inr ?_⟩
  exact (Finset.mem_filter.mp hj).2

/-- A selected vertex always meets a segment (the paths have positive length). -/
theorem pathIncidentSegments_nonempty (k : ℕ) (P : Fin (k + 2) → Prop)
    (hP : ∃ i, P i) : (pathIncidentSegments k P).Nonempty := by
  obtain ⟨i, hi⟩ := hP
  by_cases h₀ : i.val = 0
  · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩⟩
    have : (0 : Fin (k + 1)).castSucc = i := Fin.ext (by simpa using h₀.symm)
    rwa [this]
  · let j : Fin (k + 1) := ⟨i.val - 1, by omega⟩
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩⟩
    have : j.succ = i := Fin.ext (by dsimp [j]; omega)
    rwa [this]

/-- A nonempty selection meets at least one more segment than its number of internal vertices. -/
theorem path_incident_ge_internal_add_one (k : ℕ) (P : Fin (k + 2) → Prop)
    (hP : ∃ i, P i) :
    (pathSelectedInternal k P).card + 1 ≤ (pathIncidentSegments k P).card := by
  by_cases hW : (pathSelectedInternal k P).Nonempty
  · let j := (pathSelectedInternal k P).max' hW
    have hj : j ∈ pathSelectedInternal k P := Finset.max'_mem _ _
    have hseg : j.succ ∈ pathIncidentSegments k P := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hj).2⟩
    have hnot : j.succ ∉ (pathSelectedInternal k P).image Fin.castSucc := by
      intro h
      obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp h
      have hle : l ≤ j := Finset.le_max' _ _ hl
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      have : l.val ≤ j.val := hle
      omega
    have hsub := Finset.insert_subset_iff.mpr
      ⟨hseg, pathInternal_preceding_subset k P⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Fin.castSucc_injective k)] at hcard
  · have hzero : (pathSelectedInternal k P).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hW)
    rw [hzero]
    exact (Finset.card_pos.mpr (pathIncidentSegments_nonempty k P hP))

/-- The local division-free balance inequality. The endpoint term is one when the old
edge is incident with the selected old vertices, and zero otherwise. -/
theorem path_weighted_incidence (a b k : ℕ) (P : Fin (k + 2) → Prop) :
    (a + k * b) * (pathIncidentSegments k P).card ≥
      (a + (k + 1) * b) * (pathSelectedInternal k P).card +
        a * (if P 0 ∨ P (Fin.last (k + 1)) then 1 else 0) := by
  have hle : (pathSelectedInternal k P).card ≤ k := by
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  by_cases hend : P 0 ∨ P (Fin.last (k + 1))
  · rw [if_pos hend, Nat.mul_one]
    have hP : ∃ i, P i := hend.elim (fun h => ⟨0, h⟩) (fun h => ⟨_, h⟩)
    have hh := Nat.mul_le_mul_left (a + k * b)
      (path_incident_ge_internal_add_one k P hP)
    have hk := Nat.mul_le_mul_left b hle
    nlinarith
  · simp only [if_neg hend, Nat.mul_zero, Nat.add_zero]
    by_cases hW : (pathSelectedInternal k P).Nonempty
    · obtain ⟨j, hj⟩ := hW
      have hP : ∃ i, P i := ⟨_, (Finset.mem_filter.mp hj).2⟩
      have hh := Nat.mul_le_mul_left (a + k * b)
        (path_incident_ge_internal_add_one k P hP)
      have hk := Nat.mul_le_mul_left b hle
      nlinarith
    · have hz : (pathSelectedInternal k P).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hW)
      simp [hz]

end Erdos571Proof
