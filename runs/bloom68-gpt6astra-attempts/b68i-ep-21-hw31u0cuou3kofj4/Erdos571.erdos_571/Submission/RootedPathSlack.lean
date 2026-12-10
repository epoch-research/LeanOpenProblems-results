import Submission.RootedGraphCore

/-! # The integral edge-path slack estimate

A nonempty selection on a path meets at least one more edge than its number of
selected interior vertices. The proof uses the edge after the last selected
interior, in addition to all the predecessor edges. -/

open scoped BigOperators
namespace RootedGraph

noncomputable def pathInteriors (k : ℕ) (X : Fin (k + 1) → Prop) : Finset (Fin (k - 1)) := by
  classical
  exact Finset.univ.filter (fun j => X (AnchoredGraph.interiorIndex j))
noncomputable def pathIncidences (k : ℕ) (X : Fin (k + 1) → Prop) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => X i.castSucc ∨ X i.succ)

theorem pathInteriors_le (k : ℕ) (X : Fin (k + 1) → Prop) :
    (pathInteriors k X).card ≤ k - 1 := by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)

/-- The extra edge beyond the selected interiors, including the endpoint-only cases. -/
theorem path_incident_bound {k : ℕ} (hk : 0 < k) (X : Fin (k + 1) → Prop)
    (hX : X 0 ∨ X (Fin.last k) ∨ (pathInteriors k X).Nonempty) :
    (pathInteriors k X).card + 1 ≤ (pathIncidences k X).card := by
  classical
  let H := pathInteriors k X
  let P := pathIncidences k X
  let pred : Fin (k - 1) → Fin k := fun j => ⟨j.val, by have := j.isLt; omega⟩
  have hinj : Function.Injective pred := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun z : Fin k => z.val) h
  have hsub : H.image pred ⊆ P := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hj' : X (AnchoredGraph.interiorIndex j) := (Finset.mem_filter.mp hj).2
    have he : (pred j).succ = AnchoredGraph.interiorIndex j := rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (he ▸ hj')⟩
  suffices ∃ i ∈ P, i ∉ H.image pred by
    obtain ⟨i, hi, hni⟩ := this
    have hc := Finset.card_le_card (Finset.insert_subset hi hsub)
    simpa [Finset.card_insert_of_notMem hni, Finset.card_image_of_injective _ hinj, H, P,
      Nat.add_comm] using hc
  by_cases hH : H.Nonempty
  · let j := H.max' hH
    have hj : j ∈ H := Finset.max'_mem H hH
    let i : Fin k := ⟨j.val + 1, by have := j.isLt; omega⟩
    refine ⟨i, ?_, ?_⟩
    · have hj' : X (AnchoredGraph.interiorIndex j) := (Finset.mem_filter.mp hj).2
      have he : i.castSucc = AnchoredGraph.interiorIndex j := rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (he ▸ hj')⟩
    · rintro hi
      obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hi
      have hle : l ≤ j := Finset.le_max' H l hl
      have he' := congrArg Fin.val he
      dsimp [pred, i] at he'
      have : l.val ≤ j.val := hle
      omega
  · have hH0 : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
    have hX' : X 0 ∨ X (Fin.last k) := by
      rcases hX with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hH h).elim
    rcases hX' with h | h
    · refine ⟨⟨0, hk⟩, ?_, by simp [hH0]⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩
    · refine ⟨⟨k - 1, by omega⟩, ?_, by simp [hH0]⟩
      have he : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := by apply Fin.ext; simp; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (he ▸ h)⟩

/-- Integer form of the local slack calculation; no division and no nonempty
old-selection hypothesis. The parameters `a,b` are arbitrary nonnegative counts. -/
theorem path_slack (a b : ℕ) {k : ℕ} (hk : 0 < k) (X : Fin (k + 1) → Prop) [DecidablePred X] :
    (a + k * b : ℤ) * (pathInteriors k X).card +
        (if X 0 ∨ X (Fin.last k) then (a : ℤ) else 0) ≤
      (a + (k - 1) * b : ℤ) * (pathIncidences k X).card := by
  classical
  have hkcast : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  have hkm : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
  have hcap := pathInteriors_le k X
  have hcap' : ((pathInteriors k X).card : ℤ) ≤ (k : ℤ) - 1 := by omega
  by_cases hx : X 0 ∨ X (Fin.last k)
  · rw [if_pos hx]
    have h := path_incident_bound hk X (by tauto)
    have h' : ((pathInteriors k X).card : ℤ) + 1 ≤ (pathIncidences k X).card := by omega
    have ha : 0 ≤ (a + ((k : ℤ) - 1) * b : ℤ) := by positivity
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ b by positivity)
      (sub_nonneg.mpr hcap'), mul_nonneg ha (sub_nonneg.mpr h')]
  · rw [if_neg hx]
    by_cases hH : (pathInteriors k X).Nonempty
    · have h := path_incident_bound hk X (Or.inr (Or.inr hH))
      have h' : ((pathInteriors k X).card : ℤ) + 1 ≤ (pathIncidences k X).card := by omega
      have ha : 0 ≤ (a + ((k : ℤ) - 1) * b : ℤ) := by positivity
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ b by positivity)
        (sub_nonneg.mpr hcap'), mul_nonneg ha (sub_nonneg.mpr h')]
    · have he : (pathInteriors k X).card = 0 := Finset.card_eq_zero.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hH)
      rw [he]
      simp only [Int.natCast_zero, mul_zero, zero_add]
      have : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
      positivity

end RootedGraph
