import Submission.Shifting
import Submission.MatchingBasics

/-!
# Set/finset conversion and reduction to shifted families

This module connects the matching-preserving shifting theorem to the set families
used in the specification. It does not assert the unresolved extremal bound.
-/

namespace EMCBasics

variable {n r k B : ℕ}

/-- Regard a finset family as a set family. -/
def setFamily (F : Finset (Finset (Fin n))) : Set (Set (Fin n)) :=
  (fun e : Finset (Fin n) ↦ (e : Set (Fin n))) '' (F : Set (Finset (Fin n)))

/-- Regard a set family on a finite vertex set as a finset family. -/
noncomputable def finsetFamily (H : Set (Set (Fin n))) : Finset (Finset (Fin n)) := by
  classical
  exact H.toFinset.image (fun e ↦ e.toFinset)

@[simp] theorem ncard_setFamily (F : Finset (Finset (Fin n))) :
    (setFamily F).ncard = F.card := by
  rw [setFamily, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

@[simp] theorem card_finsetFamily (H : Set (Set (Fin n))) :
    (finsetFamily H).card = H.ncard := by
  classical
  rw [finsetFamily, Finset.card_image_of_injective _
    (fun s t h ↦ Set.toFinset_inj.mp h), ← Set.ncard_eq_toFinset_card']

@[simp] theorem mem_finsetFamily (H : Set (Set (Fin n))) (e : Finset (Fin n)) :
    e ∈ finsetFamily H ↔ (e : Set (Fin n)) ∈ H := by
  classical
  simp only [finsetFamily, Finset.mem_image, Set.mem_toFinset]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa only [Set.coe_toFinset] using ha
  · intro he
    exact ⟨(e : Set (Fin n)), he, by simp⟩

@[simp] theorem setFamily_finsetFamily (H : Set (Set (Fin n))) :
    setFamily (finsetFamily H) = H := by
  classical
  ext e
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mem_finsetFamily H a).mp ha
  · intro he
    exact ⟨e.toFinset, (mem_finsetFamily H e.toFinset).mpr
      (by simpa only [Set.coe_toFinset] using he), Set.coe_toFinset e⟩

@[simp] theorem finsetFamily_setFamily (F : Finset (Finset (Fin n))) :
    finsetFamily (setFamily F) = F := by
  classical
  ext e
  rw [mem_finsetFamily]
  constructor
  · rintro ⟨a, ha, he⟩
    exact Finset.coe_injective he ▸ ha
  · intro he
    exact ⟨e, he, rfl⟩

/-- Uniformity is unchanged by the representation conversion. -/
theorem setFamily_uniform_iff (F : Finset (Finset (Fin n))) :
    (∀ e ∈ setFamily F, e.ncard = r) ↔ (∀ e ∈ F, e.card = r) := by
  constructor
  · intro hu e he
    simpa using hu (e : Set (Fin n)) ⟨e, he, rfl⟩
  · rintro hu e ⟨a, ha, rfl⟩
    simpa using hu a ha

/-- Converting both edges and families preserves existence of a matching. -/
theorem hasMatching_iff_setFamily (F : Finset (Finset (Fin n))) :
    HasMatching F k ↔
      ∃ M ⊆ setFamily F, M.ncard = k ∧ M.PairwiseDisjoint id := by
  classical
  constructor
  · rintro ⟨M, hM, hc, hd⟩
    refine ⟨setFamily M, ?_, by simpa using hc, ?_⟩
    · rintro e ⟨a, ha, rfl⟩
      exact ⟨a, hM ha, rfl⟩
    · rintro e ⟨a, ha, rfl⟩ f ⟨b, hb, rfl⟩ hne
      exact Finset.disjoint_coe.mpr (hd ha hb (fun h ↦ hne (congrArg SetLike.coe h)))
  · rintro ⟨M, hM, hc, hd⟩
    refine ⟨finsetFamily M, ?_, by simpa using hc, ?_⟩
    · intro e he
      simp only [finsetFamily, Finset.mem_image, Set.mem_toFinset] at he
      obtain ⟨a, ha, rfl⟩ := he
      obtain ⟨b, hb, rfl⟩ := hM ha
      simpa using hb
    · intro e he f hf hne
      simp only [finsetFamily, Finset.mem_coe, Finset.mem_image, Set.mem_toFinset] at he hf
      obtain ⟨a, ha, rfl⟩ := he
      obtain ⟨b, hb, rfl⟩ := hf
      exact Set.disjoint_toFinset.mpr (hd ha hb (fun h ↦ hne (Set.toFinset_inj.mpr h)))

/-- An extremal upper bound for arbitrary uniform set families is equivalent to
that upper bound for shifted finset families. -/
theorem uniform_bound_iff_shifted_bound :
    (∀ H : Set (Set (Fin n)), (∀ e ∈ H, e.ncard = r) →
      (¬ ∃ M ⊆ H, M.ncard = k ∧ M.PairwiseDisjoint id) → H.ncard ≤ B) ↔
    (∀ F : Finset (Finset (Fin n)), (∀ e ∈ F, e.card = r) →
      ¬ HasMatching F k → IsShifted F → F.card ≤ B) := by
  constructor
  · intro h F hu hm _
    have hb := h (setFamily F) ((setFamily_uniform_iff F).mpr hu)
      (fun hmatch ↦ hm ((hasMatching_iff_setFamily F).mpr hmatch))
    simpa using hb
  · intro h H hu hm
    let F := finsetFamily H
    have huF : ∀ e ∈ F, e.card = r := by
      apply (setFamily_uniform_iff F).mp
      simpa only [F, setFamily_finsetFamily] using hu
    have hmF : ¬ HasMatching F k := by
      intro hmatch
      apply hm
      simpa only [F, setFamily_finsetFamily] using
        (hasMatching_iff_setFamily F).mp hmatch
    obtain ⟨G, hcard, huG, hmG, hsG⟩ := exists_shifted_family F huF hmF
    have hb := h G huG hmG hsG
    simpa only [hcard, F, card_finsetFamily] using hb

end EMCBasics
