import Submission.MatchingBasics

/-!
# Uniform families with no two-edge matching

Positive-uniform families with no two-edge matching are intersecting. Converting their
edges to finsets lets us apply `Finset.erdos_ko_rado`; Pascal's identity gives the bound
in the subtraction form used for the cover construction.
-/

namespace EMCBasics

variable {n r : ℕ}

/-- With positive edge size, excluding a two-edge matching makes the family intersecting. -/
theorem uniform_family_intersecting_of_no_two_matching (H : Set (Set (Fin n)))
    (hr : 0 < r) (huniform : ∀ e ∈ H, e.ncard = r)
    (hno : ¬ ∃ M ⊆ H, M.ncard = 2 ∧ M.PairwiseDisjoint id) : H.Intersecting := by
  intro e he f hf hdisj
  have hne : e ≠ f := by
    rintro rfl
    have hempty : e = ∅ := disjoint_self.mp hdisj
    have hcard := huniform e he
    rw [hempty, Set.ncard_empty] at hcard
    omega
  apply hno
  refine ⟨{e, f}, Set.pair_subset he hf, Set.ncard_pair hne, ?_⟩
  simpa [Set.pairwiseDisjoint_insert, hne] using hdisj

/-- The Erdős–Ko–Rado bound for a positive-uniform family with no two-edge matching. -/
theorem uniform_family_ncard_le_of_no_two_matching (H : Set (Set (Fin n)))
    (hr : 0 < r) (hn : 2 * r ≤ n) (huniform : ∀ e ∈ H, e.ncard = r)
    (hno : ¬ ∃ M ⊆ H, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    H.ncard ≤ (n - 1).choose (r - 1) := by
  classical
  let F : Finset (Finset (Fin n)) := H.toFinset.image (fun e ↦ e.toFinset)
  have hinter : H.Intersecting := uniform_family_intersecting_of_no_two_matching H hr huniform hno
  have hFinter : (F : Set (Finset (Fin n))).Intersecting := by
    intro e he f hf hdisj
    simp only [F, Finset.mem_coe, Finset.mem_image, Set.mem_toFinset] at he hf
    obtain ⟨e, he, rfl⟩ := he
    obtain ⟨f, hf, rfl⟩ := hf
    exact hinter he hf (Set.disjoint_toFinset.mp hdisj)
  have hFsized : (F : Set (Finset (Fin n))).Sized r := by
    intro e he
    simp only [F, Finset.mem_coe, Finset.mem_image, Set.mem_toFinset] at he
    obtain ⟨e, he, rfl⟩ := he
    rw [← Set.ncard_eq_toFinset_card']
    exact huniform e he
  have hcard : F.card = H.ncard := by
    dsimp [F]
    rw [Finset.card_image_of_injective _ (fun s t h ↦ Set.toFinset_inj.mp h),
      ← Set.ncard_eq_toFinset_card']
  rw [← hcard]
  exact Finset.erdos_ko_rado hFinter hFsized (by omega)

/-- The two-matching bound in the subtraction form used for the cover construction. -/
theorem uniform_family_ncard_le_sub_of_no_two_matching (H : Set (Set (Fin n)))
    (hr : 0 < r) (hn : 2 * r ≤ n) (huniform : ∀ e ∈ H, e.ncard = r)
    (hno : ¬ ∃ M ⊆ H, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    H.ncard ≤ n.choose r - (n - 1).choose r := by
  rw [Nat.choose_eq_choose_pred_add (by omega : 0 < n) hr, Nat.add_sub_cancel_right]
  exact uniform_family_ncard_le_of_no_two_matching H hr hn huniform hno

end EMCBasics
