import Submission.FiniteBounds

/-!
# The two-edge matching case

We transfer Mathlib's Erdős–Ko–Rado theorem to the set-family presentation used by
`maxCards`. This proves the matching conjecture when the forbidden matching has size two.
-/

namespace Erdos1020

/-- A positive-uniform family with no two-edge matching is intersecting, including on the
    diagonal of the relation. -/
theorem intersecting_of_no_two_matching {n r : ℕ} {E : Set (Set (Fin n))}
    (hr : 0 < r) (hu : ∀ e ∈ E, e.ncard = r)
    (hM : ¬ ∃ M ⊆ E, M.ncard = 2 ∧ M.PairwiseDisjoint id) : E.Intersecting := by
  intro a ha b hb hd
  by_cases hab : a = b
  · subst b
    have he : a = ∅ := disjoint_self.mp hd
    have hz := hu a ha
    simp [he] at hz
    omega
  · apply hM
    refine ⟨{a, b}, ?_, Set.ncard_pair hab, ?_⟩
    · intro e he
      rcases Set.mem_insert_iff.mp he with rfl | he
      · exact ha
      · exact Set.mem_singleton_iff.mp he ▸ hb
    · exact Set.pairwise_pair.mpr (fun _ ↦ ⟨hd, hd.symm⟩)

/-- Set-family version of the Erdős–Ko–Rado upper bound. -/
theorem uniformFamily_ncard_le_ekr {n r : ℕ} {E : Set (Set (Fin n))}
    (hr : 0 < r) (hn : 2 * r ≤ n) (hu : ∀ e ∈ E, e.ncard = r)
    (hM : ¬ ∃ M ⊆ E, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ (n - 1).choose (r - 1) := by
  classical
  let A : Finset (Finset (Fin n)) := E.toFinset.image (fun e ↦ e.toFinset)
  have hAcard : A.card = E.ncard := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Set.toFinset_inj.mp h)]
    exact (Set.ncard_eq_toFinset_card' E).symm
  have hI := intersecting_of_no_two_matching hr hu hM
  have hA : (A : Set (Finset (Fin n))).Intersecting := by
    intro a ha b hb hd
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    apply hI (Set.mem_toFinset.mp ha') (Set.mem_toFinset.mp hb')
    simpa using Finset.disjoint_coe.mpr hd
  have hS : (A : Set (Finset (Fin n))).Sized r := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    rw [← Set.ncard_eq_toFinset_card']
    exact hu e' (Set.mem_toFinset.mp he')
  rw [← hAcard]
  exact Finset.erdos_ko_rado hA hS (by omega)

/-- At and above twice the uniformity, EKR determines the extremal number. -/
theorem maxCards_two_eq_ekr {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ n) :
    maxCards n r 2 = (n - 1).choose (r - 1) := by
  apply le_antisymm
  · apply maxCards_le_iff_family.mpr
    intro E hu hM
    exact uniformFamily_ncard_le_ekr hr hn hu hM
  · have hlow := cover_lowerBound (n := n) (r := r) (k := 2) (by omega) (by omega)
    have hPascal : n.choose r = (n - 1).choose (r - 1) + (n - 1).choose r := by
      have hn1 : (n - 1).succ = n := by omega
      have hr1 : (r - 1).succ = r := by omega
      simpa only [hn1, hr1] using Nat.choose_succ_succ (n - 1) (r - 1)
    have heq : n - 2 + 1 = n - 1 := by omega
    rw [heq, hPascal, Nat.add_sub_cancel_right] at hlow
    exact hlow

/-- The complete conjectured formula for forbidden matching size two. -/
theorem maxCards_two_eq_formula {n r : ℕ} (hr : 0 < r) (hn : r * 2 - 1 ≤ n) :
    maxCards n r 2 = max ((r * 2 - 1).choose r)
      (n.choose r - (n - 2 + 1).choose r) := by
  by_cases hlt : n < r * 2
  · exact maxCards_eq_formula_of_lt hn hlt
  have hnr : 2 * r ≤ n := by omega
  rw [maxCards_two_eq_ekr hr hnr]
  have hPascal : n.choose r = (n - 1).choose (r - 1) + (n - 1).choose r := by
    have hn1 : (n - 1).succ = n := by omega
    have hr1 : (r - 1).succ = r := by omega
    simpa only [hn1, hr1] using Nat.choose_succ_succ (n - 1) (r - 1)
  have heq : n - 2 + 1 = n - 1 := by omega
  rw [heq, hPascal, Nat.add_sub_cancel_right]
  symm
  apply max_eq_right
  calc
    (r * 2 - 1).choose r = (r * 2 - 1).choose (r - 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    _ ≤ (n - 1).choose (r - 1) := Nat.choose_le_choose _ (by omega)

end Erdos1020
