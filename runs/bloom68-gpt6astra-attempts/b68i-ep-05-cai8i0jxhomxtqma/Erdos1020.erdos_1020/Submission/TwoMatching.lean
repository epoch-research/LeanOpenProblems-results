import Submission.Infrastructure
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# The two-matching case of the extremal matching count

For positive uniformity, forbidding a matching of size two makes the edge family
intersecting. The Erdős–Ko–Rado theorem then gives the sharp upper bound when
`2 * r ≤ n`; the remaining boundary follows from the complete-family formula.
This proves only the case `k = 2`, not the full Erdős matching conjecture.
-/

namespace EMCInfrastructure

/-- A positive-uniformity family without a two-matching is intersecting. -/
theorem intersecting_of_no_two_matching {α : Type*} {E : Set (Set α)} {r : ℕ}
    (hr : 0 < r) (hu : ∀ e ∈ E, e.ncard = r)
    (hno : ¬ ∃ M ⊆ E, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    E.Intersecting := by
  intro e he f hf hd
  have hne : e ≠ f := by
    intro hef
    subst f
    have hempty : e = ∅ := disjoint_self.mp hd
    have hecard := hu e he
    rw [hempty, Set.ncard_empty] at hecard
    omega
  exact hno ⟨{e, f}, by simp only [Set.pair_subset_iff]; exact ⟨he, hf⟩,
    Set.ncard_pair hne, Set.pairwise_pair.mpr (fun _ => ⟨hd, hd.symm⟩)⟩

/-- Erdős–Ko–Rado, transferred to the set families used by `extremalCount`. -/
theorem family_ncard_le_ekr {n r : ℕ} {E : Set (Set (Fin n))}
    (hr : 0 < r) (hn : 2 * r ≤ n) (hu : ∀ e ∈ E, e.ncard = r)
    (hno : ¬ ∃ M ⊆ E, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ (n - 1).choose (r - 1) := by
  classical
  let A : Finset (Finset (Fin n)) := E.toFinset.image fun e => e.toFinset
  have hE : E.Intersecting := intersecting_of_no_two_matching hr hu hno
  have hA : (A : Set (Finset (Fin n))).Intersecting := by
    intro a ha b hb hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hb
    exact hE (Set.mem_toFinset.mp he) (Set.mem_toFinset.mp hf)
      (Set.disjoint_toFinset.mp hd)
  have hsize : (A : Set (Finset (Fin n))).Sized r := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    rw [← Set.ncard_eq_toFinset_card']
    exact hu e (Set.mem_toFinset.mp he)
  have hcard : A.card = E.ncard := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Set.toFinset_inj.mp h),
      ← Set.ncard_eq_toFinset_card']
  rw [← hcard]
  exact Finset.erdos_ko_rado hA hsize (by omega)

/-- The complete two-candidate formula for matching size two and positive uniformity. -/
theorem extremalCount_two {n r : ℕ} (hr : 0 < r) (hn : 2 * r - 1 ≤ n) :
    extremalCount n r 2 =
      max ((r * 2 - 1).choose r) (n.choose r - (n - 2 + 1).choose r) := by
  by_cases hboundary : n = r * 2 - 1
  · subst n
    exact extremalCount_boundary_formula hr (by decide)
  have hlarge : 2 * r ≤ n := by omega
  have hn_two : 2 ≤ n := by omega
  have hn_succ : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hr_succ : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hpascal := Nat.choose_succ_succ' (n - 1) (r - 1)
  rw [hn_succ, hr_succ] at hpascal
  have hstar : n.choose r - (n - 2 + 1).choose r = (n - 1).choose (r - 1) := by
    rw [show n - 2 + 1 = n - 1 by omega, hpascal]
    omega
  have hclique : (r * 2 - 1).choose r ≤ (n - 1).choose (r - 1) := by
    calc
      (r * 2 - 1).choose r = (r * 2 - 1).choose (r - 1) :=
        Nat.choose_symm_of_eq_add (by omega)
      _ ≤ (n - 1).choose (r - 1) := Nat.choose_le_choose _ (by omega)
  rw [hstar, max_eq_right hclique]
  apply le_antisymm
  · apply (extremalCount_le_iff _ _ _ _).mpr
    exact fun _ hu hno => family_ncard_le_ekr hr hlarge hu hno
  · rw [← hstar]
    exact coverStar_lower_bound (by decide) hn_two

end EMCInfrastructure
