import FormalConjecturesUtil

/-!
# The classical Erdős–Rado sunflower bound

An `n`-uniform finite family of finite sets with more than
`n.factorial * (k - 1) ^ n` members contains a sunflower with `k` members.
This is the classical **factorial** bound, not an exponential bound in `n`.

The proof first works with `Finset (Finset α)`. A maximal pairwise-disjoint
subfamily either contains `k` members, or its union is a hitting set of size
at most `n * (k - 1)`. Counting incidences gives a point in many members.
Deleting that point, applying induction, and reinserting it gives a sunflower.
The zero-uniform base case uses actual finite sets, not merely `Set.ncard = 0`.

The set-family versions explicitly assume finiteness, or infer it from the
positive cardinalities in the final theorem `SunflowerBounds.erdos_rado`.
No statement from `Submission.Spec` is imported or used.
-/

open scoped BigOperators

namespace SunflowerBounds

variable {α : Type*}

private theorem disjoint_or_cover [DecidableEq α] (F : Finset (Finset α))
    {n k : ℕ} (hn : 0 < n) (huniform : ∀ A ∈ F, A.card = n) :
    (∃ D ⊆ F, D.card = k ∧ (D : Set (Finset α)).PairwiseDisjoint id) ∨
      ∃ U : Finset α, U.card ≤ n * (k - 1) ∧ ∀ A ∈ F, ∃ x ∈ U, x ∈ A := by
  classical
  let candidates : Finset (Finset (Finset α)) :=
    F.powerset.filter fun (D : Finset (Finset α)) =>
      (D : Set (Finset α)).PairwiseDisjoint id
  have hempty : (∅ : Finset (Finset α)) ∈ candidates := by
    simp [candidates, Set.PairwiseDisjoint, Set.Pairwise]
  obtain ⟨D, hD, hmax⟩ := candidates.exists_max_image Finset.card ⟨∅, hempty⟩
  obtain ⟨hDF, hdisj⟩ := Finset.mem_filter.mp hD
  have hDF : D ⊆ F := Finset.mem_powerset.mp hDF
  by_cases hkD : k ≤ D.card
  · obtain ⟨E, hED, hEk⟩ := Finset.exists_subset_card_eq hkD
    exact Or.inl ⟨E, hED.trans hDF, hEk, hdisj.subset hED⟩
  · right
    let U := D.biUnion id
    have hDcard : D.card ≤ k - 1 := by omega
    refine ⟨U, ?_, ?_⟩
    · calc
        U.card ≤ D.card * n := Finset.card_biUnion_le_card_mul D id n
          (fun A hA => (huniform A (hDF hA)).le)
        _ ≤ (k - 1) * n := Nat.mul_le_mul_right n hDcard
        _ = n * (k - 1) := Nat.mul_comm _ _
    · intro A hAF
      by_contra hhit
      have hsep : ∀ B ∈ D, Disjoint A B := by
        intro B hBD
        refine Finset.disjoint_left.mpr ?_
        intro x hxA hxB
        exact hhit ⟨x, Finset.mem_biUnion.mpr ⟨B, hBD, hxB⟩, hxA⟩
      have hAD : A ∉ D := by
        intro hAD
        have hAA := hsep A hAD
        have hAempty : A = ∅ := disjoint_self.mp hAA
        have hc := huniform A hAF
        simp [hAempty] at hc
        omega
      have hins : insert A D ∈ candidates := by
        apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_powerset.mpr (Finset.insert_subset hAF hDF)
        · simpa only [Finset.coe_insert] using
            hdisj.insert (fun B hBD _ => hsep B hBD)
      have hle := hmax (insert A D) hins
      rw [Finset.card_insert_of_notMem hAD] at hle
      omega

private theorem exists_high_degree [DecidableEq α] (F : Finset (Finset α))
    (U : Finset α) {b : ℕ} (hcover : ∀ A ∈ F, ∃ x ∈ U, x ∈ A)
    (hlarge : U.card * b < F.card) :
    ∃ x ∈ U, b < (F.filter fun A => x ∈ A).card := by
  classical
  have hsub : F ⊆ U.biUnion (fun x => F.filter fun A => x ∈ A) := by
    intro A hA
    obtain ⟨x, hxU, hxA⟩ := hcover A hA
    exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
  apply Finset.exists_lt_of_sum_lt
  calc
    (∑ _x ∈ U, b) = U.card * b := by simp
    _ < F.card := hlarge
    _ ≤ (U.biUnion (fun x => F.filter fun A => x ∈ A)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ x ∈ U, (F.filter fun A => x ∈ A).card := Finset.card_biUnion_le

private theorem erdos_rado_finset_aux [DecidableEq α] {n k : ℕ}
    (F : Finset (Finset α)) (huniform : ∀ A ∈ F, A.card = n)
    (hlarge : n.factorial * (k - 1) ^ n < F.card) :
    ∃ S ⊆ F, S.card = k ∧ ∃ C : Finset α,
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = C := by
  classical
  induction n generalizing F with
  | zero =>
      have hsub : F ⊆ {∅} := by
        intro A hA
        simpa only [Finset.mem_singleton, Finset.card_eq_zero] using huniform A hA
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_singleton, Nat.factorial_zero, pow_zero, mul_one] at *
      omega
  | succ n ih =>
      obtain hdisj | ⟨U, hUcard, hcover⟩ :=
        disjoint_or_cover F (Nat.succ_pos n) huniform (k := k)
      · obtain ⟨D, hDF, hDk, hD⟩ := hdisj
        refine ⟨D, hDF, hDk, ∅, ?_⟩
        intro A hA B hB hne
        exact Finset.disjoint_iff_inter_eq_empty.mp (hD hA hB hne)
      · have hlarge' : U.card * (n.factorial * (k - 1) ^ n) < F.card := by
          calc
            U.card * (n.factorial * (k - 1) ^ n) ≤
                ((n + 1) * (k - 1)) * (n.factorial * (k - 1) ^ n) :=
              Nat.mul_le_mul_right _ hUcard
            _ = (n + 1).factorial * (k - 1) ^ (n + 1) := by
              rw [Nat.factorial_succ, pow_succ]
              ring
            _ < F.card := hlarge
        obtain ⟨x, _hxU, hx⟩ := exists_high_degree F U hcover hlarge'
        let Fx := F.filter fun A => x ∈ A
        let G := Fx.image fun A => A.erase x
        have hGcard : G.card = Fx.card := by
          apply Finset.card_image_of_injOn
          intro A hA B hB hAB
          exact Finset.erase_injOn' x (Finset.mem_filter.mp hA).2
            (Finset.mem_filter.mp hB).2 hAB
        have hGuniform : ∀ A ∈ G, A.card = n := by
          intro A hA
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨hBF, hxB⟩ := Finset.mem_filter.mp hB
          rw [Finset.card_erase_of_mem hxB, huniform B hBF]
          exact Nat.add_sub_cancel n 1
        have hGlarge : n.factorial * (k - 1) ^ n < G.card := by
          rw [hGcard]
          exact hx
        obtain ⟨S, hSG, hSk, C, hC⟩ := ih G hGuniform hGlarge
        have hxS : ∀ A ∈ S, x ∉ A := by
          intro A hA
          obtain ⟨B, _hB, rfl⟩ := Finset.mem_image.mp (hSG hA)
          exact Finset.notMem_erase x B
        refine ⟨S.image (insert x), ?_, ?_, insert x C, ?_⟩
        · intro A hA
          obtain ⟨B, hBS, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp (hSG hBS)
          obtain ⟨hDF, hxD⟩ := Finset.mem_filter.mp hD
          simpa only [Finset.insert_erase hxD] using hDF
        · rw [Finset.card_image_iff.mpr ?_]
          · exact hSk
          · intro A hA B hB hAB
            have h := congrArg (fun T : Finset α => T.erase x) hAB
            simpa only [Finset.erase_insert (hxS A hA),
              Finset.erase_insert (hxS B hB)] using h
        · intro A hA B hB hne
          obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
          have hne' : A' ≠ B' := fun h => hne (congrArg (insert x) h)
          rw [← Finset.insert_inter_distrib, hC A' hA' B' hB' hne']

/-- The classical Erdős–Rado factorial bound for a finite family of finite sets.
The family is represented by a `Finset` of `Finset`s; its sunflower is interpreted
using the existing set-family predicate `IsSunflower`.

The statement also holds for the trivial values `k = 0` and `k = 1`. -/
theorem erdos_rado_finset {n k : ℕ} (F : Finset (Finset α))
    (huniform : ∀ A ∈ F, A.card = n)
    (hlarge : n.factorial * (k - 1) ^ n < F.card) :
    ∃ S ⊆ F, S.card = k ∧
      IsSunflower (((↑) : Finset α → Set α) '' (S : Set (Finset α))) := by
  classical
  obtain ⟨S, hSF, hSk, C, hC⟩ := erdos_rado_finset_aux F huniform hlarge
  refine ⟨S, hSF, hSk, (C : Set α), ?_⟩
  rintro A ⟨A', hA', rfl⟩ B ⟨B', hB', rfl⟩ hne
  have hne' : A' ≠ B' := fun h => hne (congrArg (fun T : Finset α => (T : Set α)) h)
  simpa only [Finset.coe_inter] using
    congrArg (fun T : Finset α => (T : Set α)) (hC A' hA' B' hB' hne')

/-- The classical factorial sunflower bound for a finite family of finite sets.
Explicit finiteness of the members makes this valid even when `n = 0`.
As in `erdos_rado_finset`, the trivial values `k = 0, 1` are also allowed. -/
theorem erdos_rado_of_finite {n k : ℕ} (F : Set (Set α)) (hF : F.Finite)
    (hfinite : ∀ A ∈ F, A.Finite) (huniform : ∀ A ∈ F, A.ncard = n)
    (hlarge : n.factorial * (k - 1) ^ n < F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  classical
  have hpre : (((↑) : Finset α → Set α) ⁻¹' F).Finite :=
    hF.preimage Finset.coe_injective.injOn
  let G := hpre.toFinset
  have hmem (A : Finset α) : A ∈ G ↔ (A : Set α) ∈ F := hpre.mem_toFinset
  have himage : ((↑) : Finset α → Set α) '' (G : Set (Finset α)) = F := by
    ext A
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact (hmem B).mp hB
    · intro hA
      refine ⟨(hfinite A hA).toFinset, ?_, (hfinite A hA).coe_toFinset⟩
      apply (hmem _).mpr
      simpa only [Set.Finite.coe_toFinset] using hA
  have hGcard : G.card = F.ncard := by
    rw [← himage, Finset.coe_injective.injOn.ncard_image, Set.ncard_coe_finset]
  have hGuniform : ∀ A ∈ G, A.card = n := by
    intro A hA
    simpa only [Set.ncard_coe_finset] using huniform (A : Set α) ((hmem A).mp hA)
  obtain ⟨S, hSG, hSk, hSun⟩ := erdos_rado_finset G hGuniform
    (by simpa only [hGcard] using hlarge)
  refine ⟨((↑) : Finset α → Set α) '' (S : Set (Finset α)), ?_, ?_, hSun⟩
  · rintro A ⟨B, hB, rfl⟩
    exact (hmem B).mp (hSG hB)
  · rw [Finset.coe_injective.injOn.ncard_image, Set.ncard_coe_finset, hSk]

/-- The classical Erdős–Rado sunflower lemma in the `Set.ncard` formulation.
For positive uniformity and `k ≥ 2`, the cardinality hypotheses themselves
imply that the family and all of its members are finite. The conclusion uses
the existing `IsSunflower` predicate, with exactly `k` distinct members.

This is a factorial bound in `n`, not the conjectured exponential bound. -/
theorem erdos_rado {n k : ℕ} (F : Set (Set α)) (hn : 0 < n) (hk : 2 ≤ k)
    (huniform : ∀ A ∈ F, A.ncard = n)
    (hlarge : n.factorial * (k - 1) ^ n + 1 ≤ F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  have hbound : n.factorial * (k - 1) ^ n < F.ncard := by omega
  have hpos : 0 < n.factorial * (k - 1) ^ n :=
    Nat.mul_pos (Nat.factorial_pos n) (pow_pos (by omega) n)
  have hF : F.Finite := Set.finite_of_ncard_pos (hpos.trans hbound)
  apply erdos_rado_of_finite F hF ?_ huniform hbound
  intro A hA
  apply Set.finite_of_ncard_pos
  rw [huniform A hA]
  exact hn

end SunflowerBounds
