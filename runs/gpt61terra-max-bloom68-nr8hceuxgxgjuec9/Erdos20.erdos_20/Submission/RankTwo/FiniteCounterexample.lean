import Submission.RankTwo.RankTwoResults

/-!
# Transferring finite rank-two examples back to the target infimum

The forward bridge is in `BasicBound`.  Here we prove the converse useful
for constructing lower bounds, including preservation of sunflower cores.
-/

namespace Erdos20RankTwoAll

open Finset Set Erdos20FiniteLemma

/-- Degree and matching bounds exclude a rank-two k-sunflower. -/
theorem finite_free_of_degree_and_matching {α : Type} [DecidableEq α]
    (k : ℕ) (hk : 2 ≤ k) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A.card = 2)
    (hdegree : ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ k - 1)
    (hmatching : ∀ P ⊆ F, DisjointPacking P → P.card ≤ k - 1) :
    ¬ ∃ S ⊆ F, S.card = k ∧ FinSunflower S := by
  rintro ⟨S, hSF, hSc, hsun⟩
  have hSun := (fin_sunflower_iff_matching_or_star S
    (fun A hA => hF A (hSF hA)) (by omega)).mp hsun
  rcases hSun with hpack | ⟨x, hx⟩
  · have hh := hmatching S hSF hpack
    omega
  · have hsub : S ⊆ F.filter (fun A => x ∈ A) := by
      intro A hA
      exact Finset.mem_filter.mpr ⟨hSF hA, hx A hA⟩
    have hh := (Finset.card_le_card hsub).trans (hdegree x)
    omega

/-- Any finite uniform k-sunflower-free family gives a lower bound on the
    actual infimum in `Spec.lean`. -/
theorem finite_counterexample_gives_f_lower {α : Type} [DecidableEq α]
    (k : ℕ) (hk : 2 ≤ k) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A.card = 2)
    (hfree : ¬ ∃ S ⊆ F, S.card = k ∧ FinSunflower S) :
    F.card + 1 ≤ Erdos20.f 2 k := by
  classical
  let G : Set (Set α) := ((↑) : Finset α → Set α) '' (F : Set (Finset α))
  have hGcard : G.ncard = F.card := by
    change (((↑) : Finset α → Set α) '' (F : Set (Finset α))).ncard = F.card
    rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  have hGunif : ∀ A ∈ G, A.ncard = 2 := by
    rintro A ⟨B, hB, rfl⟩
    rw [Set.ncard_coe_finset]
    exact hF B hB
  have ht : Erdos20Analysis.Threshold 2 k (Erdos20.f 2 k) :=
    Erdos20FiniteLemma.f_is_threshold 2 k (by decide)
  by_contra h
  have hle : Erdos20.f 2 k ≤ G.ncard := by rw [hGcard]; omega
  obtain ⟨S, hSsub, hScard, hSsun⟩ := ht G ⟨hGunif, hle⟩
  let T : Finset (Finset α) := F.filter (fun A : Finset α => (A : Set α) ∈ S)
  have hTsub : T ⊆ F := Finset.filter_subset _ _
  have himage : ((↑) : Finset α → Set α) '' (T : Set (Finset α)) = S := by
    ext A
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact (Finset.mem_filter.mp hB).2
    · intro hA
      obtain ⟨B, hBF, hBA⟩ := hSsub hA
      refine ⟨B, Finset.mem_filter.mpr ⟨hBF, ?_⟩, hBA⟩
      simpa only [hBA] using hA
  have hTcard : T.card = k := by
    calc
      T.card = (((↑) : Finset α → Set α) '' (T : Set (Finset α))).ncard := by
        rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
      _ = k := by rw [himage, hScard]
  have hTsun : FinSunflower T := by
    obtain ⟨K, hK⟩ := hSsun
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
    have hAs : (A : Set α) ∈ S := (Finset.mem_filter.mp hA).2
    have hBs : (B : Set α) ∈ S := (Finset.mem_filter.mp hB).2
    have hABs : (A : Set α) ≠ (B : Set α) := fun h => hAB (Finset.coe_injective h)
    have hKernel : ((A ∩ B : Finset α) : Set α) = K := by
      rw [Finset.coe_inter]
      exact hK hAs hBs hABs
    refine ⟨A ∩ B, ?_⟩
    intro X hX Y hY hXY
    have hXs : (X : Set α) ∈ S := (Finset.mem_filter.mp hX).2
    have hYs : (Y : Set α) ∈ S := (Finset.mem_filter.mp hY).2
    have hXYs : (X : Set α) ≠ (Y : Set α) := fun h => hXY (Finset.coe_injective h)
    apply Finset.coe_injective
    rw [Finset.coe_inter]
    exact (hK hXs hYs hXYs).trans hKernel.symm
  exact hfree ⟨T, hTsub, hTcard, hTsun⟩

end Erdos20RankTwoAll
