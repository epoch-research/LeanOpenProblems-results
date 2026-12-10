import Submission.CircleCount

/-! # Reducing to circles containing exactly three input points -/

open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- Unit circles containing exactly three points of `P`. -/
def ordinaryUnitCircles (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = 3}

theorem ordinaryUnitCircles_subset (P : Finset ℝ²) : ordinaryUnitCircles P ⊆ richUnitCircles P 3 :=
  fun _ h => ⟨h.1, h.2.ge⟩

theorem ordinaryUnitCircles_finite (P : Finset ℝ²) : (ordinaryUnitCircles P).Finite :=
  (richUnitCircles_finite P (k := 3) (by decide)).subset (ordinaryUnitCircles_subset P)

/-- Count subconfigurations in which a given bounded-richness circle survives
as an ordinary circle. Each circle with at least three but fewer than `K`
points survives for at least a fraction `2^(-K)` of the subsets. -/
theorem rich_sdiff_le_ordinary (P : Finset ℝ²) (K B : ℕ)
    (hB : ∀ Q ⊆ P, (ordinaryUnitCircles Q).ncard ≤ B) :
    (richUnitCircles P 3 \ richUnitCircles P K).ncard ≤ 2^K * B := by
  classical
  let F := richUnitCircles P 3 \ richUnitCircles P K
  have hF : F.Finite := (richUnitCircles_finite P (k := 3) (by decide)).sdiff
  let r (c : Sphere ℝ²) (Q : Finset ℝ²) := c ∈ ordinaryUnitCircles Q
  have hlow (c : Sphere ℝ²) (hc : c ∈ hF.toFinset) :
      2^(P.card-K) ≤ (P.powerset.bipartiteAbove r c).card := by
    have hc' := hF.mem_toFinset.mp hc
    obtain ⟨⟨hcr, hc3⟩, hcn⟩ := hc'
    let A := P.filter (· ∈ c)
    have hAc : A.card = {p ∈ (P : Set ℝ²) | p ∈ c}.ncard := by
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
      rfl
    have hAP : A ⊆ P := Finset.filter_subset _ _
    have hAK : A.card < K := lt_of_not_ge fun h => hcn ⟨hcr, hAc ▸ h⟩
    obtain ⟨T, hTA, hT⟩ := Finset.exists_subset_card_eq (hc3.trans_eq hAc.symm)
    calc
      2^(P.card-K) ≤ 2^(P.card-A.card) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (P\A).powerset.card := by rw [Finset.card_powerset, Finset.card_sdiff_of_subset hAP]
      _ ≤ _ := by
        apply Finset.card_le_card_of_injOn (fun U => U ∪ T)
        · intro U hU
          have hUp : U ⊆ P\A := Finset.mem_powerset.mp hU
          have hsel : (U ∪ T).filter (· ∈ c) = T := by
            ext x
            by_cases hx : x ∈ T
            · have hxc := (Finset.mem_filter.mp (hTA hx)).2
              simp [hx, hxc]
            · have hin : x ∈ U → x ∉ c := by
                intro hxu hxc
                obtain ⟨hxp, hxa⟩ := Finset.mem_sdiff.mp (hUp hxu)
                exact hxa (Finset.mem_filter.mpr ⟨hxp, hxc⟩)
              simp only [Finset.mem_filter, Finset.mem_union, hx, or_false, iff_false]
              exact fun h => hin h.1 h.2
          refine (Finset.mem_bipartiteAbove r).mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset (hUp.trans Finset.sdiff_subset) (hTA.trans hAP)), hcr, ?_⟩
          change ({x | x ∈ U ∪ T ∧ x ∈ c} : Set ℝ²).ncard = 3
          rw [← Finset.coe_filter, Set.ncard_coe_finset, hsel, hT]
        · intro U hU V hV huv
          have hu : U ⊆ P\A := Finset.mem_powerset.mp hU
          have hv : V ⊆ P\A := Finset.mem_powerset.mp hV
          ext x
          by_cases hx : x ∈ T
          · have hxa := hTA hx
            have hnu : x ∉ U := fun hh => (Finset.mem_sdiff.mp (hu hh)).2 hxa
            have hnv : x ∉ V := fun hh => (Finset.mem_sdiff.mp (hv hh)).2 hxa
            simp [hnu, hnv]
          · simpa [hx] using congrArg (x ∈ ·) huv
  have hupp (Q : Finset ℝ²) (hQ : Q ∈ P.powerset) :
      (hF.toFinset.bipartiteBelow r Q).card ≤ B := by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (fun _ hc => ((Finset.mem_bipartiteBelow r).mp hc).2)
      (ordinaryUnitCircles_finite Q)).trans (hB Q (Finset.mem_powerset.mp hQ))
  have hh := Finset.card_mul_le_card_mul r hlow hupp
  rw [Finset.card_powerset, ← Set.ncard_eq_toFinset_card _ hF] at hh
  have hpow : 2^P.card ≤ (2^(P.card-K) * 2^K : ℕ) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hfinal := hh.trans (Nat.mul_le_mul_right B hpow)
  change F.ncard ≤ _
  rw [mul_comm _ (2^(P.card-K)), mul_assoc] at hfinal
  exact Nat.le_of_mul_le_mul_left hfinal (by positivity)

/-- Maximum count of exactly-three circles for inputs of size at most `n`. -/
noncomputable def ordinaryMaximum (n : ℕ) : ℕ :=
  sSup {m | ∃ Q : Finset ℝ², Q.card ≤ n ∧ (ordinaryUnitCircles Q).ncard = m}

theorem ordinary_count_le_max {Q : Finset ℝ²} {n : ℕ} (hQ : Q.card ≤ n) :
    (ordinaryUnitCircles Q).ncard ≤ ordinaryMaximum n := by
  unfold ordinaryMaximum
  apply le_csSup _ (by exact ⟨Q, hQ, rfl⟩)
  refine ⟨n*n*2, ?_⟩
  rintro m ⟨Q', h', rfl⟩
  have hpair := richUnitCircles_pair_bound Q' (k := 3) (by decide)
  norm_num at hpair
  have hle := Set.ncard_le_ncard (ordinaryUnitCircles_subset Q') (richUnitCircles_finite Q' (by decide))
  have hm := Nat.mul_le_mul h' ((Nat.sub_le Q'.card 1).trans h')
  omega

/-- After thinning, only the tail of the pair-count bound needs to be added. -/
theorem rich_le_ordinary_add_tail (P : Finset ℝ²) {K : ℕ} (hK : 3 ≤ K) :
    (richUnitCircles P 3).ncard ≤ 2^K * ordinaryMaximum P.card + (richUnitCircles P K).ncard := by
  have hsub : richUnitCircles P K ⊆ richUnitCircles P 3 := fun _ h => ⟨h.1, hK.trans h.2⟩
  calc
    _ = ((richUnitCircles P 3 \ richUnitCircles P K) ∪ richUnitCircles P K).ncard := by
      rw [Set.sdiff_union_of_subset hsub]
    _ ≤ _ := (Set.ncard_union_le _ _).trans <| Nat.add_le_add_right
      (rich_sdiff_le_ordinary P K _ fun _ hQ => ordinary_count_le_max (Finset.card_le_card hQ)) _

end Erdos104
