import Submission.Reduction

/-!
# Reduction to circles containing exactly three selected points

A finite powerset double count samples every bounded-richness family into the
exact-three class, with loss at most `2 ^ k`. Consequently a uniform subquadratic
bound for that class is equivalent to the full uniform bound. Neither bound is
proved here. The sampled set may still have circles containing four or more points.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.Counting

/-- The threshold-four difference counts exactly-three circles, without imposing
any restriction on the other circles of the configuration. -/
theorem boundedRichThreeCount_four_eq (P : Finset ℝ²) :
    boundedRichThreeCount P 4 =
      Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧
        {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = 3} := by
  rw [boundedRichThreeCount_eq]
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hr, h3, h4⟩
    exact ⟨hr, by omega⟩
  · rintro ⟨hr, h3⟩
    exact ⟨hr, by omega, by omega⟩

/-- Fix three points of `A` and freely choose points outside `A`. -/
private theorem powerset_exact_three_lower_bound {α : Type*} [DecidableEq α]
    (P A : Finset α) {k : ℕ} (hAP : A ⊆ P) (h3 : 3 ≤ A.card) (hk : A.card ≤ k) :
    2 ^ (P.card - k) ≤ (P.powerset.filter (fun Q => (Q ∩ A).card = 3)).card := by
  obtain ⟨T, hTA, hT⟩ := Finset.exists_subset_card_eq h3
  have hdisj : ∀ U ∈ (P \ A).powerset, Disjoint U A := fun U hU =>
    Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hU) Finset.sdiff_disjoint
  have hmap : Set.MapsTo (fun U => T ∪ U) ((P \ A).powerset : Set (Finset α))
      (P.powerset.filter (fun Q => (Q ∩ A).card = 3)) := by
    intro U hU
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · exact Finset.union_subset (hTA.trans hAP)
        ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset)
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hTA,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj U hU), Finset.union_empty, hT]
  have hinj : Set.InjOn (fun U => T ∪ U) ((P \ A).powerset : Set (Finset α)) := by
    intro U hU V hV hUV
    have hdU := Finset.disjoint_of_subset_right hTA (hdisj U hU)
    have hdV := Finset.disjoint_of_subset_right hTA (hdisj V hV)
    simpa only [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hdU,
      Finset.sdiff_eq_self_of_disjoint hdV] using
      congrArg (fun W : Finset α => W \ T) hUV
  calc
    2 ^ (P.card - k) ≤ 2 ^ (P \ A).card := by
      rw [Finset.card_sdiff_of_subset hAP]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hk _)
    _ = (P \ A).powerset.card := (Finset.card_powerset _).symm
    _ ≤ _ := Finset.card_le_card_of_injOn _ hmap hinj

/-- Some subset retains at least a `2 ^ (-k)` fraction of the bounded-richness
circles as exactly-three circles. This is a finite, deterministic sampling bound. -/
theorem exists_exactThree_sample (P : Finset ℝ²) {k : ℕ} (hk : k ≤ P.card) :
    ∃ Q ⊆ P, boundedRichThreeCount P k ≤ 2 ^ k * boundedRichThreeCount Q 4 := by
  classical
  have hfin : (richUnitSpheres P 3 \ richUnitSpheres P k).Finite :=
    (richUnitSpheres_finite P le_rfl).subset Set.sdiff_subset
  let C := hfin.toFinset
  let rel : Sphere ℝ² → Finset ℝ² → Prop :=
    fun s Q => (Q ∩ P.filter (fun p => p ∈ s)).card = 3
  obtain ⟨Q₀, hQ₀, hmax⟩ := P.powerset.exists_max_image
    (fun Q => boundedRichThreeCount Q 4) P.powerset_nonempty
  have hrow : ∀ s ∈ C, 2 ^ (P.card - k) ≤ (P.powerset.bipartiteAbove rel s).card := by
    intro s hs
    have hs' := hfin.mem_toFinset.mp hs
    have h3 : 3 ≤ (P.filter (fun p => p ∈ s)).card := by
      simpa only [Finset.mem_coe, ← Finset.coe_filter, Set.ncard_coe_finset] using hs'.1.2
    have hlt : {p ∈ (P : Set ℝ²) | p ∈ s}.ncard < k :=
      lt_of_not_ge (fun h => hs'.2 ⟨hs'.1.1, h⟩)
    have hle : (P.filter (fun p => p ∈ s)).card ≤ k := by
      simpa only [Finset.mem_coe, ← Finset.coe_filter, Set.ncard_coe_finset] using hlt.le
    exact powerset_exact_three_lower_bound P _ (Finset.filter_subset _ _) h3 hle
  have hcol : ∀ Q ∈ P.powerset,
      (C.bipartiteBelow rel Q).card ≤ boundedRichThreeCount Q₀ 4 := by
    intro Q hQ
    have hsub : (C.bipartiteBelow rel Q : Set (Sphere ℝ²)) ⊆
        richUnitSpheres Q 3 \ richUnitSpheres Q 4 := by
      intro s hs
      obtain ⟨hs, hrel⟩ := (Finset.mem_bipartiteBelow rel).mp hs
      have hr := (hfin.mem_toFinset.mp hs).1.1
      have hcard : {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3 := by
        simpa only [rel, Finset.inter_filter,
          Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hQ), Finset.mem_coe,
          ← Finset.coe_filter, Set.ncard_coe_finset] using hrel
      refine ⟨⟨hr, by omega⟩, ?_⟩
      intro hs4
      have := hs4.2
      omega
    have hle := Set.ncard_le_ncard hsub
      ((richUnitSpheres_finite Q le_rfl).subset Set.sdiff_subset)
    have hle' : (C.bipartiteBelow rel Q).card ≤ boundedRichThreeCount Q 4 := by
      simpa only [Set.ncard_coe_finset, boundedRichThreeCount] using hle
    exact hle'.trans (hmax Q hQ)
  have hcount := Finset.card_mul_le_card_mul rel hrow hcol
  have hC : C.card = boundedRichThreeCount P k :=
    (Set.ncard_eq_toFinset_card _ hfin).symm
  have hpow : 2 ^ P.card = 2 ^ (P.card - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hbound : 2 ^ (P.card - k) * boundedRichThreeCount P k ≤
      2 ^ (P.card - k) * (2 ^ k * boundedRichThreeCount Q₀ 4) := by
    simpa only [hC, Finset.card_powerset, hpow, mul_assoc, mul_comm, mul_left_comm]
      using hcount
  exact ⟨Q₀, Finset.mem_powerset.mp hQ₀,
    Nat.le_of_mul_le_mul_left hbound (by positivity)⟩

/-- A crude quadratic bound, also controlling samples below an asymptotic threshold. -/
theorem boundedRichThreeCount_le_sq (P : Finset ℝ²) (k : ℕ) :
    boundedRichThreeCount P k ≤ P.card ^ 2 := by
  have hpair := richness_mul_count_le_sq P (k := 3) le_rfl
  have hle := boundedRichThreeCount_le P k
  unfold richThreeCount at hle
  omega

/-- The exact-three estimate transfers to each fixed bounded-richness range.
Small samples are handled by the elementary quadratic bound, not by the hypothesis. -/
theorem uniformSubquadratic_boundedRichness_of_exactThree
    (h : UniformSubquadratic (fun P => boundedRichThreeCount P 4)) (k : ℕ) :
    UniformSubquadratic (fun P => boundedRichThreeCount P k) := by
  intro ε hε
  let B : ℝ := 2 ^ k
  have hB : 0 < B := by positivity
  obtain ⟨N₀, hN₀⟩ := h (ε / B) (div_pos hε hB)
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 : ℝ) (B * (N₀ : ℝ) ^ 2 / ε))
  refine ⟨max k M, fun P hP => ?_⟩
  obtain ⟨Q, hQP, hsample⟩ := exists_exactThree_sample P ((le_max_left k M).trans hP)
  have hsampleR : (boundedRichThreeCount P k : ℝ) ≤
      B * (boundedRichThreeCount Q 4 : ℝ) := by
    dsimp [B]
    exact_mod_cast hsample
  have hQPcard : (Q.card : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hQP
  by_cases hlarge : N₀ ≤ Q.card
  · calc
      (boundedRichThreeCount P k : ℝ) ≤ B * (boundedRichThreeCount Q 4 : ℝ) := hsampleR
      _ ≤ B * ((ε / B) * (Q.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hN₀ Q hlarge) hB.le
      _ = ε * (Q.card : ℝ) ^ 2 := by field_simp
      _ ≤ ε * (P.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hQPcard 2) hε.le
  · have hQsmall : (Q.card : ℝ) ≤ (N₀ : ℝ) := by
      exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hlarge))
    have hQbound : (boundedRichThreeCount Q 4 : ℝ) ≤ (N₀ : ℝ) ^ 2 := by
      have hbase : (boundedRichThreeCount Q 4 : ℝ) ≤ (Q.card : ℝ) ^ 2 := by
        exact_mod_cast boundedRichThreeCount_le_sq Q 4
      exact hbase.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hQsmall 2)
    have hMcard : (M : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast (le_max_right k M).trans hP
    have hPone : 1 ≤ (P.card : ℝ) :=
      (le_max_left (1 : ℝ) _).trans (hM.le.trans hMcard)
    have hconst : B * (N₀ : ℝ) ^ 2 ≤ ε * (P.card : ℝ) := by
      have := (div_le_iff₀ hε).mp ((le_max_right (1 : ℝ) _).trans (hM.le.trans hMcard))
      simpa only [mul_comm] using this
    calc
      (boundedRichThreeCount P k : ℝ) ≤ B * (boundedRichThreeCount Q 4 : ℝ) := hsampleR
      _ ≤ B * (N₀ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hQbound hB.le
      _ ≤ ε * (P.card : ℝ) := hconst
      _ ≤ ε * (P.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith : (P.card : ℝ) ≤ (P.card : ℝ) ^ 2) hε.le

/-- It is necessary and sufficient to prove a uniform subquadratic bound just for
circles containing exactly three selected points. This does not assert that bound. -/
theorem uniformSubquadratic_iff_exactThree :
    UniformSubquadratic richThreeCount ↔
      UniformSubquadratic (fun P => boundedRichThreeCount P 4) := by
  constructor
  · intro h
    exact uniformSubquadratic_iff_boundedRichness.mp h 4
  · intro h
    exact uniformSubquadratic_iff_boundedRichness.mpr
      (uniformSubquadratic_boundedRichness_of_exactThree h)

end Erdos104.Counting
