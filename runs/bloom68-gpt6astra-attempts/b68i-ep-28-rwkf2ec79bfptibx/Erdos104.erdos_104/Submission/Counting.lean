import FormalConjecturesUtil

/-!
# Elementary finite bounds for Erdős 104

This helper does not import `Submission.Spec`. It proves only
finiteness and a quadratic bound for unit spheres containing at least three points
of a finite planar set, together with elementary facts about the possible counts.
It does **not** prove the little-o conjecture.

The counting argument uses ordered pairs of distinct points: each rich sphere contains at least
six such pairs, and each pair is contained in at most two unit spheres.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.Counting

/- ## Geometry and the two-point fibers -/

/-- Three distinct common points determine a planar sphere. -/
lemma sphere_eq_of_three_common_points {s t : Sphere ℝ²} {a b c : ℝ²}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (has : a ∈ s) (hbs : b ∈ s) (hcs : c ∈ s)
    (hat : a ∈ t) (hbt : b ∈ t) (hct : c ∈ t) : s = t := by
  by_contra hst
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    finrank_euclideanSpace_fin hst hab has hbs hcs hat hbt hct with h | h
  · exact hac h.symm
  · exact hbc h.symm

/-- Distinct planar spheres have a finite intersection of cardinality at most two. -/
lemma sphere_inter_finite_card {s t : Sphere ℝ²} (hst : s ≠ t) :
    ((s : Set ℝ²) ∩ (t : Set ℝ²)).Finite ∧
    ((s : Set ℝ²) ∩ (t : Set ℝ²)).ncard ≤ 2 := by
  classical
  by_cases h : ((s : Set ℝ²) ∩ (t : Set ℝ²)).Subsingleton
  · exact ⟨h.finite,
      ((Set.ncard_le_one_iff h.finite).2 (fun ha hb => h ha hb)).trans (by decide)⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp h
    have hsub : (s : Set ℝ²) ∩ (t : Set ℝ²) ⊆ {a, b} := by
      intro c hc
      by_cases hca : c = a
      · simp [hca]
      by_cases hcb : c = b
      · simp [hcb]
      exact (hst (sphere_eq_of_three_common_points hab (Ne.symm hca) (Ne.symm hcb)
        ha.1 hb.1 hc.1 ha.2 hb.2 hc.2)).elim
    exact ⟨(Set.toFinite {a, b}).subset hsub,
      by simpa [Set.ncard_pair hab] using Set.ncard_le_ncard hsub⟩

/-- Unit spheres containing both specified points. -/
def unitSpheresThrough (a b : ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}

/-- Two distinct points belong to at most two unit spheres; the set is genuinely finite. -/
lemma unitSpheresThrough_finite_card {a b : ℝ²} (hab : a ≠ b) :
    (unitSpheresThrough a b).Finite ∧ (unitSpheresThrough a b).ncard ≤ 2 := by
  let sa : Sphere ℝ² := ⟨a, 1⟩
  let sb : Sphere ℝ² := ⟨b, 1⟩
  have hne : sa ≠ sb := fun h => hab (congrArg Sphere.center h)
  obtain ⟨hfinite, hcard⟩ := sphere_inter_finite_card hne
  have hmaps : Set.MapsTo Sphere.center (unitSpheresThrough a b)
      ((sa : Set ℝ²) ∩ (sb : Set ℝ²)) := by
    intro s hs
    constructor
    · change dist s.center a = 1
      rw [dist_comm]
      exact (mem_sphere.mp hs.2.1).trans hs.1
    · change dist s.center b = 1
      rw [dist_comm]
      exact (mem_sphere.mp hs.2.2).trans hs.1
  have hinj : Set.InjOn Sphere.center (unitSpheresThrough a b) := by
    intro s hs t ht hst
    exact Sphere.ext hst (hs.1.trans ht.1.symm)
  exact ⟨Set.Finite.of_injOn hmaps hinj hfinite,
    (Set.ncard_le_ncard_of_injOn Sphere.center hmaps hinj hfinite).trans hcard⟩

/- ## Rich spheres and finiteness -/

/-- The points of `P` on the sphere `s`. -/
noncomputable def pointsOn (P : Finset ℝ²) (s : Sphere ℝ²) : Finset ℝ² := by
  classical
  exact P.filter (fun p => p ∈ s)

@[simp]
lemma mem_pointsOn {P : Finset ℝ²} {s : Sphere ℝ²} {p : ℝ²} :
    p ∈ pointsOn P s ↔ p ∈ P ∧ p ∈ s := by
  classical
  exact Finset.mem_filter

lemma coe_pointsOn (P : Finset ℝ²) (s : Sphere ℝ²) :
    (pointsOn P s : Set ℝ²) = (P : Set ℝ²) ∩ (s : Set ℝ²) := by
  ext p
  exact mem_pointsOn

/-- Compatibility of the finite filter with the set-cardinality formulation. -/
lemma ncard_inter_eq_card_pointsOn (P : Finset ℝ²) (s : Sphere ℝ²) :
    ((P : Set ℝ²) ∩ (s : Set ℝ²)).ncard = (pointsOn P s).card := by
  rw [← coe_pointsOn, Set.ncard_coe_finset]

/-- Unit spheres containing at least three distinct points of `P`. -/
def richUnitSpheres (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ 3 ≤ (pointsOn P s).card}

lemma mem_richUnitSpheres_iff (P : Finset ℝ²) (s : Sphere ℝ²) :
    s ∈ richUnitSpheres P ↔
      s.radius = 1 ∧ 3 ≤ ((P : Set ℝ²) ∩ (s : Set ℝ²)).ncard := by
  rw [ncard_inter_eq_card_pointsOn]
  rfl

/-- Finiteness is proved before using `Set.ncard`, not inferred from its default value. -/
lemma richUnitSpheres_finite (P : Finset ℝ²) : (richUnitSpheres P).Finite := by
  have hfinite :
      (⋃ ab ∈ (P.offDiag : Set (ℝ² × ℝ²)), unitSpheresThrough ab.1 ab.2).Finite :=
    P.offDiag.finite_toSet.biUnion fun ab hab =>
      (unitSpheresThrough_finite_card (Finset.mem_offDiag.mp hab).2.2).1
  apply hfinite.subset
  intro s hs
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3) hs.2)
  obtain ⟨haP, has⟩ := mem_pointsOn.mp ha
  obtain ⟨hbP, hbs⟩ := mem_pointsOn.mp hb
  exact Set.mem_iUnion.mpr ⟨(a, b), Set.mem_iUnion.mpr
    ⟨Finset.mem_offDiag.mpr ⟨haP, hbP, hab⟩, hs.1, has, hbs⟩⟩

/- ## Ordered-pair double counting -/

/-- The quadratic bound for any finite family of rich unit spheres.

The bipartite graph relates a sphere to an ordered pair of distinct points lying
on it.  Its sphere degrees are at least six and its pair degrees are at most two.
-/
lemma card_richUnitSpheres_finset_le (P : Finset ℝ²) (C : Finset (Sphere ℝ²))
    (hC : ∀ s ∈ C, s ∈ richUnitSpheres P) :
    3 * C.card ≤ P.card * (P.card - 1) := by
  classical
  let R : Sphere ℝ² → ℝ² × ℝ² → Prop := fun s ab => ab.1 ∈ s ∧ ab.2 ∈ s
  have hlower : ∀ s ∈ C, 6 ≤ (P.offDiag.bipartiteAbove R s).card := by
    intro s hs
    have heq : P.offDiag.bipartiteAbove R s = (pointsOn P s).offDiag := by
      ext ab
      simp only [Finset.mem_bipartiteAbove, Finset.mem_offDiag, mem_pointsOn, R]
      tauto
    rw [heq, Finset.offDiag_card, ← Nat.mul_sub_one]
    have hthree := (hC s hs).2
    exact Nat.mul_le_mul hthree (by omega : 2 ≤ (pointsOn P s).card - 1)
  have hupper : ∀ ab ∈ P.offDiag, (C.bipartiteBelow R ab).card ≤ 2 := by
    intro ab hab
    obtain ⟨hfinite, hcard⟩ :=
      unitSpheresThrough_finite_card (Finset.mem_offDiag.mp hab).2.2
    have hsub : (C.bipartiteBelow R ab : Set (Sphere ℝ²)) ⊆
        unitSpheresThrough ab.1 ab.2 := by
      intro s hs
      obtain ⟨hsC, has, hbs⟩ := (Finset.mem_bipartiteBelow R).mp hs
      exact ⟨(hC s hsC).1, has, hbs⟩
    have hle := (Set.ncard_le_ncard hsub hfinite).trans hcard
    simpa only [Set.ncard_coe_finset] using hle
  have hdouble := Finset.card_mul_le_card_mul R hlower hupper
  rw [Finset.offDiag_card, ← Nat.mul_sub_one] at hdouble
  omega

/-- The strong elementary bound: three times the number of rich unit spheres is
at most the number of ordered distinct pairs of points. -/
theorem three_mul_ncard_richUnitSpheres_le (P : Finset ℝ²) :
    3 * (richUnitSpheres P).ncard ≤ P.card * (P.card - 1) := by
  have hfinite := richUnitSpheres_finite P
  rw [Set.ncard_eq_toFinset_card _ hfinite]
  exact card_richUnitSpheres_finset_le P hfinite.toFinset
    (fun s hs => hfinite.mem_toFinset.mp hs)

/-- A weaker square-form bound, convenient for growth estimates. -/
theorem three_mul_ncard_richUnitSpheres_le_sq (P : Finset ℝ²) :
    3 * (richUnitSpheres P).ncard ≤ P.card ^ 2 := by
  calc
    _ ≤ P.card * (P.card - 1) := three_mul_ncard_richUnitSpheres_le P
    _ ≤ P.card * P.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = P.card ^ 2 := (sq _).symm

/-- The corresponding integer-valued upper bound. -/
theorem ncard_richUnitSpheres_le_div (P : Finset ℝ²) :
    (richUnitSpheres P).ncard ≤ P.card * (P.card - 1) / 3 := by
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2
    (by simpa only [Nat.mul_comm] using three_mul_ncard_richUnitSpheres_le P)

/- ## Possible counts and an attained natural supremum -/

/-- Counts attained by configurations of exactly `n` distinct planar points. -/
def possibleCounts (n : ℕ) : Set ℕ :=
  {m | ∃ P : Finset ℝ², P.card = n ∧ (richUnitSpheres P).ncard = m}

/-- There is a configuration of every finite size, so the count set is never empty. -/
theorem possibleCounts_nonempty (n : ℕ) : (possibleCounts n).Nonempty := by
  obtain ⟨P, hP⟩ := Finset.exists_card_eq (α := ℝ²) n
  exact ⟨(richUnitSpheres P).ncard, P, hP, rfl⟩

/-- Every possible count satisfies the same uniform pair-counting bound. -/
theorem three_mul_le_of_mem_possibleCounts {n m : ℕ} (hm : m ∈ possibleCounts n) :
    3 * m ≤ n * (n - 1) := by
  obtain ⟨P, rfl, rfl⟩ := hm
  exact three_mul_ncard_richUnitSpheres_le P

/-- In particular the possible counts lie in an explicit finite interval. -/
theorem possibleCounts_subset_Iic (n : ℕ) :
    possibleCounts n ⊆ Set.Iic (n * (n - 1) / 3) := by
  rintro m ⟨P, hP, rfl⟩
  simpa only [Set.mem_Iic, hP] using ncard_richUnitSpheres_le_div P

/-- The natural supremum is taken over a bounded-above set. -/
theorem possibleCounts_bddAbove (n : ℕ) : BddAbove (possibleCounts n) :=
  ⟨n * (n - 1) / 3, possibleCounts_subset_Iic n⟩

/-- Only finitely many different counts can occur for a given number of points. -/
theorem possibleCounts_finite (n : ℕ) : (possibleCounts n).Finite :=
  (Set.finite_Iic _).subset (possibleCounts_subset_Iic n)

/-- The supremum in `ℕ` is itself a possible count. -/
theorem sSup_possibleCounts_mem (n : ℕ) : sSup (possibleCounts n) ∈ possibleCounts n :=
  Nat.sSup_mem (possibleCounts_nonempty n) (possibleCounts_bddAbove n)

/-- A configuration of exactly `n` points realizes the natural supremum. -/
theorem sSup_possibleCounts_attained (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧
      (richUnitSpheres P).ncard = sSup (possibleCounts n) :=
  sSup_possibleCounts_mem n

/-- Thus the natural supremum is a genuine greatest attained count. -/
theorem isGreatest_sSup_possibleCounts (n : ℕ) :
    IsGreatest (possibleCounts n) (sSup (possibleCounts n)) :=
  ⟨sSup_possibleCounts_mem n, fun _ hm => le_csSup (possibleCounts_bddAbove n) hm⟩

/-- Each individual configuration is bounded by the extremal count of its size. -/
theorem ncard_richUnitSpheres_le_sSup (P : Finset ℝ²) :
    (richUnitSpheres P).ncard ≤ sSup (possibleCounts P.card) :=
  le_csSup (possibleCounts_bddAbove P.card) ⟨P, rfl, rfl⟩

/-- The strong quadratic bound passes to the attained supremum. -/
theorem three_mul_sSup_possibleCounts_le (n : ℕ) :
    3 * sSup (possibleCounts n) ≤ n * (n - 1) :=
  three_mul_le_of_mem_possibleCounts (sSup_possibleCounts_mem n)

/-- An explicit integer bound for the extremal count. -/
theorem sSup_possibleCounts_le_div (n : ℕ) :
    sSup (possibleCounts n) ≤ n * (n - 1) / 3 :=
  possibleCounts_subset_Iic n (sSup_possibleCounts_mem n)

end Erdos104.Counting
