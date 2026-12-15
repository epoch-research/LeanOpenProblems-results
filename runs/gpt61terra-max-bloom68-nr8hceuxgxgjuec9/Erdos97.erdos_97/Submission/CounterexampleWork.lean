import Submission.Spec
import Mathlib.Geometry.Euclidean.PerpBisector

/-!
# Counterexample search: elementary obstructions

These are genuine theorems about the definitions in `Submission.Spec`, not
counterexamples to Erdős 97. In particular, the proofs do not use the admitted
conjecture or its admitted negation.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos97.CounterexampleWork

/-- A positive radius excludes the centre, so `n` equidistant points require
at least `n + 1` points in the original finset. -/
theorem card_lower_bound_at {n : ℕ} {A : Finset ℝ²} {p : ℝ²}
    (hp : p ∈ A) (h : HasNEquidistantPointsAt n A p) : n + 1 ≤ A.card := by
  classical
  rcases h with ⟨r, hr, hn⟩
  have hsubset : (A.filter fun q ↦ dist p q = r) ⊆ A.erase p := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqA, hdist⟩
    apply Finset.mem_erase.mpr
    refine ⟨?_, hqA⟩
    intro hqp
    subst q
    simp only [dist_self] at hdist
    linarith
  have hcard := Finset.card_le_card hsubset
  have hAcard : 0 < A.card := Finset.card_pos.mpr ⟨p, hp⟩
  rw [Finset.card_erase_of_mem hp] at hcard
  omega

/-- Two circles with distinct centres have at most two common points.
This version uses the same finite filter as the conjecture. -/
theorem circle_filter_card_le_two (A : Finset ℝ²) (c p : ℝ²) (R r : ℝ)
    (hpc : p ≠ c) (hA : ∀ q ∈ A, dist q c = R) :
    (A.filter fun q ↦ dist p q = r).card ≤ 2 := by
  classical
  by_contra hc
  have hc' : 2 < (A.filter fun q ↦ dist p q = r).card := by omega
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := Finset.two_lt_card_iff.mp hc'
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hd' := Finset.mem_filter.mp hd
  have h := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V := ℝ²) (P := ℝ²) (c₁ := c) (c₂ := p) (r₁ := R) (r₂ := r)
    finrank_euclideanSpace_fin hpc.symm hab
    (hA a ha'.1) (hA b hb'.1) (hA d hd'.1)
    (by simpa [dist_comm] using ha'.2)
    (by simpa [dist_comm] using hb'.2)
    (by simpa [dist_comm] using hd'.2)
  rcases h with h | h
  · exact had h.symm
  · exact hbd h.symm

/-- For a co-circular finite set, no member has even three other points at
one positive distance. This also treats a zero-radius circle. -/
theorem no_three_at_of_cospherical {A : Finset ℝ²} (hA : Cospherical (A : Set ℝ²))
    {p : ℝ²} (hp : p ∈ A) : ¬ HasNEquidistantPointsAt 3 A p := by
  classical
  rcases hA with ⟨c, R, hcircle⟩
  intro h
  rcases h with ⟨r, hr, hcard⟩
  have hpos : 0 < (A.filter fun q ↦ dist p q = r).card := by omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  have hq' := Finset.mem_filter.mp hq
  have hpc : p ≠ c := by
    intro hpc
    have hR : R = 0 := by
      have h := hcircle p hp
      simpa [hpc] using h.symm
    have hqzero : dist q p = 0 := by
      simpa [hpc, hR] using hcircle q hq'.1
    have hpqzero : dist p q = 0 := by simpa [dist_comm] using hqzero
    linarith [hq'.2]
  have hle := circle_filter_card_le_two A c p R r hpc (by
    intro q hq
    exact hcircle q hq)
  omega

/-- In particular, no nonempty co-circular set has the four-equidistant
property, without even assuming convex independence. -/
theorem no_four_property_of_cospherical {A : Finset ℝ²}
    (hne : A.Nonempty) (hA : Cospherical (A : Set ℝ²)) :
    ¬ HasNEquidistantProperty 4 A := by
  intro h
  obtain ⟨p, hp⟩ := hne
  have hp4 := h p hp
  obtain ⟨r, hr, hcard⟩ := hp4
  apply no_three_at_of_cospherical hA hp
  exact ⟨r, hr, by omega⟩

/-- Even one exceptional point outside a co-circular set cannot yield a
counterexample. The set must be nonempty because the property is vacuous for
an empty finset. -/
theorem no_four_property_of_cospherical_erase {A : Finset ℝ²} {exception : ℝ²}
    (hne : A.Nonempty) (hA : Cospherical ((A.erase exception : Finset ℝ²) : Set ℝ²)) :
    ¬ HasNEquidistantProperty 4 A := by
  classical
  intro hall
  obtain ⟨p, hp⟩ := hne
  have hsize : 5 ≤ A.card := card_lower_bound_at hp (hall p hp)
  have herase := Finset.pred_card_le_card_erase (a := exception) (s := A)
  have hpos : 0 < (A.erase exception).card := by omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  have hqA : q ∈ A := (Finset.mem_erase.mp hq).2
  obtain ⟨r, hr, hfour⟩ := hall q hqA
  have htwo : ((A.erase exception).filter fun x ↦ dist q x = r).card ≤ 2 := by
    by_contra hc
    have hthree : 3 ≤ ((A.erase exception).filter fun x ↦ dist q x = r).card := by omega
    exact no_three_at_of_cospherical hA hq ⟨r, hr, hthree⟩
  have hsubset : (A.filter fun x ↦ dist q x = r) ⊆
      insert exception ((A.erase exception).filter fun x ↦ dist q x = r) := by
    intro x hx
    obtain ⟨hxA, hdist⟩ := Finset.mem_filter.mp hx
    by_cases hxe : x = exception
    · exact Finset.mem_insert.mpr (Or.inl hxe)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hxe, hxA⟩, hdist⟩))
  have hcard := Finset.card_le_card hsubset
  have hinsert := Finset.card_insert_le exception
    ((A.erase exception).filter fun x ↦ dist q x = r)
  omega

/-- Three distinct members of a convex-independent set cannot be collinear. -/
theorem not_collinear_of_three {A : Finset ℝ²} (hA : ConvexIndep (A : Set ℝ²))
    {a b c : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  classical
  intro hcol
  have no_middle : ∀ {x y z : ℝ²}, x ∈ A → y ∈ A → z ∈ A →
      x ≠ y → z ≠ y → Wbtw ℝ x y z → False := by
    intro x y z hx hy hz hxy hzy hyxz
    apply hA y hy
    have hsubset : ({x, z} : Set ℝ²) ⊆ (A : Set ℝ²) \ {y} := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact ⟨hx, by simpa using hxy⟩
      · exact ⟨hz, by simpa using hzy⟩
    apply convexHull_mono hsubset
    rw [convexHull_pair]
    exact hyxz.mem_segment
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact no_middle ha hb hc hab hbc.symm h
  · exact no_middle hb hc ha hbc hac h
  · exact no_middle hc ha hb hac.symm hab.symm h

/-- If `a ≠ b`, their perpendicular bisector in the Euclidean plane is a
line. -/
theorem perp_bisector_collinear {a b : ℝ²} (hab : a ≠ b) :
    Collinear ℝ (AffineSubspace.perpBisector a b : Set ℝ²) := by
  have hv : b -ᵥ a ≠ (0 : ℝ²) := fun h ↦ hab (vsub_eq_zero_iff_eq.mp h).symm
  let : Fact (Module.finrank ℝ ℝ² = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [collinear_iff_finrank_le_one, ← AffineSubspace.direction_eq_vectorSpan,
      AffineSubspace.direction_perpBisector]
  exact (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 1) hv).le

/-- Any pair of distinct target points has at most two equidistant centres in
a convex-independent finset, even if the targets themselves are not members. -/
theorem equidistant_centres_card_le_two {A : Finset ℝ²}
    (hA : ConvexIndep (A : Set ℝ²)) {a b : ℝ²} (hab : a ≠ b) :
    (A.filter fun p ↦ dist p a = dist p b).card ≤ 2 := by
  classical
  by_contra h
  have h3 : 2 < (A.filter fun p ↦ dist p a = dist p b).card := by omega
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.mp h3
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hr' := Finset.mem_filter.mp hr
  have hsubset : ({p, q, r} : Set ℝ²) ⊆
      (AffineSubspace.perpBisector a b : Set ℝ²) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hp'.2
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hq'.2
    · exact AffineSubspace.mem_perpBisector_iff_dist_eq.mpr hr'.2
  have hcol := (perp_bisector_collinear hab).subset hsubset
  exact not_collinear_of_three hA hp'.1 hq'.1 hr'.1 hpq hpr hqr hcol

/-- A double count of ordered target pairs shows that a nonempty convex
counterexample would have at least seven points. -/
theorem seven_le_card_of_four_property {A : Finset ℝ²}
    (hne : A.Nonempty) (hA : ConvexIndep (A : Set ℝ²))
    (hall : HasNEquidistantProperty 4 A) : 7 ≤ A.card := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  have hsize : 5 ≤ A.card := card_lower_bound_at hp₀ (hall p₀ hp₀)
  have ex (p : ℝ²) (hp : p ∈ A) :
      ∃ S : Finset ℝ², S ⊆ A ∧ S.card = 4 ∧
        ∃ r : ℝ, ∀ q ∈ S, dist p q = r := by
    obtain ⟨r, hr, hfour⟩ := hall p hp
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hfour
    refine ⟨S, hSsub.trans (Finset.filter_subset _ _), hScard, r, ?_⟩
    intro q hq
    exact (Finset.mem_filter.mp (hSsub hq)).2
  let S (p : ℝ²) : Finset ℝ² :=
    if hp : p ∈ A then Classical.choose (ex p hp) else ∅
  have hS (p : ℝ²) (hp : p ∈ A) :
      S p ⊆ A ∧ (S p).card = 4 ∧ ∃ r : ℝ, ∀ q ∈ S p, dist p q = r := by
    simpa only [S, dif_pos hp] using Classical.choose_spec (ex p hp)
  have row (p : ℝ²) (hp : p ∈ A) :
      (∑ t ∈ A.offDiag, if t.1 ∈ S p ∧ t.2 ∈ S p then (1 : ℕ) else 0) = 12 := by
    rw [Finset.sum_boole]
    have hf : A.offDiag.filter (fun t ↦ t.1 ∈ S p ∧ t.2 ∈ S p) = (S p).offDiag := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨_, _, hne⟩, h1, h2⟩
        exact ⟨h1, h2, hne⟩
      · rintro ⟨h1, h2, hne⟩
        exact ⟨⟨(hS p hp).1 h1, (hS p hp).1 h2, hne⟩, h1, h2⟩
    rw [hf, Finset.offDiag_card, (hS p hp).2.1]
    norm_num
  have column (t : ℝ² × ℝ²) (ht : t ∈ A.offDiag) :
      (∑ p ∈ A, if t.1 ∈ S p ∧ t.2 ∈ S p then (1 : ℕ) else 0) ≤ 2 := by
    rw [Finset.sum_boole]
    have htne : t.1 ≠ t.2 := (Finset.mem_offDiag.mp ht).2.2
    have hsubset : (A.filter fun p ↦ t.1 ∈ S p ∧ t.2 ∈ S p) ⊆
        A.filter (fun p ↦ dist p t.1 = dist p t.2) := by
      intro p hp
      obtain ⟨hpA, h1, h2⟩ := Finset.mem_filter.mp hp
      obtain ⟨r, hr⟩ := (hS p hpA).2.2
      exact Finset.mem_filter.mpr ⟨hpA, (hr t.1 h1).trans (hr t.2 h2).symm⟩
    exact (Finset.card_le_card hsubset).trans (equidistant_centres_card_le_two hA htne)
  have hcount : A.card * 12 ≤ A.offDiag.card * 2 := by
    calc
      A.card * 12 = ∑ p ∈ A, ∑ t ∈ A.offDiag,
          if t.1 ∈ S p ∧ t.2 ∈ S p then (1 : ℕ) else 0 := by
        symm
        exact Finset.sum_const_nat row
      _ = ∑ t ∈ A.offDiag, ∑ p ∈ A,
          if t.1 ∈ S p ∧ t.2 ∈ S p then (1 : ℕ) else 0 := Finset.sum_comm
      _ ≤ ∑ _t ∈ A.offDiag, (2 : ℕ) := Finset.sum_le_sum column
      _ = A.offDiag.card * 2 := Finset.sum_const_nat (fun _ _ ↦ rfl)
  by_contra hlt
  have hn : A.card ≤ 6 := by omega
  have hsq : A.card ≤ A.card * A.card := by nlinarith
  have hcard : A.offDiag.card + A.card = A.card * A.card := by
    rw [Finset.offDiag_card, Nat.sub_add_cancel hsq]
  have hmul : A.card * A.card ≤ A.card * 6 := Nat.mul_le_mul_left A.card hn
  nlinarith

/-- A kernel-checked partial instance of Erdős 97 for at most six points. -/
theorem no_four_property_card_le_six {A : Finset ℝ²}
    (hne : A.Nonempty) (hA : ConvexIndep (A : Set ℝ²))
    (hsmall : A.card ≤ 6) : ¬ HasNEquidistantProperty 4 A := by
  intro h
  have hlarge := seven_le_card_of_four_property hne hA h
  omega

#print axioms no_four_property_card_le_six
#print axioms seven_le_card_of_four_property
#print axioms not_collinear_of_three
#print axioms perp_bisector_collinear
#print axioms equidistant_centres_card_le_two
#print axioms card_lower_bound_at
#print axioms circle_filter_card_le_two
#print axioms no_three_at_of_cospherical
#print axioms no_four_property_of_cospherical
#print axioms no_four_property_of_cospherical_erase

end Erdos97.CounterexampleWork
