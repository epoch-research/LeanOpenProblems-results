import FormalConjecturesUtil

/-!
# Verified special cases of Erdős Problem 97

Two-circle intersection and finite-set counting rule out the four-equidistant
property for any nonempty planar set of at most six points. Two-circle intersection
also bounds every radial multiplicity by two for concyclic sets of any cardinality.
These results do not prove the unrestricted convex-position conjecture.
-/

open EuclideanGeometry

namespace Erdos97

/-- Two circles with distinct centres have at most two common points in the plane. -/
lemma common_circle_points_card_le_two
    {S : Finset ℝ²} {p q : ℝ²} {r s : ℝ}
    (hpq : p ≠ q)
    (hp : ∀ x ∈ S, dist p x = r)
    (hq : ∀ x ∈ S, dist q x = s) : S.card ≤ 2 := by
  classical
  by_contra h
  have hlt : 2 < S.card := by omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hlt
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have heq := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hdim hpq hab
    (by simpa only [dist_comm] using hp a ha)
    (by simpa only [dist_comm] using hp b hb)
    (by simpa only [dist_comm] using hp c hc)
    (by simpa only [dist_comm] using hq a ha)
    (by simpa only [dist_comm] using hq b hb)
    (by simpa only [dist_comm] using hq c hc)
  rcases heq with hca | hcb
  · exact hac hca.symm
  · exact hbc hcb.symm

/-- At a point of a concyclic planar set, each positive distance occurs at most twice. -/
lemma circle_filter_card_le_two_of_cospherical
    (A : Finset ℝ²) (hA : Cospherical (A : Set ℝ²))
    {p : ℝ²} (hp : p ∈ A) {r : ℝ} (hr : 0 < r) :
    (A.filter fun q ↦ dist p q = r).card ≤ 2 := by
  classical
  obtain ⟨o, R, ho⟩ := hA
  by_cases hpo : p = o
  · subst o
    have hR : R = 0 := by simpa using (ho p hp).symm
    have hempty : (A.filter fun q ↦ dist p q = r) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx hxr
      have hxzero : dist p x = 0 := by simpa [hR, dist_comm] using ho x hx
      linarith
    simp [hempty]
  · apply common_circle_points_card_le_two (p := p) (q := o)
      (r := r) (s := R) hpo
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      simpa only [dist_comm] using ho x (Finset.mem_filter.mp hx).1

/-- The four-equidistant property is impossible for at most six planar points.
This small-cardinality result does not require convex independence. -/
theorem no_four_equidistant_of_card_le_six
    (A : Finset ℝ²) (hA : A.Nonempty) (hcard : A.card ≤ 6) :
    ¬ (∀ p ∈ A, ∃ r : ℝ, 0 < r ∧ 4 ≤ (A.filter fun q ↦ dist p q = r).card) := by
  classical
  intro hall
  have hchoose : ∀ p : A, ∃ S : Finset ℝ²,
      S ⊆ A ∧ S.card = 4 ∧ (p : ℝ²) ∉ S ∧
        ∃ r : ℝ, ∀ q ∈ S, dist (p : ℝ²) q = r := by
    intro p
    obtain ⟨r, hr, hc⟩ := hall p p.property
    obtain ⟨S, hS, hcS⟩ := Finset.exists_subset_card_eq hc
    refine ⟨S, ?_, hcS, ?_, r, ?_⟩
    · exact hS.trans (Finset.filter_subset _ _)
    · intro hp
      have heq := (Finset.mem_filter.mp (hS hp)).2
      simp only [dist_self] at heq
      linarith
    · intro q hq
      exact (Finset.mem_filter.mp (hS hq)).2
  choose S hsub hsize hnot r hdist using hchoose
  have hinter : ∀ p q : A, p ≠ q → (S p ∩ S q).card ≤ 2 := by
    intro p q hpq
    apply common_circle_points_card_le_two (p := (p : ℝ²)) (q := (q : ℝ²))
      (r := r p) (s := r q)
    · exact fun h ↦ hpq (Subtype.ext h)
    · intro x hx
      exact hdist p x (Finset.mem_inter.mp hx).1
    · intro x hx
      exact hdist q x (Finset.mem_inter.mp hx).2
  have hunion : ∀ p q : A, p ≠ q → S p ∪ S q = A := by
    intro p q hpq
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset (hsub p) (hsub q))
    have hi := hinter p q hpq
    have hc := Finset.card_union_add_card_inter (S p) (S q)
    rw [hsize p, hsize q] at hc
    omega
  obtain ⟨q₀, hq₀⟩ := hA
  let q : A := ⟨q₀, hq₀⟩
  have herase : A.erase (q : ℝ²) ⊆ S q := by
    intro x hx
    obtain ⟨hxq, hxA⟩ := Finset.mem_erase.mp hx
    let p : A := ⟨x, hxA⟩
    have hpq : p ≠ q := by
      intro heq
      exact hxq (congrArg Subtype.val heq)
    have hxU : x ∈ S p ∪ S q := by rw [hunion p q hpq]; exact hxA
    rcases Finset.mem_union.mp hxU with hxp | hxq'
    · exact False.elim (hnot p hxp)
    · exact hxq'
  have hsmall := Finset.card_le_card herase
  rw [Finset.card_erase_of_mem q.property, hsize q] at hsmall
  have hSne : (S q).Nonempty := Finset.card_pos.mp (by rw [hsize q]; decide)
  obtain ⟨p₀, hp₀⟩ := hSne
  let p : A := ⟨p₀, hsub q hp₀⟩
  have hpq : p ≠ q := by
    intro heq
    have hval : p₀ = (q : ℝ²) := congrArg Subtype.val heq
    exact hnot q (hval ▸ hp₀)
  have hi := hinter p q hpq
  have hc := Finset.card_union_add_card_inter (S p) (S q)
  rw [hunion p q hpq, hsize p, hsize q] at hc
  omega

end Erdos97
