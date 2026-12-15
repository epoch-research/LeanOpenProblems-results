import Submission.Spec
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Partial results for Erdős problem 104

This file formalizes finiteness and an elementary quadratic upper bound, and shows that the
specified little-o statement is equivalent to the uniform epsilon formulation.  It does not claim
or prove the required subquadratic estimate.  Its lemmas do not use either sorry in Spec.lean.
-/

open scoped EuclideanGeometry
open EuclideanGeometry
open Set

namespace Erdos104Research


/-- Centers of unit circles through two distinct points form a set of size at most two. -/
theorem pair_centers_small (p q : ℝ²) (hpq : p ≠ q) :
    {c : ℝ² | dist c p = 1 ∧ dist c q = 1}.Finite ∧
    {c : ℝ² | dist c p = 1 ∧ dist c q = 1}.ncard ≤ 2 := by
  classical
  let T : Set ℝ² := {c : ℝ² | dist c p = 1 ∧ dist c q = 1}
  by_cases h : T.Subsingleton
  · have ht : T.ncard ≤ 1 := (Set.ncard_le_one h.finite).2 h
    exact ⟨h.finite, ht.trans (by omega)⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp h
    have subset : T ⊆ ({a, b} : Set ℝ²) := by
      intro c hc
      have hc' : c = a ∨ c = b :=
        eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
          (V := ℝ²) (P := ℝ²) finrank_euclideanSpace_fin hpq hab
          ha.1 hb.1 hc.1 ha.2 hb.2 hc.2
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hc'
    have hf : T.Finite := (Set.toFinite ({a,b} : Set ℝ²)).subset subset
    exact ⟨hf, (Set.ncard_le_ncard subset (Set.toFinite _)).trans (by simp [hab])⟩

noncomputable def pairCircles (p q : ℝ²) : Set (Sphere ℝ²) :=
  (fun c => (⟨c, 1⟩ : Sphere ℝ²)) '' {c : ℝ² | dist c p = 1 ∧ dist c q = 1}

lemma pairCircles_small (p q : ℝ²) (hpq : p ≠ q) :
    (pairCircles p q).Finite ∧ (pairCircles p q).ncard ≤ 2 := by
  have hc := pair_centers_small p q hpq
  constructor
  · exact hc.1.image _
  · exact (Set.ncard_image_le hc.1).trans hc.2

lemma mem_pairCircles {p q : ℝ²} {s : Sphere ℝ²}
    (h : s.radius = 1) (hp : p ∈ s) (hq : q ∈ s) : s ∈ pairCircles p q := by
  refine ⟨s.center, ⟨?_, ?_⟩, ?_⟩
  · simpa [dist_comm, mem_sphere, h] using hp
  · simpa [dist_comm, mem_sphere, h] using hq
  · exact Sphere.ext rfl h.symm

noncomputable def richSet (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

open Classical in
noncomputable def circleUnion (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  ⋃ pair ∈ P.offDiag, pairCircles pair.1 pair.2

lemma circleUnion_finite (P : Finset ℝ²) : (circleUnion P).Finite := by
  classical
  apply P.offDiag.finite_toSet.biUnion
  intro pair hpair
  have hne : pair.1 ≠ pair.2 := (Finset.mem_offDiag.mp hpair).2.2
  exact (pairCircles_small _ _ hne).1

lemma rich_subset_circleUnion (P : Finset ℝ²) : richSet P ⊆ circleUnion P := by
  classical
  intro s hs
  have hfin : {p ∈ (P : Set ℝ²) | p ∈ s}.Finite :=
    P.finite_toSet.subset (by intro p hp; exact hp.1)
  obtain ⟨p, hp, q, hq, hpq⟩ := (Set.one_lt_ncard hfin).1 (by
    have := hs.2
    omega)
  apply Set.mem_iUnion.2
  refine ⟨(p,q), Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
  · exact Finset.mem_offDiag.mpr ⟨hp.1, hq.1, hpq⟩
  · exact mem_pairCircles hs.1 hp.2 hq.2

lemma richSet_finite (P : Finset ℝ²) : (richSet P).Finite :=
  (circleUnion_finite P).subset (rich_subset_circleUnion P)

lemma weak_quadratic_bound (P : Finset ℝ²) :
    Erdos104.unitCircleCount P ≤ 2 * (P.card * P.card - P.card) := by
  classical
  change (richSet P).ncard ≤ _
  calc
    (richSet P).ncard ≤ (circleUnion P).ncard :=
      Set.ncard_le_ncard (rich_subset_circleUnion P) (circleUnion_finite P)
    _ ≤ ∑ pair ∈ P.offDiag, (pairCircles pair.1 pair.2).ncard :=
      Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _pair ∈ P.offDiag, 2 := by
      apply Finset.sum_le_sum
      intro pair hpair
      exact (pairCircles_small _ _ (Finset.mem_offDiag.mp hpair).2.2).2
    _ = 2 * (P.card * P.card - P.card) := by simp [Finset.offDiag_card, mul_comm]


noncomputable def richFinset (P : Finset ℝ²) : Finset (Sphere ℝ²) :=
  (richSet_finite P).toFinset

lemma mem_richFinset (P : Finset ℝ²) (s : Sphere ℝ²) :
    s ∈ richFinset P ↔ s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard := by
  simp [richFinset, richSet]

lemma card_richFinset (P : Finset ℝ²) : (richFinset P).card = Erdos104.unitCircleCount P := by
  exact (Set.ncard_eq_toFinset_card (richSet P) (richSet_finite P)).symm

noncomputable def pairIncidence (s : Sphere ℝ²) (pair : ℝ² × ℝ²) : Prop :=
  pair.1 ∈ s ∧ pair.2 ∈ s

open Classical in
lemma incidence_above_eq_offDiag (P : Finset ℝ²) (s : Sphere ℝ²) :
    P.offDiag.bipartiteAbove pairIncidence s = (P.filter (fun p => p ∈ s)).offDiag := by
  classical
  ext ⟨a,b⟩
  simp only [Finset.mem_bipartiteAbove, Finset.mem_offDiag, Finset.mem_filter,
    pairIncidence]
  tauto

lemma strong_quadratic_bound (P : Finset ℝ²) :
    3 * Erdos104.unitCircleCount P ≤ P.card * P.card - P.card := by
  classical
  have upper : ∀ pair ∈ P.offDiag,
      ((richFinset P).bipartiteBelow pairIncidence pair).card ≤ 2 := by
    intro pair hpair
    have hne : pair.1 ≠ pair.2 := (Finset.mem_offDiag.mp hpair).2.2
    have hsub : (((richFinset P).bipartiteBelow pairIncidence pair : Finset (Sphere ℝ²)) : Set (Sphere ℝ²))
        ⊆ pairCircles pair.1 pair.2 := by
      intro s hs
      have hx : s ∈ richFinset P ∧ pairIncidence s pair := by
        simpa only [Finset.mem_coe, Finset.mem_bipartiteBelow] using hs
      exact mem_pairCircles ((mem_richFinset P s).1 hx.1).1 hx.2.1 hx.2.2
    have hc := Set.ncard_le_ncard hsub (pairCircles_small _ _ hne).1
    have hc2 := hc.trans (pairCircles_small _ _ hne).2
    rw [Set.ncard_coe_finset] at hc2
    exact hc2
  have lower : ∀ s ∈ richFinset P,
      6 ≤ (P.offDiag.bipartiteAbove pairIncidence s).card := by
    intro s hs
    have hc : 3 ≤ (P.filter (fun p => p ∈ s)).card := by
      have heq : ({p ∈ (P : Set ℝ²) | p ∈ s} : Set ℝ²) =
          ((P.filter (fun p => p ∈ s)) : Set ℝ²) := by ext p; simp
      have hnt := ((mem_richFinset P s).1 hs).2
      rw [heq, Set.ncard_coe_finset] at hnt
      exact hnt
    rw [incidence_above_eq_offDiag, Finset.offDiag_card]
    let k := (P.filter (fun p => p ∈ s)).card
    change 6 ≤ k * k - k
    have hmul : k ≤ k * k := by nlinarith
    have hsub : k * k - k + k = k * k := Nat.sub_add_cancel hmul
    nlinarith
  have h := Finset.card_mul_le_card_mul pairIncidence lower upper
  rw [card_richFinset, Finset.offDiag_card] at h
  omega

/-- If all points lie on one circle, the only qualifying unit circle is that circle. -/
lemma unitCircleCount_le_one_of_contained (P : Finset ℝ²) (t : Sphere ℝ²)
    (hP : ∀ p ∈ P, p ∈ t) : Erdos104.unitCircleCount P ≤ 1 := by
  classical
  change (richSet P).ncard ≤ 1
  have hsub : richSet P ⊆ {t} := by
    intro s hs
    have hfin : {p ∈ (P : Set ℝ²) | p ∈ s}.Finite :=
      P.finite_toSet.subset (by intro p hp; exact hp.1)
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      (Set.two_lt_ncard_iff hfin).1 (by have := hs.2; omega)
    have heq : s = t := by
      by_contra hne
      have hc' : c = a ∨ c = b :=
        eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
          (V := ℝ²) (P := ℝ²) finrank_euclideanSpace_fin hne hab
          ha.2 hb.2 hc.2 (hP a ha.1) (hP b hb.1) (hP c hc.1)
      exact hc'.elim (fun h => hac h.symm) (fun h => hbc h.symm)
    simpa only [Set.mem_singleton_iff] using heq
  simpa using Set.ncard_le_ncard hsub (Set.toFinite ({t} : Set (Sphere ℝ²)))

open Classical in
/-- If every circle in a finite family has at least `k` points, pair-counting gives the
    reciprocal-square improvement in `k`. -/
lemma family_pair_bound (P : Finset ℝ²) (C : Finset (Sphere ℝ²)) (k : ℕ)
    (hC : ∀ s ∈ C, s.radius = 1 ∧ k ≤ (P.filter (fun p => p ∈ s)).card) :
    C.card * (k * k - k) ≤ 2 * (P.card * P.card - P.card) := by
  classical
  have upper : ∀ pair ∈ P.offDiag, (C.bipartiteBelow pairIncidence pair).card ≤ 2 := by
    intro pair hpair
    have hne : pair.1 ≠ pair.2 := (Finset.mem_offDiag.mp hpair).2.2
    have hsub : ((C.bipartiteBelow pairIncidence pair : Finset (Sphere ℝ²)) : Set (Sphere ℝ²))
        ⊆ pairCircles pair.1 pair.2 := by
      intro s hs
      have hx : s ∈ C ∧ pairIncidence s pair := by
        simpa only [Finset.mem_coe, Finset.mem_bipartiteBelow] using hs
      exact mem_pairCircles (hC s hx.1).1 hx.2.1 hx.2.2
    have hc := (Set.ncard_le_ncard hsub (pairCircles_small _ _ hne).1).trans
      (pairCircles_small _ _ hne).2
    rw [Set.ncard_coe_finset] at hc
    exact hc
  have lower : ∀ s ∈ C, k * k - k ≤ (P.offDiag.bipartiteAbove pairIncidence s).card := by
    intro s hs
    rw [incidence_above_eq_offDiag, Finset.offDiag_card]
    have hk := (hC s hs).2
    have hm := Nat.mul_le_mul hk (Nat.sub_le_sub_right hk 1)
    simpa only [Nat.mul_sub_one] using hm
  have h := Finset.card_mul_le_card_mul pairIncidence lower upper
  simpa [Finset.offDiag_card, mul_comm] using h

lemma possible_bdd (n : ℕ) : BddAbove (Erdos104.possibleUnitCircleCounts n) := by
  refine ⟨2 * (n * n - n), ?_⟩
  intro k hk
  rcases hk with ⟨P, hcard, rfl⟩
  simpa [hcard] using weak_quadratic_bound P

lemma possible_nonempty (n : ℕ) : (Erdos104.possibleUnitCircleCounts n).Nonempty := by
  obtain ⟨P, hcard⟩ := Infinite.exists_subset_card_eq ℝ² n
  exact ⟨Erdos104.unitCircleCount P, P, hcard, rfl⟩

lemma max_attained (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ Erdos104.unitCircleCount P = Erdos104.maxUnitCircleCount n := by
  exact Nat.sSup_mem (possible_nonempty n) (possible_bdd n)

/-- The unconditional estimate is quadratic and therefore does not prove the target little-o. -/
lemma max_quadratic_bound (n : ℕ) :
    3 * Erdos104.maxUnitCircleCount n ≤ n * n - n := by
  obtain ⟨P, hc, hcnt⟩ := max_attained n
  simpa [hc, hcnt] using strong_quadratic_bound P

/-- Precisely the uniform epsilon formulation of the Erdős conjecture. -/
lemma uniform_iff_littleO :
    ((fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ P : Finset ℝ², P.card = n →
      (Erdos104.unitCircleCount P : ℝ) ≤ ε * (n : ℝ)^2 := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Asymptotics.isLittleO_iff.mp h) hε)
    refine ⟨N, fun n hn P hc => ?_⟩
    have hbound : (Erdos104.maxUnitCircleCount n : ℝ) ≤ ε * (n : ℝ)^2 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)^2)] using hN n hn
    have hs : Erdos104.unitCircleCount P ≤ Erdos104.maxUnitCircleCount n :=
      le_csSup (possible_bdd n) ⟨P, hc, rfl⟩
    exact (Nat.cast_le.mpr hs).trans hbound
  · intro h
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    apply Filter.eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨P, hc, hcnt⟩ := max_attained n
    have hb := hN n hn P hc
    rw [hcnt] at hb
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)^2)] using hb




end Erdos104Research
