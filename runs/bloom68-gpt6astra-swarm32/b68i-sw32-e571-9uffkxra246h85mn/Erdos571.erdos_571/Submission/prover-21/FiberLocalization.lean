import FormalConjecturesUtil

/-! Density localization for finite path-witness families. -/

open Finset

namespace Erdos571.Support15

open scoped Classical in
/-- Select a fiber with at least the average cardinality, without division. -/
theorem exists_fiber_card_mul_ge {P C : Type*}
    (s : Finset P) (center : P → C) (hs : s.Nonempty) :
    ∃ z ∈ s.image center,
      (s.filter fun p => center p = z).Nonempty ∧
      s.card ≤ (s.image center).card * (s.filter fun p => center p = z).card := by
  classical
  obtain ⟨z, hz, hmax⟩ := (s.image center).exists_max_image
    (fun z => (s.filter fun p => center p = z).card) (hs.image center)
  refine ⟨z, hz, ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    exact ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
  · calc
      s.card = ∑ z ∈ s.image center, (s.filter fun p => center p = z).card :=
        card_eq_sum_card_image center s
      _ ≤ ∑ _z ∈ s.image center, (s.filter fun p => center p = z).card :=
        sum_le_sum fun y hy => hmax y hy
      _ = _ := by simp

open scoped Classical in
/-- Retain many starting points, each of which accounts for a positive fraction
of a finite witness family. Bounded endpoint-pair fibers turn many witnesses
into many distinct endpoints. All bounds are division-free natural inequalities. -/
theorem exists_large_start_set {P X Y : Type*}
    (s : Finset P) (start : P → X) (finish : P → Y) (A D M : ℕ)
    (hA : (s.image start).card ≤ A)
    (hD : ∀ x, (s.filter fun p => start p = x).card ≤ D)
    (hM : ∀ x y, (s.filter fun p => start p = x ∧ finish p = y).card ≤ M) :
    ∃ t : Finset X, t ⊆ s.image start ∧
      s.card ≤ 2 * D * t.card ∧
      ∀ x ∈ t, s.card ≤ 2 * A * M * ((s.filter fun p => start p = x).image finish).card := by
  classical
  by_cases hs : s = ∅
  · subst s
    exact ⟨∅, by simp, by simp, by simp⟩
  have hsne : s.Nonempty := nonempty_iff_ne_empty.mpr hs
  have hApos : 0 < A := lt_of_lt_of_le (card_pos.mpr (hsne.image start)) hA
  let w (x : X) := (s.filter fun p => start p = x).card
  let good (x : X) := s.card ≤ 2 * A * w x
  let t := (s.image start).filter good
  let u := (s.image start).filter fun x => ¬ good x
  have hts : t ⊆ s.image start := filter_subset _ _
  have hus : u ⊆ s.image start := filter_subset _ _
  have hsum : (∑ x ∈ t, w x) + (∑ x ∈ u, w x) = s.card := by
    rw [card_eq_sum_card_image start s]
    exact sum_filter_add_sum_filter_not (s.image start) good w
  have hulow : 2 * A * (∑ x ∈ u, w x) ≤ A * s.card := by
    calc
      2 * A * (∑ x ∈ u, w x) = ∑ x ∈ u, 2 * A * w x := mul_sum _ _ _
      _ ≤ ∑ _x ∈ u, s.card := by
        apply sum_le_sum
        intro x hx
        exact (lt_of_not_ge (mem_filter.mp hx).2).le
      _ = u.card * s.card := by simp
      _ ≤ A * s.card := Nat.mul_le_mul_right _ ((card_le_card hus).trans hA)
  have hu : 2 * (∑ x ∈ u, w x) ≤ s.card := by
    apply Nat.le_of_mul_le_mul_left (c := A) _ hApos
    nlinarith [hulow]
  have htg : (∑ x ∈ t, w x) ≤ D * t.card := by
    calc
      ∑ x ∈ t, w x ≤ ∑ _x ∈ t, D := sum_le_sum fun x _ => hD x
      _ = _ := by simp [Nat.mul_comm]
  refine ⟨t, hts, ?_, ?_⟩
  · nlinarith
  · intro x hx
    have hw : w x ≤ M * ((s.filter fun p => start p = x).image finish).card := by
      apply card_le_mul_card_image (f := finish) _ M
      intro y hy
      simpa only [filter_filter] using hM x y
    have hgood : s.card ≤ 2 * A * w x := (mem_filter.mp hx).2
    calc
      s.card ≤ 2 * A * w x := hgood
      _ ≤ 2 * A * (M * ((s.filter fun p => start p = x).image finish).card) :=
        Nat.mul_le_mul_left _ hw
      _ = _ := by ring

open scoped Classical in
/-- Localize a nonempty three-coordinate witness family at one center. The
remaining starting points are numerous and each has many related endpoints.
This is the combinatorial localization step for bad admissible paths. -/
theorem exists_local_dense_relation {P C X Y : Type*}
    (s : Finset P) (center : P → C) (start : P → X) (finish : P → Y)
    (R : X → Y → Prop) (A D M : ℕ) (hs : s.Nonempty)
    (hR : ∀ p ∈ s, R (start p) (finish p))
    (hA : ∀ z, ((s.filter fun p => center p = z).image start).card ≤ A)
    (hD : ∀ z x, ((s.filter fun p => center p = z).filter fun p => start p = x).card ≤ D)
    (hM : ∀ z x y, ((s.filter fun p => center p = z).filter
      fun p => start p = x ∧ finish p = y).card ≤ M) :
    ∃ z ∈ s.image center, ∃ t : Finset X,
      t ⊆ (s.filter fun p => center p = z).image start ∧
      (s.filter fun p => center p = z).Nonempty ∧
      s.card ≤ 2 * (s.image center).card * D * t.card ∧
      ∀ x ∈ t, s.card ≤ 2 * (s.image center).card * A * M *
        (((s.filter fun p => center p = z).image finish).filter fun y => R x y).card := by
  classical
  obtain ⟨z, hz, hzpos, hmass⟩ := exists_fiber_card_mul_ge s center hs
  let sz := s.filter fun p => center p = z
  obtain ⟨t, hts, htcard, hneighbor⟩ :=
    exists_large_start_set sz start finish A D M (hA z) (hD z) (hM z)
  refine ⟨z, hz, t, hts, hzpos, ?_, ?_⟩
  · calc
      s.card ≤ (s.image center).card * sz.card := hmass
      _ ≤ (s.image center).card * (2 * D * t.card) :=
        Nat.mul_le_mul_left _ htcard
      _ = _ := by ring
  · intro x hx
    have hsub : (sz.filter fun p => start p = x).image finish ⊆
        (sz.image finish).filter fun y => R x y := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      obtain ⟨hpsz, hpx⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_image_of_mem finish hpsz, ?_⟩
      simpa only [hpx] using hR p (mem_filter.mp hpsz).1
    calc
      s.card ≤ (s.image center).card * sz.card := hmass
      _ ≤ (s.image center).card *
          (2 * A * M * ((sz.filter fun p => start p = x).image finish).card) :=
        Nat.mul_le_mul_left _ (hneighbor x hx)
      _ ≤ (s.image center).card *
          (2 * A * M * ((sz.image finish).filter fun y => R x y).card) := by
        gcongr
      _ = _ := by ring

end Erdos571.Support15
