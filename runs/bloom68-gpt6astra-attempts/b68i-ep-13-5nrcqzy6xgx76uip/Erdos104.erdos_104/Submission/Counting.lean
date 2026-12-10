import FormalConjecturesUtil

/-!
# Counting helpers for Erdős problem 104

These lemmas are independent of `Submission.Spec`. A qualifying circle has radius one
and contains at least three points of a given finite configuration. Three distinct common
points determine a circle, which first gives finiteness. We then double-count incidences
between qualifying circles and unordered pairs of points: each circle contributes at least
three pairs, and each pair belongs to at most two unit circles.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104Aux

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The unit circles containing at least three points of `P`. -/
def qualifying (P : Finset E) : Set (Sphere E) :=
  {s | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set E) | p ∈ s}.ncard}

/-- Two circles in the plane with three distinct common points are equal. -/
lemma eq_of_three_shared (s t : Sphere E) (a b c : E)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (has : a ∈ s) (hbs : b ∈ s) (hcs : c ∈ s)
    (hat : a ∈ t) (hbt : b ∈ t) (hct : c ∈ t) : s = t := by
  by_contra hst
  have h := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (V := E) (by simp [E]) hst hab has hbs hcs hat hbt hct
  exact h.elim (fun h => hac h.symm) (fun h => hbc h.symm)

/-- A qualifying circle has an ordered triple of distinct points of `P` on it. -/
lemma exists_three_point_witness (P : Finset E) (s : qualifying P) :
    ∃ w : P × P × P,
      (w.1 : E) ≠ w.2.1 ∧ (w.1 : E) ≠ w.2.2 ∧ (w.2.1 : E) ≠ w.2.2 ∧
      (w.1 : E) ∈ s.val ∧ (w.2.1 : E) ∈ s.val ∧ (w.2.2 : E) ∈ s.val := by
  have hfin : {p ∈ (P : Set E) | p ∈ s.val}.Finite :=
    P.finite_toSet.subset (by intro x hx; exact hx.1)
  have hcard : 2 < {p ∈ (P : Set E) | p ∈ s.val}.ncard := by
    have := s.property.2
    omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff hfin).1 hcard
  exact ⟨(⟨a, ha.1⟩, ⟨b, hb.1⟩, ⟨c, hc.1⟩), hab, hac, hbc, ha.2, hb.2, hc.2⟩

/-- Choose a triple witnessing that a circle qualifies. -/
noncomputable def three_point_witness (P : Finset E) (s : qualifying P) : P × P × P :=
  Classical.choose (exists_three_point_witness P s)

/-- The chosen triples distinguish qualifying circles, by uniqueness through three points. -/
lemma three_point_witness_injective (P : Finset E) :
    Function.Injective (three_point_witness P) := by
  intro s t h
  have hs := Classical.choose_spec (exists_three_point_witness P s)
  have ht := Classical.choose_spec (exists_three_point_witness P t)
  change (three_point_witness P s).1.val ≠ (three_point_witness P s).2.1.val ∧
    (three_point_witness P s).1.val ≠ (three_point_witness P s).2.2.val ∧
    (three_point_witness P s).2.1.val ≠ (three_point_witness P s).2.2.val ∧
    (three_point_witness P s).1.val ∈ s.val ∧ (three_point_witness P s).2.1.val ∈ s.val ∧
    (three_point_witness P s).2.2.val ∈ s.val at hs
  change (three_point_witness P t).1.val ≠ (three_point_witness P t).2.1.val ∧
    (three_point_witness P t).1.val ≠ (three_point_witness P t).2.2.val ∧
    (three_point_witness P t).2.1.val ≠ (three_point_witness P t).2.2.val ∧
    (three_point_witness P t).1.val ∈ t.val ∧ (three_point_witness P t).2.1.val ∈ t.val ∧
    (three_point_witness P t).2.2.val ∈ t.val at ht
  rw [← h] at ht
  apply Subtype.ext
  exact eq_of_three_shared _ _ _ _ _ hs.1 hs.2.1 hs.2.2.1
    hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
    ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2

/-- A finite configuration has only finitely many qualifying circles. -/
lemma qualifying_finite (P : Finset E) : (qualifying P).Finite := by
  have : Finite (qualifying P) :=
    Finite.of_injective (three_point_witness P) (three_point_witness_injective P)
  exact Set.toFinite _

/-- The injection into ordered triples gives a preliminary cubic bound. -/
lemma qualifying_ncard_le_cube (P : Finset E) : (qualifying P).ncard ≤ P.card ^ 3 := by
  have := Nat.card_le_card_of_injective
    (three_point_witness P) (three_point_witness_injective P)
  simpa [Set.ncard, Nat.card_eq_fintype_card, pow_succ, Nat.mul_assoc] using this

/-- A finite family of unit circles through two distinct points has size at most two.

Their centers lie at distance one from each of the two points. The two-circle intersection
lemma applied to these centers leaves at most two possibilities; a center and the fixed
radius determine the circle.
-/
lemma card_unit_spheres_through_pair_le_two (S : Finset (Sphere E)) (a b : E)
    (hab : a ≠ b) (hS : ∀ s ∈ S, s.radius = 1 ∧ a ∈ s ∧ b ∈ s) : S.card ≤ 2 := by
  by_contra hcard
  obtain ⟨s, t, u, hs, ht, hu, hst, hsu, htu⟩ :=
    Finset.two_lt_card_iff.1 (show 2 < S.card by omega)
  obtain ⟨hsr, has, hbs⟩ := hS s hs
  obtain ⟨htr, hat, hbt⟩ := hS t ht
  obtain ⟨hur, hau, hbu⟩ := hS u hu
  have hcenters : s.center ≠ t.center := (Sphere.center_ne_iff_ne_of_mem has hat).2 hst
  have h := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V := E) (by simp [E])
    hab hcenters
    ((mem_sphere'.1 has).trans hsr) ((mem_sphere'.1 hat).trans htr)
    ((mem_sphere'.1 hau).trans hur) ((mem_sphere'.1 hbs).trans hsr)
    ((mem_sphere'.1 hbt).trans htr) ((mem_sphere'.1 hbu).trans hur)
  rcases h with h | h
  · exact hsu ((Sphere.center_eq_iff_eq_of_mem hau has).1 h).symm
  · exact htu ((Sphere.center_eq_iff_eq_of_mem hau hat).1 h).symm

/-- Double-counting circle/pair incidences gives `3 * circles ≤ 2 * pairs`. -/
lemma qualifying_ncard_mul_three_le (P : Finset E) :
    (qualifying P).ncard * 3 ≤ P.card.choose 2 * 2 := by
  classical
  let r : Sphere E → Finset E → Prop := fun s q => ∀ p ∈ q, p ∈ s
  rw [Set.ncard_eq_toFinset_card _ (qualifying_finite P), ← Finset.card_powersetCard]
  apply Finset.card_mul_le_card_mul r
  · -- At least three points on a circle give at least `choose 3 2 = 3` pairs.
    intro s hs
    have hs' : s ∈ qualifying P := ((qualifying_finite P).mem_toFinset).mp hs
    let T := P.filter (fun p => p ∈ s)
    have hT : 3 ≤ T.card := by
      simpa only [T, ← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_coe] using hs'.2
    have hsub : T.powersetCard 2 ⊆ (P.powersetCard 2).bipartiteAbove r s := by
      intro q hq
      obtain ⟨hqT, hq2⟩ := Finset.mem_powersetCard.mp hq
      refine (Finset.mem_bipartiteAbove r).mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hq2⟩, ?_⟩
      · exact hqT.trans (Finset.filter_subset _ _)
      · intro p hp
        exact (Finset.mem_filter.mp (hqT hp)).2
    calc
      3 = Nat.choose 3 2 := by decide
      _ ≤ Nat.choose T.card 2 := Nat.choose_le_choose 2 hT
      _ = (T.powersetCard 2).card := (Finset.card_powersetCard _ _).symm
      _ ≤ ((P.powersetCard 2).bipartiteAbove r s).card := Finset.card_le_card hsub
  · -- Conversely, a fixed unordered pair lies on at most two unit circles.
    intro q hq
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hq).2
    apply card_unit_spheres_through_pair_le_two _ a b hab
    intro s hs
    obtain ⟨hs, hsq⟩ := (Finset.mem_bipartiteBelow r).mp hs
    exact ⟨(((qualifying_finite P).mem_toFinset).mp hs).1, hsq a (by simp), hsq b (by simp)⟩

/-- The numbers of qualifying circles attained by configurations of exactly `n` points. -/
def counts (n : ℕ) : Set ℕ :=
  {k | ∃ P : Finset E, P.card = n ∧ (qualifying P).ncard = k}

/-- The attainable counts are bounded above (already by the cubic bound). -/
lemma counts_bddAbove (n : ℕ) : BddAbove (counts n) := by
  refine ⟨n ^ 3, ?_⟩
  rintro k ⟨P, hP, rfl⟩
  simpa [hP] using qualifying_ncard_le_cube P

/-- Configurations of every finite cardinality exist in the plane. -/
lemma counts_nonempty (n : ℕ) : (counts n).Nonempty := by
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq E n
  exact ⟨(qualifying P).ncard, P, hP, rfl⟩

/-- The supremum of the attainable counts is itself attained. -/
lemma maximum_attained (n : ℕ) : sSup (counts n) ∈ counts n :=
  Nat.sSup_mem (counts_nonempty n) (counts_bddAbove n)

/-- An explicit configuration attaining the maximum count exists. -/
lemma exists_maximizer (n : ℕ) :
    ∃ P : Finset E, P.card = n ∧ (qualifying P).ncard = sSup (counts n) :=
  maximum_attained n

/-- The maximum count satisfies the same circle/pair double-counting bound. -/
lemma maximum_mul_three_le (n : ℕ) : sSup (counts n) * 3 ≤ n.choose 2 * 2 := by
  obtain ⟨P, hP, hmax⟩ := exists_maximizer n
  simpa [hP, hmax] using qualifying_ncard_mul_three_le P

end Erdos104Aux
