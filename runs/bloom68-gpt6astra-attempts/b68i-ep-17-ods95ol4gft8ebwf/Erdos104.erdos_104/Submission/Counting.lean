import FormalConjecturesUtil

/-!
# Elementary counting tools for unit circles

These lemmas are independent of `Submission.Spec`. They give finiteness and a quadratic
pair-counting bound, together with an attained-maximum wrapper for bounded statistics of
finite planar point sets. They do not assert the little-o estimate in Erdős problem 104.
-/

namespace Erdos104Aux

open EuclideanGeometry
open Filter

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Unit circles through both specified points. -/
def unitCirclesThrough (a b : Plane) : Set (Sphere Plane) :=
  {s | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}

/-- Unit circles containing at least three points of a finite configuration. -/
def rich (P : Finset Plane) : Set (Sphere Plane) :=
  {s | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set Plane) | p ∈ s}.ncard}

/-- The centers of unit circles through `a,b` lie on the unit spheres about `a,b`.
The two-sphere intersection theorem therefore leaves at most two possible circles. -/
theorem unitCirclesThrough_eq_or_eq {a b : Plane} (hab : a ≠ b)
    {s₁ s₂ s : Sphere Plane} (h₁ : s₁ ∈ unitCirclesThrough a b)
    (h₂ : s₂ ∈ unitCirclesThrough a b) (h : s ∈ unitCirclesThrough a b)
    (h₁₂ : s₁ ≠ s₂) : s = s₁ ∨ s = s₂ := by
  have hc {t : Sphere Plane} (ht : t ∈ unitCirclesThrough a b) :
      t.center ∈ (⟨a, 1⟩ : Sphere Plane) ∧ t.center ∈ (⟨b, 1⟩ : Sphere Plane) := by
    constructor
    · change dist t.center a = 1
      rw [dist_comm, ← ht.1]
      exact mem_sphere.mp ht.2.1
    · change dist t.center b = 1
      rw [dist_comm, ← ht.1]
      exact mem_sphere.mp ht.2.2
  have hc₁₂ : s₁.center ≠ s₂.center := fun he =>
    h₁₂ (Sphere.ext he (h₁.1.trans h₂.1.symm))
  have hab' : (⟨a, 1⟩ : Sphere Plane) ≠ ⟨b, 1⟩ := fun he =>
    hab (congrArg Sphere.center he)
  have he := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (V := Plane) (by simp [Plane]) hab' hc₁₂
    (hc h₁).1 (hc h₂).1 (hc h).1 (hc h₁).2 (hc h₂).2 (hc h).2
  exact he.imp (fun hs => Sphere.ext hs (h.1.trans h₁.1.symm))
    (fun hs => Sphere.ext hs (h.1.trans h₂.1.symm))

/-- There are finitely many, and at most two, unit circles through two distinct points. -/
theorem unitCirclesThrough_finite_and_ncard_le_two {a b : Plane} (hab : a ≠ b) :
    (unitCirclesThrough a b).Finite ∧ (unitCirclesThrough a b).ncard ≤ 2 := by
  rcases (unitCirclesThrough a b).subsingleton_or_nontrivial with h | h
  · exact ⟨h.finite, ((Set.ncard_le_one h.finite).2 (fun _ hx _ hy => h hx hy)).trans (by decide)⟩
  · rcases h with ⟨s₁, h₁, s₂, h₂, h₁₂⟩
    have hsub : unitCirclesThrough a b ⊆ {s₁, s₂} := by
      intro s hs
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        unitCirclesThrough_eq_or_eq hab h₁ h₂ hs h₁₂
    refine ⟨(Set.toFinite {s₁, s₂}).subset hsub, ?_⟩
    simpa only [Set.ncard_pair h₁₂] using Set.ncard_le_ncard hsub

/-- Finiteness of the unit circles through two distinct points. -/
theorem unitCirclesThrough_finite {a b : Plane} (hab : a ≠ b) :
    (unitCirclesThrough a b).Finite :=
  (unitCirclesThrough_finite_and_ncard_le_two hab).1

/-- The two-point bound for unit circles. -/
theorem unitCirclesThrough_ncard_le_two {a b : Plane} (hab : a ≠ b) :
    (unitCirclesThrough a b).ncard ≤ 2 :=
  (unitCirclesThrough_finite_and_ncard_le_two hab).2

open scoped Classical in
/-- Counting points of a finset on a sphere agrees with filtering the finset. -/
theorem ncard_points_on_sphere (P : Finset Plane) (s : Sphere Plane) :
    {p ∈ (P : Set Plane) | p ∈ s}.ncard = (P.filter (fun p => p ∈ s)).card := by
  classical
  simpa only [Finset.coe_filter, Finset.mem_coe] using
    (Set.ncard_coe_finset (P.filter (fun p => p ∈ s)))

/-- Each rich circle contains a pair of distinct points of the configuration. -/
theorem rich_contains_pair {P : Finset Plane} {s : Sphere Plane} (hs : s ∈ rich P) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ s ∈ unitCirclesThrough a b := by
  classical
  have hcard : 1 < (P.filter (fun p => p ∈ s)).card := by
    have h := hs.2
    rw [ncard_points_on_sphere] at h
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  exact ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1,
    hab, hs.1, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩

/-- Only finitely many unit circles can contain at least three points of `P`. -/
theorem rich_finite (P : Finset Plane) : (rich P).Finite := by
  have hfin : (⋃ a ∈ (P : Set Plane), ⋃ b ∈ (P : Set Plane),
      ⋃ (_ : a ≠ b), unitCirclesThrough a b).Finite :=
    P.finite_toSet.biUnion fun a _ => P.finite_toSet.biUnion fun b _ =>
      Set.finite_iUnion fun hab => unitCirclesThrough_finite hab
  apply hfin.subset
  intro s hs
  obtain ⟨a, ha, b, hb, hab, hsab⟩ := rich_contains_pair hs
  exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha,
    Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb,
      Set.mem_iUnion.mpr ⟨hab, hsab⟩⟩⟩⟩⟩

/-- Double counting circle/pair incidences: every rich circle contains at least three
pairs, while each pair of distinct points lies on at most two unit circles. -/
theorem three_mul_ncard_rich_le (P : Finset Plane) :
    3 * (rich P).ncard ≤ 2 * P.card.choose 2 := by
  classical
  let C := (rich_finite P).toFinset
  let pairs := P.powersetCard 2
  let R : Sphere Plane → Finset Plane → Prop := fun s q => ∀ p ∈ q, p ∈ s
  have hlower : ∀ s ∈ C, 3 ≤ (pairs.bipartiteAbove R s).card := by
    intro s hs
    have hs' : s ∈ rich P := (rich_finite P).mem_toFinset.mp hs
    have hcard : 3 ≤ (P.filter (fun p => p ∈ s)).card := by
      simpa only [ncard_points_on_sphere] using hs'.2
    have hsub : (P.filter (fun p => p ∈ s)).powersetCard 2 ⊆
        pairs.bipartiteAbove R s := by
      intro q hq
      obtain ⟨hqsub, hqcard⟩ := Finset.mem_powersetCard.mp hq
      apply (Finset.mem_bipartiteAbove R).mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_, hqcard⟩, ?_⟩
      · exact hqsub.trans (Finset.filter_subset _ P)
      · intro p hp
        exact (Finset.mem_filter.mp (hqsub hp)).2
    calc
      3 = Nat.choose 3 2 := by decide
      _ ≤ (P.filter (fun p => p ∈ s)).card.choose 2 := Nat.choose_le_choose 2 hcard
      _ = ((P.filter (fun p => p ∈ s)).powersetCard 2).card :=
        (Finset.card_powersetCard _ _).symm
      _ ≤ (pairs.bipartiteAbove R s).card := Finset.card_le_card hsub
  have hupper : ∀ q ∈ pairs, (C.bipartiteBelow R q).card ≤ 2 := by
    intro q hq
    obtain ⟨a, b, hab, hqeq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hq).2
    have hsub : (↑(C.bipartiteBelow R q) : Set (Sphere Plane)) ⊆
        unitCirclesThrough a b := by
      intro s hs
      obtain ⟨hsC, hsR⟩ := (Finset.mem_bipartiteBelow R).mp hs
      have hs' : s ∈ rich P := (rich_finite P).mem_toFinset.mp hsC
      exact ⟨hs'.1, hsR a (by simp [hqeq]), hsR b (by simp [hqeq])⟩
    calc
      (C.bipartiteBelow R q).card = (↑(C.bipartiteBelow R q) : Set (Sphere Plane)).ncard :=
        (Set.ncard_coe_finset _).symm
      _ ≤ (unitCirclesThrough a b).ncard :=
        Set.ncard_le_ncard hsub (unitCirclesThrough_finite hab)
      _ ≤ 2 := unitCirclesThrough_ncard_le_two hab
  have hcount := Finset.card_mul_le_card_mul R hlower hupper
  have hC : C.card = (rich P).ncard := (Set.ncard_eq_toFinset_card _ (rich_finite P)).symm
  simpa only [hC, pairs, Finset.card_powersetCard, Nat.mul_comm] using hcount

/-- A convenient (not sharp) bound for applying the maximum wrapper. -/
theorem ncard_rich_le (P : Finset Plane) : (rich P).ncard ≤ 2 * P.card.choose 2 := by
  have h := three_mul_ncard_rich_le P
  omega

/- Bounded statistics and their attained maxima. -/

/-- Values of a statistic attained by configurations of exactly `n` points. -/
def possible (f : Finset Plane → ℕ) (n : ℕ) : Set ℕ :=
  {k | ∃ P : Finset Plane, P.card = n ∧ f P = k}

/-- The natural supremum of the values on configurations of size `n`.
The lemmas below require a bound before treating this supremum as a maximum. -/
noncomputable def maximum (f : Finset Plane → ℕ) (n : ℕ) : ℕ :=
  sSup (possible f n)

/-- Configurations of every finite cardinality exist in the plane. -/
theorem possible_nonempty (f : Finset Plane → ℕ) (n : ℕ) :
    (possible f n).Nonempty := by
  obtain ⟨P, hP⟩ := Finset.exists_card_eq (α := Plane) n
  exact ⟨f P, P, hP, rfl⟩

variable {f : Finset Plane → ℕ} {B : ℕ → ℕ}

/-- A bound depending only on cardinality bounds the possible values at each size. -/
theorem possible_bddAbove (hB : ∀ P, f P ≤ B P.card) (n : ℕ) :
    BddAbove (possible f n) := by
  refine ⟨B n, ?_⟩
  rintro k ⟨P, hP, rfl⟩
  simpa only [hP] using hB P

/-- A bounded natural-valued statistic has finitely many possible values at each size. -/
theorem possible_finite (hB : ∀ P, f P ≤ B P.card) (n : ℕ) :
    (possible f n).Finite := by
  obtain ⟨K, hK⟩ := possible_bddAbove hB n
  exact (Set.finite_le_nat K).subset hK

/-- The supremum inherits the given cardinality-dependent bound. -/
theorem maximum_le (hB : ∀ P, f P ≤ B P.card) (n : ℕ) :
    maximum f n ≤ B n := by
  apply csSup_le (possible_nonempty f n)
  rintro k ⟨P, hP, rfl⟩
  simpa only [hP] using hB P

/-- The maximum dominates the statistic on every configuration of the given size. -/
theorem le_maximum (hB : ∀ P, f P ≤ B P.card) (P : Finset Plane) :
    f P ≤ maximum f P.card :=
  le_csSup (possible_bddAbove hB P.card) ⟨P, rfl, rfl⟩

/-- The natural supremum is one of the possible values, not merely an upper bound. -/
theorem maximum_mem_possible (hB : ∀ P, f P ≤ B P.card) (n : ℕ) :
    maximum f n ∈ possible f n :=
  Nat.sSup_mem (possible_nonempty f n) (possible_bddAbove hB n)

/-- A maximizing configuration exists for every size, including zero. -/
theorem maximum_attained (hB : ∀ P, f P ≤ B P.card) (n : ℕ) :
    ∃ P : Finset Plane, P.card = n ∧ f P = maximum f n :=
  maximum_mem_possible hB n

/-- A uniform bound on configurations of size `n` is equivalent to a bound on the maximum. -/
theorem maximum_le_iff (hB : ∀ P, f P ≤ B P.card) (n k : ℕ) :
    maximum f n ≤ k ↔ ∀ P : Finset Plane, P.card = n → f P ≤ k := by
  constructor
  · intro h P hP
    have hmax := le_maximum hB P
    rw [hP] at hmax
    exact hmax.trans h
  · intro h
    obtain ⟨P, hP, hmax⟩ := maximum_attained hB n
    rw [← hmax]
    exact h P hP

/-- The elementary pair bound already suffices for existence of a maximizing rich-circle
configuration; it does not imply a subquadratic bound. -/
theorem maximum_rich_attained (n : ℕ) :
    ∃ P : Finset Plane, P.card = n ∧ (rich P).ncard =
      maximum (fun Q => (rich Q).ncard) n :=
  maximum_attained (B := fun m => 2 * m.choose 2) ncard_rich_le n

/-- The sharper pair-counting bound also holds for the attained maximum. -/
theorem three_mul_maximum_rich_le (n : ℕ) :
    3 * maximum (fun P => (rich P).ncard) n ≤ 2 * n.choose 2 := by
  obtain ⟨P, hP, hmax⟩ := maximum_rich_attained n
  simpa only [hP, hmax] using three_mul_ncard_rich_le P

/-- For a bounded statistic, little-o of its maximum is exactly a uniform eventual
little-o bound over all finite configurations. This is an equivalence, not a claim that
either condition holds for the rich-circle statistic. -/
theorem maximum_isLittleO_iff (hB : ∀ P, f P ≤ B P.card) :
    ((fun n : ℕ => (maximum f n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card →
        (f P : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h.bound hε)
    refine ⟨N, fun P hP => ?_⟩
    have hmax : (f P : ℝ) ≤ (maximum f P.card : ℝ) := by
      exact_mod_cast le_maximum hB P
    apply hmax.trans
    simpa only [norm_pow, Real.norm_natCast] using hN P.card hP
  · intro h
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    obtain ⟨P, hP, hmax⟩ := maximum_attained hB n
    have hPN : N ≤ P.card := by simpa only [hP] using hn
    simpa only [hP, hmax, norm_pow, Real.norm_natCast] using hN P hPN

end Erdos104Aux
