import FormalConjecturesUtil
import Submission.PairGeometry

/-!
# Unit circles with a chord of one of finitely many lengths

For each length, the distance graph has codegree at most two. Count ordered pairs
of distinct neighbors in two ways, then apply Cauchy–Schwarz to the degrees. Summing
over lengths bounds the number of eligible ordered pairs. Each unit circle with a
qualifying chord accounts for both orientations of a pair, while each ordered pair
belongs to at most two unit circles.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.FixedChord

/-- The ordered pairs of distinct points of `P` separated by a length in `D`. -/
noncomputable def chordPairs (D : Finset ℝ) (P : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  P.offDiag.filter fun z ↦ dist z.1 z.2 ∈ D

@[simp] theorem mem_chordPairs {D : Finset ℝ} {P : Finset ℝ²} {z : ℝ² × ℝ²} :
    z ∈ chordPairs D P ↔ z.1 ∈ P ∧ z.2 ∈ P ∧ z.1 ≠ z.2 ∧ dist z.1 z.2 ∈ D := by
  simp [chordPairs, and_assoc]

/-- Two distance constraints with distinct centers have at most two simultaneous
solutions in `P`. The radii can be arbitrary reals, in particular the same real. -/
theorem commonNeighbors_card_le_two (P : Finset ℝ²) {p q : ℝ²} (hpq : p ≠ q) (r t : ℝ) :
    (P.filter fun x ↦ dist x p = r ∧ dist x q = t).card ≤ 2 := by
  classical
  let a : Sphere ℝ² := ⟨p, r⟩
  let b : Sphere ℝ² := ⟨q, t⟩
  have hab : a ≠ b := fun h ↦ hpq (congrArg Sphere.center h)
  obtain ⟨hf, hc⟩ := (Set.encard_le_coe_iff_finite_ncard_le (k := 2)).mp
    (sphere_inter_encard_le_two hab)
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard (fun x hx ↦ (Finset.mem_filter.mp hx).2) hf).trans hc

/-- Uniform single-length bound for the number of ordered edges in the distance graph. -/
theorem card_chordPairs_singleton_sq_le (r : ℝ) (P : Finset ℝ²) :
    (chordPairs {r} P).card ^ 2 ≤ 3 * P.card ^ 3 := by
  classical
  let adj (x y : ℝ²) := x ≠ y ∧ dist x y = r
  let N (x : ℝ²) := P.filter (adj x)
  have hE : (chordPairs {r} P).card = ∑ x ∈ P, (N x).card := by
    simpa using Finset.sum_finset_product (f := fun _ ↦ (1 : ℕ)) (chordPairs {r} P) P N
      (fun z ↦ by simp [N, adj])
  -- A vertex is incident to an ordered pair if both endpoints are its neighbors.
  let R (x : ℝ²) (z : ℝ² × ℝ²) := adj x z.1 ∧ adj x z.2
  have habove (x : ℝ²) : P.offDiag.bipartiteAbove R x = (N x).offDiag := by
    ext z
    simp only [Finset.mem_bipartiteAbove, Finset.mem_offDiag, Finset.mem_filter, N, R,
      and_assoc, and_left_comm, and_comm]
  have hbelow (z : ℝ² × ℝ²) (hz : z ∈ P.offDiag) : (P.bipartiteBelow R z).card ≤ 2 := by
    refine (Finset.card_le_card ?_).trans
      (commonNeighbors_card_le_two P (Finset.mem_offDiag.mp hz).2.2 r r)
    intro x hx
    obtain ⟨hxP, h₁, h₂⟩ := (Finset.mem_bipartiteBelow R).mp hx
    exact Finset.mem_filter.mpr ⟨hxP, h₁.2, h₂.2⟩
  have hwedges : ∑ x ∈ P, (N x).offDiag.card ≤ P.offDiag.card * 2 := calc
    _ = ∑ x ∈ P, (P.offDiag.bipartiteAbove R x).card := by simp_rw [habove]
    _ = ∑ z ∈ P.offDiag, (P.bipartiteBelow R z).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ _ := P.offDiag.sum_le_card_nsmul _ 2 hbelow
  -- The diagonal terms contribute just the sum of the degrees.
  have hs (x : ℝ²) : (N x).card ^ 2 = (N x).offDiag.card + (N x).card := by
    rw [Finset.offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self _), sq]
  have hdeg : ∑ x ∈ P, (N x).card ≤ P.card ^ 2 := by
    rw [sq]
    exact P.sum_le_card_nsmul _ _ (fun x _ ↦ Finset.card_filter_le ..)
  have hoff : P.offDiag.card ≤ P.card ^ 2 := by
    rw [Finset.offDiag_card, sq]
    exact Nat.sub_le ..
  have hsquares : ∑ x ∈ P, (N x).card ^ 2 ≤ 3 * P.card ^ 2 := by
    simp_rw [hs, Finset.sum_add_distrib]
    omega
  calc
    (chordPairs {r} P).card ^ 2 = (∑ x ∈ P, (N x).card) ^ 2 := by rw [hE]
    _ ≤ P.card * ∑ x ∈ P, (N x).card ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ P.card * (3 * P.card ^ 2) := Nat.mul_le_mul_left _ hsquares
    _ = 3 * P.card ^ 3 := by ring

/-- Partition the ordered pairs by their length. -/
theorem card_chordPairs_eq_sum (D : Finset ℝ) (P : Finset ℝ²) :
    (chordPairs D P).card = ∑ r ∈ D, (chordPairs {r} P).card := by
  simpa only [chordPairs, Finset.mem_singleton] using
    (Finset.sum_card_fiberwise_eq_card_filter P.offDiag D (fun z ↦ dist z.1 z.2)).symm

/-- Summing the single-length bound costs only a factor `D.card`. -/
theorem card_chordPairs_le (D : Finset ℝ) (P : Finset ℝ²) :
    (chordPairs D P).card ≤ D.card * Nat.sqrt (3 * P.card ^ 3) := by
  rw [card_chordPairs_eq_sum]
  exact D.sum_le_card_nsmul _ _ (fun r _ ↦ Nat.le_sqrt'.mpr (card_chordPairs_singleton_sq_le r P))

/-- `s` contains a chord with distinct endpoints in `P` and length in `D`. -/
def HasChord (D : Finset ℝ) (P : Finset ℝ²) (s : Sphere ℝ²) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p ∈ s ∧ q ∈ s ∧ dist p q ∈ D

/-- The unit circles with such a chord. No third incident point is required. -/
abbrev chordSpheres (D : Finset ℝ) (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ HasChord D P s}

/-- Number of distinct unit circles with at least one qualifying chord. -/
noncomputable def chordCount (D : Finset ℝ) (P : Finset ℝ²) : ℕ := (chordSpheres D P).ncard

theorem chordSpheres_eq_biUnion (D : Finset ℝ) (P : Finset ℝ²) :
    chordSpheres D P = ⋃ z ∈ (chordPairs D P : Set (ℝ² × ℝ²)), unitSpheresThroughPair z.1 z.2 := by
  ext s
  constructor
  · rintro ⟨hr, p, hp, q, hq, hpq, hps, hqs, hD⟩
    exact Set.mem_iUnion₂.mpr
      ⟨(p, q), mem_chordPairs.mpr ⟨hp, hq, hpq, hD⟩, hr, hps, hqs⟩
  · intro hs
    obtain ⟨z, hz, hr, hps, hqs⟩ := Set.mem_iUnion₂.mp hs
    obtain ⟨hp, hq, hpq, hD⟩ := mem_chordPairs.mp hz
    exact ⟨hr, z.1, hp, z.2, hq, hpq, hps, hqs, hD⟩

theorem chordSpheres_finite (D : Finset ℝ) (P : Finset ℝ²) : (chordSpheres D P).Finite := by
  rw [chordSpheres_eq_biUnion]
  exact (chordPairs D P).finite_toSet.biUnion fun z hz ↦
    unitSpheresThroughPair_finite (mem_chordPairs.mp hz).2.2.1

/-- Each counted circle contains at least two qualifying ordered pairs (the two
orientations of a chord); each ordered pair belongs to at most two unit circles. -/
theorem chordCount_le_card_chordPairs (D : Finset ℝ) (P : Finset ℝ²) :
    chordCount D P ≤ (chordPairs D P).card := by
  classical
  have hM := chordSpheres_finite D P
  let R (s : Sphere ℝ²) (z : ℝ² × ℝ²) := z.1 ∈ s ∧ z.2 ∈ s
  have habove (s : Sphere ℝ²) (hs : s ∈ hM.toFinset) :
      2 ≤ ((chordPairs D P).bipartiteAbove R s).card := by
    obtain ⟨_, p, hp, q, hq, hpq, hps, hqs, hD⟩ := hM.mem_toFinset.mp hs
    have hD' : dist q p ∈ D := by rwa [dist_comm]
    refine Finset.one_lt_card.mpr ⟨(p, q), ?_, (q, p), ?_, fun h ↦ hpq (congrArg Prod.fst h)⟩
    · exact (Finset.mem_bipartiteAbove R).mpr ⟨mem_chordPairs.mpr ⟨hp, hq, hpq, hD⟩, hps, hqs⟩
    · exact (Finset.mem_bipartiteAbove R).mpr ⟨mem_chordPairs.mpr ⟨hq, hp, hpq.symm, hD'⟩, hqs, hps⟩
  have hbelow (z : ℝ² × ℝ²) (hz : z ∈ chordPairs D P) :
      (hM.toFinset.bipartiteBelow R z).card ≤ 2 := by
    have hne := (mem_chordPairs.mp hz).2.2.1
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_ (unitSpheresThroughPair_finite hne)).trans
      (unitSpheresThroughPair_ncard_le_two hne)
    intro s hs
    obtain ⟨hsM, hpair⟩ := (Finset.mem_bipartiteBelow R).mp hs
    exact ⟨(hM.mem_toFinset.mp hsM).1, hpair⟩
  have h := Finset.card_mul_le_card_mul R habove hbelow
  rw [← Set.ncard_eq_toFinset_card _ hM] at h
  exact Nat.le_of_mul_le_mul_right h (by decide)

/-- The squared form of an `O(|D| n^(3/2))` bound, with an absolute constant. -/
theorem chordCount_sq_le (D : Finset ℝ) (P : Finset ℝ²) :
    chordCount D P ^ 2 ≤ 3 * D.card ^ 2 * P.card ^ 3 := calc
  _ ≤ (D.card * Nat.sqrt (3 * P.card ^ 3)) ^ 2 :=
    Nat.pow_le_pow_left ((chordCount_le_card_chordPairs D P).trans (card_chordPairs_le D P)) 2
  _ = D.card ^ 2 * (Nat.sqrt (3 * P.card ^ 3)) ^ 2 := mul_pow ..
  _ ≤ D.card ^ 2 * (3 * P.card ^ 3) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
  _ = 3 * D.card ^ 2 * P.card ^ 3 := by ring

/-- Uniform little-o criterion. The threshold `3 * (k * d)^2` does not depend on
which lengths are chosen, so `D` can be chosen after seeing `P`. -/
theorem uniform_chordCount (d k : ℕ) :
    ∃ N : ℕ, ∀ (D : Finset ℝ) (P : Finset ℝ²),
      D.card ≤ d ∧ N ≤ P.card → k * chordCount D P ≤ P.card ^ 2 := by
  refine ⟨3 * (k * d) ^ 2, fun D P ⟨hD, hP⟩ ↦ ?_⟩
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  calc
    (k * chordCount D P) ^ 2 = k ^ 2 * chordCount D P ^ 2 := mul_pow ..
    _ ≤ k ^ 2 * (3 * D.card ^ 2 * P.card ^ 3) := Nat.mul_le_mul_left _ (chordCount_sq_le D P)
    _ = (3 * (k * D.card) ^ 2) * P.card ^ 3 := by ring
    _ ≤ (3 * (k * d) ^ 2) * P.card ^ 3 := by gcongr
    _ ≤ P.card * P.card ^ 3 := Nat.mul_le_mul_right _ hP
    _ = (P.card ^ 2) ^ 2 := by ring

open Filter in
/-- Along any family of growing configurations, the chord count is little-o of
`P.card ^ 2` as long as the number of allowed lengths is eventually bounded. -/
theorem isLittleO_chordCount {ι : Type*} {l : Filter ι} (D : ι → Finset ℝ) (P : ι → Finset ℝ²)
    {d : ℕ} (hD : ∀ᶠ i in l, (D i).card ≤ d) (hP : Tendsto (fun i ↦ (P i).card) l atTop) :
    (fun i ↦ (chordCount (D i) (P i) : ℝ)) =o[l] (fun i ↦ ((P i).card : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff_nat_mul_le]
  intro k
  obtain ⟨N, hN⟩ := uniform_chordCount d k
  filter_upwards [hD, tendsto_atTop.mp hP N] with i hi hNi
  simp only [Real.norm_natCast, norm_pow]
  exact_mod_cast hN (D i) (P i) ⟨hi, hNi⟩

/-- Intersecting with the exact-three set uses the same predicate as
`Erdos104.ExactThree.exactThreeCircles`, without depending on that module. -/
abbrev exactThreeChordSpheres (D : Finset ℝ) (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s : Sphere ℝ² | s.radius = 1 ∧ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = 3} ∩ chordSpheres D P

/-- Number of exact-three unit circles with a chord of length in `D`. -/
noncomputable def exactThreeChordCount (D : Finset ℝ) (P : Finset ℝ²) : ℕ :=
  (exactThreeChordSpheres D P).ncard

@[simp] theorem mem_exactThreeChordSpheres {D : Finset ℝ} {P : Finset ℝ²} {s : Sphere ℝ²} :
    s ∈ exactThreeChordSpheres D P ↔ s ∈ chordSpheres D P ∧ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = 3 :=
  ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1⟩⟩

theorem exactThreeChordSpheres_finite (D : Finset ℝ) (P : Finset ℝ²) :
    (exactThreeChordSpheres D P).Finite := (chordSpheres_finite D P).inter_of_right _

theorem exactThreeChordCount_le_chordCount (D : Finset ℝ) (P : Finset ℝ²) :
    exactThreeChordCount D P ≤ chordCount D P :=
  Set.ncard_le_ncard Set.inter_subset_right (chordSpheres_finite D P)

/-- The same uniform little-o criterion for the exact-three restriction. -/
theorem uniform_exactThreeChordCount (d k : ℕ) :
    ∃ N : ℕ, ∀ (D : Finset ℝ) (P : Finset ℝ²),
      D.card ≤ d ∧ N ≤ P.card → k * exactThreeChordCount D P ≤ P.card ^ 2 := by
  obtain ⟨N, hN⟩ := uniform_chordCount d k
  exact ⟨N, fun D P h ↦ (Nat.mul_le_mul_left k (exactThreeChordCount_le_chordCount D P)).trans
    (hN D P h)⟩

end Erdos104.FixedChord
