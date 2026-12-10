import Submission.MarkedEnergy
import Submission.ExactThree

/-!
# Primitive path energy on the actual exact-three circles

Delete all exact-three circles having a chord of one of the lengths in `D`. On each
surviving center the marked star now consists of *all* its incident points. Pair counting
and the primitive-path bounds compare the resulting path energy with the original count.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.PathReduction

open FixedChord ExactThree PrimitiveGeometry

noncomputable section

abbrev surviving (D : Finset ℝ) (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  exactThreeCircles P \ exactThreeChordSpheres D P

theorem surviving_finite (D : Finset ℝ) (P : Finset ℝ²) : (surviving D P).Finite :=
  (exactThreeCircles_finite P).sdiff

/-- Centers of exact-three circles avoiding `D`. -/
def centers (D : Finset ℝ) (P : Finset ℝ²) : Finset ℝ² :=
  (surviving_finite D P).toFinset.image Sphere.center

@[simp] theorem mem_centers {D : Finset ℝ} {P : Finset ℝ²} {c : ℝ²} :
    c ∈ centers D P ↔ (⟨c, 1⟩ : Sphere ℝ²) ∈ surviving D P := by
  classical
  simp only [centers, Finset.mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (Sphere.ext (rfl : s.center = _) hs.1.1 : s = ⟨s.center, 1⟩) ▸ hs
  · exact fun h ↦ ⟨_, h, rfl⟩

theorem card_centers_add (D : Finset ℝ) (P : Finset ℝ²) :
    (centers D P).card + exactThreeChordCount D P = exactThreeCount P := by
  have hi : Set.InjOn Sphere.center ((surviving_finite D P).toFinset : Set (Sphere ℝ²)) := by
    intro s hs t ht he
    exact Sphere.ext he (((surviving_finite D P).mem_toFinset.mp hs).1.1.trans
      ((surviving_finite D P).mem_toFinset.mp ht).1.1.symm)
  rw [centers, Finset.card_image_of_injOn hi, ← Set.ncard_eq_toFinset_card _ (surviving_finite D P)]
  exact Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left (s := exactThreeCircles P)
    (t := chordSpheres D P)) (exactThreeCircles_finite P)

theorem card_centers_le (D : Finset ℝ) (P : Finset ℝ²) : (centers D P).card ≤ exactThreeCount P := by
  have := card_centers_add D P; omega

/-- The marks are canonical: exactly the neighbors at distance one in the given point set. -/
def witnesses (P : Finset ℝ²) (c : ℝ²) : Finset ℝ² := P.filter fun x ↦ dist x c = 1

theorem selected (D : Finset ℝ) (P : Finset ℝ²) : SelectedStars P (centers D P) (witnesses P) where
  subset _ _ := Finset.filter_subset ..
  card_three c hc := by
    have hm := (mem_centers.mp hc).1.2
    change {x ∈ (P : Set ℝ²) | dist x c = 1}.ncard = 3 at hm
    simpa only [witnesses, ← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_coe] using hm
  unit _ _ _ hp := (Finset.mem_filter.mp hp).2

/-- Sum, over distinct ordered endpoints, of the number of surviving primitive paths. -/
def pathEnergy (D : Finset ℝ) (P : Finset ℝ²) : ℕ := energy P (centers D P) (witnesses P)

theorem pathEnergy_le (D : Finset ℝ) (P : Finset ℝ²) :
    pathEnergy D P ≤ 12 * exactThreeCount P * P.card :=
  (selected D P).energy_le.trans (by gcongr; exact card_centers_le D P)

private theorem cubic_le {n m e k : ℕ} (h : m ^ 2 ≤ n * (39 * m + e))
    (hm : m ≤ n ^ 2) (hn : 78 * k ^ 2 ≤ n) (hd : n ^ 2 ≤ k * m) : n ^ 3 ≤ 2 * k ^ 2 * e := by
  rcases n.eq_zero_or_pos with rfl | hnpos
  · simp
  have hh : n ^ 3 * n ≤ (39 * k ^ 2 * n ^ 2 + k ^ 2 * e) * n := calc
    _ = (n ^ 2) ^ 2 := by ring
    _ ≤ (k * m) ^ 2 := Nat.pow_le_pow_left hd _
    _ = k ^ 2 * m ^ 2 := mul_pow ..
    _ ≤ k ^ 2 * (n * (39 * n ^ 2 + e)) := by gcongr; exact h.trans (by gcongr)
    _ = _ := by ring
  have hh' := Nat.le_of_mul_le_mul_right hh hnpos
  have habs : 2 * (39 * k ^ 2 * n ^ 2) ≤ n ^ 3 := calc
    _ = (78 * k ^ 2) * n ^ 2 := by ring
    _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
    _ = n ^ 3 := by ring
  rw [mul_assoc]; omega

/-- After removing prescribed chords, quadratic density of the surviving centers forces
cubic primitive-path energy. -/
theorem cubic_le_pathEnergy (D : Finset ℝ) (P : Finset ℝ²) {k : ℕ}
    (hn : 78 * k ^ 2 ≤ P.card) (hd : P.card ^ 2 ≤ k * (centers D P).card) :
    P.card ^ 3 ≤ 2 * k ^ 2 * pathEnergy D P := by
  refine cubic_le (le_trans ?_ (selected D P).sq_le_sum_between) ((card_centers_le D P).trans
    (exactThreeCount_le_sq P)) hn hd
  exact Nat.pow_le_pow_left (by omega) 2

/-- Endpoint pairs supporting more than `B` primitive paths using the surviving circles. -/
abbrev frequentPairs (D : Finset ℝ) (P : Finset ℝ²) (B : ℕ) : Finset (ℝ² × ℝ²) :=
  richPairs P (centers D P) (witnesses P) B

/-- Negating the uniform exact-three estimate supplies a *single* large configuration
working simultaneously against every forbidden menu of a given bounded size. With the
same density constant there are quadratically many distinct ordered endpoint pairs,
each with a linear number of primitive paths. -/
theorem many_paths_of_not_uniform
    (hbad : ¬∀ k : ℕ, ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → k * exactThreeCount P ≤ P.card ^ 2) :
    ∃ K : ℕ, 0 < K ∧ ∀ d N : ℕ, ∃ P : Finset ℝ², N ≤ P.card ∧ ∀ D : Finset ℝ, D.card ≤ d →
      P.card ^ 3 ≤ K * pathEnergy D P ∧
        P.card ^ 2 ≤ 8 * K * (frequentPairs D P (P.card / (2 * K))).card := by
  push Not at hbad
  obtain ⟨k, hk⟩ := hbad
  have hkpos : 0 < k := by
    obtain ⟨P, _, hP⟩ := hk 1
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hP
  let u := 2 * k
  refine ⟨2 * u ^ 2, by dsimp [u]; positivity, fun d N ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := uniform_exactThreeChordCount d u
  obtain ⟨P, hPN, hP⟩ := hk (max N (max N₀ (78 * u ^ 2)))
  obtain ⟨hN, h₀, hn⟩ := (max_le_iff.mp hPN).imp_right max_le_iff.mp
  refine ⟨P, hN, fun D hD ↦ ?_⟩
  have hchord := hN₀ D P ⟨hD, h₀⟩
  have hcount := card_centers_add D P
  have hprod := congrArg (k * ·) hcount
  rw [Nat.mul_add] at hprod
  dsimp [u] at hchord ⊢
  have hd : P.card ^ 2 ≤ u * (centers D P).card := by
    dsimp [u]; rw [mul_assoc]; rw [mul_assoc] at hchord; omega
  have he := cubic_le_pathEnergy D P hn hd
  exact ⟨he, (selected D P).richPairs_density he⟩

end
end Erdos104.PathReduction
