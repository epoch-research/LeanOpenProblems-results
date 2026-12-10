import Submission.DistInput104

/-! # Finite inputs from failure of the unit-circle little-o bound -/

namespace Erdos104.FiniteInput

open Filter Finset EuclideanGeometry
open scoped EuclideanGeometry

private def richSpheres (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

private def attained (n : ℕ) : Set ℕ :=
  {k | ∃ P : Finset ℝ², P.card = n ∧ (richSpheres P).ncard = k}

/-- The supremum of the three-rich unit-circle counts attained on `n` points. -/
noncomputable def Count (n : ℕ) : ℕ := sSup (attained n)

/-- Uniform eventual bounds on all attained counts give little-o for their natural supremum. -/
private theorem littleO_of_uniform
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ attained n, k * t ≤ n ^ 2) :
    (fun n : ℕ => (Count n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  refine Asymptotics.isLittleO_iff_nat_mul_le.2 fun k => ?_
  obtain ⟨N, hN⟩ := h k
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have h' : Count n * k ≤ n ^ 2 := by
    rcases k with _ | k
    · simp
    · apply (Nat.le_div_iff_mul_le (k := k+1) (by omega)).1
      apply csSup_le'
      intro t ht
      apply (Nat.le_div_iff_mul_le (k := k+1) (by omega)).2
      simpa only [mul_comm] using hN n hn t ht
  simpa [Real.norm_eq_abs, abs_of_nonneg, mul_comm] using
    (show (Count n : ℝ) * k ≤ (n : ℝ) ^ 2 by exact_mod_cast h')

private theorem large_counts
    (h : ¬ (fun n : ℕ => (Count n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) :
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, ∃ P : Finset ℝ²,
      N ≤ P.card ∧ P.card ^ 2 < d * (richSpheres P).ncard := by
  classical
  have hh : ¬ (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ attained n, k * t ≤ n ^ 2) :=
    fun H => h (littleO_of_uniform H)
  push Not at hh
  obtain ⟨d, hd⟩ := hh
  refine ⟨d, ?_, ?_⟩
  · obtain ⟨n, _, t, _, hlt⟩ := hd 0
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hlt
  · intro N
    obtain ⟨n, hn, t, ⟨P, rfl, rfl⟩, hlt⟩ := hd N
    exact ⟨P, hn, hlt⟩

/-- A nonzero `ncard` already gives finiteness. Among radius-one spheres the center
projection is injective, and its image inherits the three-rich traces. -/
private theorem centers_of_positive_count (P : Finset ℝ²) (hpos : 0 < (richSpheres P).ncard) :
    ∃ C : Finset ℝ², C.card = (richSpheres P).ncard ∧
      ∀ c ∈ C, 3 ≤ (P.filter fun p => dist p c = 1).card := by
  classical
  let hf := Set.finite_of_ncard_pos hpos
  let S := hf.toFinset
  have hS {s : Sphere ℝ²} (hs : s ∈ S) : s ∈ richSpheres P := hf.mem_toFinset.mp hs
  have hinj : Set.InjOn Sphere.center (S : Set (Sphere ℝ²)) := by
    intro s hs t ht he
    exact Sphere.ext he ((hS hs).1.trans (hS ht).1.symm)
  refine ⟨S.image Sphere.center, (card_image_of_injOn hinj).trans
    (Set.ncard_eq_toFinset_card _ hf).symm, ?_⟩
  intro c hc
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
  obtain ⟨hr, h3⟩ := hS hs
  rw [← Set.ncard_coe_finset, coe_filter]
  simpa only [Finset.mem_coe, mem_sphere, hr] using h3

private theorem choose_triples (P C : Finset ℝ²)
    (hrich : ∀ c ∈ C, 3 ≤ (P.filter fun p => dist p c = 1).card) :
    ∃ tri : ℝ² → Finset ℝ²,
      ∀ c ∈ C, tri c ⊆ P ∧ (tri c).card = 3 ∧ ∀ p ∈ tri c, dist p c = 1 := by
  classical
  choose U hU hcard using fun c : C => exists_subset_card_eq (hrich c c.2)
  refine ⟨fun c => if hc : c ∈ C then U ⟨c, hc⟩ else ∅, ?_⟩
  intro c hc
  simp only [dif_pos hc]
  exact ⟨(hU ⟨c, hc⟩).trans (filter_subset ..), hcard ⟨c, hc⟩,
    fun _ hp => (mem_filter.mp (hU ⟨c, hc⟩ hp)).2⟩

/-- A bad polynomial value of a squared distance puts the distance in a finite set. -/
private theorem exists_root_distances (F : Finset (Polynomial ℚ)) :
    ∃ D : Finset ℝ, ∀ x : ℝ, 0 ≤ x → ∀ f ∈ F, f ≠ 0 → Polynomial.aeval (x ^ 2) f = 0 → x ∈ D := by
  classical
  refine ⟨F.biUnion (fun f => (f.aroots ℝ).toFinset.image Real.sqrt), ?_⟩
  intro x hx f hf hne hz
  exact mem_biUnion.mpr ⟨f, hf, mem_image.mpr ⟨x ^ 2,
    Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hne, hz⟩), Real.sqrt_sq hx⟩⟩

/-- Failure of the exact unit-circle little-o bound supplies a uniform density denominator.
After any finite list of nonzero polynomial tests is specified, arbitrarily large inputs
can be chosen with every squared chord of each designated triple avoiding their roots. -/
theorem dense_of_not_littleO
    (h : ¬ (fun n : ℕ => (Count n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) :
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, ∀ F : Finset (Polynomial ℚ),
      ∃ (P C : Finset ℝ²) (tri : ℝ² → Finset ℝ²),
        N ≤ P.card ∧ P.card ^ 2 ≤ d * C.card ∧
        (∀ c ∈ C, tri c ⊆ P ∧ (tri c).card = 3 ∧ ∀ p ∈ tri c, dist p c = 1) ∧
        (∀ c ∈ C, ∀ p ∈ tri c, ∀ q ∈ tri c, p ≠ q → ∀ f ∈ F, f ≠ 0 →
          Polynomial.aeval ((dist p q) ^ 2) f ≠ 0) := by
  obtain ⟨d, hd, hlarge⟩ := large_counts h
  refine ⟨2 * d, Nat.mul_pos (by decide) hd, ?_⟩
  intro N F
  obtain ⟨D, hD⟩ := exists_root_distances F
  obtain ⟨P, hn, hcount⟩ := hlarge (max N ((4 * d) ^ 2 * (1 + 2 * D.card ^ 2)))
  obtain ⟨hN, hthreshold⟩ := max_le_iff.mp hn
  have hpos : 0 < (richSpheres P).ncard := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hcount
  obtain ⟨C, hC, hrich⟩ := centers_of_positive_count P hpos
  obtain ⟨G, hGC, hden, hdist⟩ := exists_avoiding_centers P C D d
    (by simpa only [hC] using hcount.le) hthreshold
  obtain ⟨tri, htri⟩ := choose_triples P G (fun c hc => hrich c (hGC hc))
  refine ⟨P, G, tri, hN, hden, htri, ?_⟩
  intro c hc p hp q hq hpq f hf hne hzero
  obtain ⟨hsub, _, hunit⟩ := htri c hc
  exact hdist c hc p (hsub hp) (hunit p hp) q (hsub hq) (hunit q hq) hpq
    (hD _ dist_nonneg f hf hne hzero)

end Erdos104.FiniteInput
