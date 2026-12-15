import FormalConjecturesUtil

/-!
# Elementary partial results for Erdős problem 89

For a finite planar set `s`, let `D(s)` be its number of distinct distances.
Two distinct points of `s` serve as centers: every other point is mapped to
its two distances from the centers. Two circles with distinct centers meet in
at most two points, so `s.card ≤ 2 * D(s)^2 + 2`. If the points lie on one
circle, a single distance from a point of the set suffices, giving the stronger
linear bound `s.card ≤ 2 * D(s) + 1`. This also bounds the size of a concyclic
subset of any planar configuration.

The unconditional bound for arbitrary configurations gives only a square-root
lower bound, not the conjectured bound. The final equivalence restates the
conjecture as a uniform bound on all finite planar configurations; it does not
establish either side of that equivalence.
-/

open Filter Asymptotics
open scoped EuclideanGeometry

namespace Erdos89Partial

variable {X : Type*} [MetricSpace X]

lemma distanceSet_mem_iff (s : Finset X) (r : ℝ) :
    r ∈ distanceSet s ↔ ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ dist p q = r := by
  classical
  simp only [distanceSet, Finset.mem_image, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq, hne⟩, h⟩
    exact ⟨p, hp, q, hq, hne, h⟩
  · rintro ⟨p, hp, q, hq, hne, h⟩
    exact ⟨(p, q), ⟨hp, hq, hne⟩, h⟩

/-- Adding points cannot reduce the number of distinct distances. -/
lemma distinctDistances_mono {t s : Finset X} (h : t ⊆ s) :
    distinctDistances t ≤ distinctDistances s := by
  classical
  apply Finset.card_le_card
  intro d hd
  obtain ⟨p, hp, q, hq, hpq, hd⟩ := (distanceSet_mem_iff t d).mp hd
  exact (distanceSet_mem_iff s d).mpr ⟨p, h hp, q, h hq, hpq, hd⟩

lemma count_pos (s : Finset X) (h : 1 < s.card) : 0 < distinctDistances s := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h
  change 0 < (distanceSet s).card
  apply Finset.card_pos.mpr
  exact ⟨dist p q, (distanceSet_mem_iff s (dist p q)).mpr ⟨p, hp, q, hq, hpq, rfl⟩⟩

lemma minimum_le (s : Finset X) :
    minimalDistinctDistances X s.card ≤ distinctDistances s := by
  exact Nat.sInf_le ⟨s, rfl, rfl⟩

lemma minimum_attained [Infinite X] (n : ℕ) :
    ∃ s : Finset X, s.card = n ∧ distinctDistances s = minimalDistinctDistances X n := by
  have hne : {m : ℕ | ∃ s : Finset X, s.card = n ∧ distinctDistances s = m}.Nonempty := by
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X n
    exact ⟨distinctDistances s, s, hs, rfl⟩
  exact Nat.sInf_mem hne

lemma minimum_pos [Infinite X] {n : ℕ} (hn : 2 ≤ n) :
    0 < minimalDistinctDistances X n := by
  obtain ⟨s, hs, hmin⟩ := minimum_attained (X := X) n
  rw [← hmin]
  apply count_pos
  omega

/-- Two distinct centers give distance-pair fibers of size at most two. -/
lemma fiber_card_le_two (a b : ℝ²) (hab : a ≠ b) (t : Finset ℝ²) (r : ℝ × ℝ) :
    (t.filter fun x => (dist x a, dist x b) = r).card ≤ 2 := by
  classical
  by_contra h
  have hthree : 2 < (t.filter fun x => (dist x a, dist x b) = r).card := by omega
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp hthree
  have hu' := (Finset.mem_filter.mp hu).2
  have hv' := (Finset.mem_filter.mp hv).2
  have hw' := (Finset.mem_filter.mp hw).2
  have result : w = u ∨ w = v :=
    EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (V := ℝ²) (P := ℝ²) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hab huv
      (congrArg Prod.fst hu') (congrArg Prod.fst hv') (congrArg Prod.fst hw')
      (congrArg Prod.snd hu') (congrArg Prod.snd hv') (congrArg Prod.snd hw')
  rcases result with hwu | hwv
  · exact huw hwu.symm
  · exact hvw hwv.symm

/-- A zero-radius circle contains at most one point of a finite configuration. -/
lemma plane_zero_radius_card_le_one (s : Finset ℝ²) (c : ℝ²)
    (hs : ∀ p ∈ s, dist p c = 0) : s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  exact (dist_eq_zero.mp (hs p hp)).trans (dist_eq_zero.mp (hs q hq)).symm

/--
A finite planar set on a circle has at least half as many distinct distances as
non-base points. The statement includes empty and singleton sets, radius zero,
and arbitrary centers (which need not themselves belong to the set).
-/
theorem plane_concyclic_linear_lower_bound (s : Finset ℝ²) (c : ℝ²) (r : ℝ)
    (hs : ∀ p ∈ s, dist p c = r) :
    s.card ≤ 2 * distinctDistances s + 1 := by
  classical
  by_cases hr : r = 0
  · have hs0 : ∀ p ∈ s, dist p c = 0 := by simpa [hr] using hs
    have hcard := plane_zero_radius_card_le_one s c hs0
    omega
  by_cases hsmall : s.card ≤ 1
  · omega
  have hlarge : 1 < s.card := by omega
  obtain ⟨a, ha, _, _, _⟩ := Finset.one_lt_card.mp hlarge
  -- A point on a nonzero-radius circle cannot be its center.
  have hac : a ≠ c := by
    intro heq
    have hr0 : r = 0 := by simpa [heq] using (hs a ha).symm
    exact hr hr0
  let t := s \ {a}
  have hsub : ({a} : Finset ℝ²) ⊆ s := Finset.singleton_subset_iff.mpr ha
  have htcard : t.card + 1 = s.card := by
    simpa [t] using Finset.card_sdiff_add_card_eq_card hsub
  have hmap : ∀ x ∈ t, dist x a ∈ distanceSet s := by
    intro x hx
    have hxs : x ∈ s := (Finset.mem_sdiff.mp hx).1
    have hxa : x ≠ a := by
      intro heq
      exact (Finset.mem_sdiff.mp hx).2 (by simp [heq])
    exact (distanceSet_mem_iff s (dist x a)).mpr ⟨x, hxs, a, ha, hxa, rfl⟩
  have hfib : ∀ d ∈ distanceSet s, (t.filter fun x => dist x a = d).card ≤ 2 := by
    intro d _
    have heq : (t.filter fun x => dist x a = d) =
        t.filter (fun x => (dist x c, dist x a) = (r, d)) := by
      ext x
      simp only [Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, hxa⟩
        exact ⟨hx, hs x (Finset.mem_sdiff.mp hx).1, hxa⟩
      · rintro ⟨hx, _, hxa⟩
        exact ⟨hx, hxa⟩
    rw [heq]
    exact fiber_card_le_two c a hac.symm t (r, d)
  have hc := Finset.card_le_mul_card_image_of_maps_to hmap 2 hfib
  change t.card ≤ 2 * distinctDistances s at hc
  omega

/-- A concyclic subset forces the same linear bound on the full configuration. -/
theorem plane_concyclic_subset_linear_lower_bound (s t : Finset ℝ²) (hsub : t ⊆ s)
    (c : ℝ²) (r : ℝ) (ht : ∀ p ∈ t, dist p c = r) :
    t.card ≤ 2 * distinctDistances s + 1 := by
  have h := plane_concyclic_linear_lower_bound t c r ht
  have hmono := distinctDistances_mono hsub
  omega

/-- Every planar configuration with at least two points obeys the quadratic bound. -/
theorem plane_quadratic_lower_bound (s : Finset ℝ²) (hs : 2 ≤ s.card) :
    s.card ≤ 2 * (distinctDistances s)^2 + 2 := by
  classical
  have hcard : 1 < s.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  let t := s \ {a, b}
  let ds := distanceSet s
  let f : ℝ² → ℝ × ℝ := fun x => (dist x a, dist x b)
  have hsub : ({a, b} : Finset ℝ²) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have htcard : t.card + 2 = s.card := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    simpa [t, Finset.card_pair hab] using h
  have hmap : ∀ x ∈ t, f x ∈ ds ×ˢ ds := by
    intro x hx
    have hxs : x ∈ s := (Finset.mem_sdiff.mp hx).1
    have hxnot : x ∉ ({a, b} : Finset ℝ²) := (Finset.mem_sdiff.mp hx).2
    have hxa : x ≠ a := by
      intro heq
      apply hxnot
      simp [heq]
    have hxb : x ≠ b := by
      intro heq
      apply hxnot
      simp [heq]
    apply Finset.mem_product.mpr
    constructor
    · exact (distanceSet_mem_iff s (dist x a)).mpr ⟨x, hxs, a, ha, hxa, rfl⟩
    · exact (distanceSet_mem_iff s (dist x b)).mpr ⟨x, hxs, b, hb, hxb, rfl⟩
  have hfib : ∀ r ∈ ds ×ˢ ds, (t.filter fun x => f x = r).card ≤ 2 := by
    intro r _
    exact fiber_card_le_two a b hab t r
  have hc := Finset.card_le_mul_card_image_of_maps_to hmap 2 hfib
  rw [Finset.card_product] at hc
  change t.card ≤ 2 * (distinctDistances s * distinctDistances s) at hc
  nlinarith [htcard]

/-- The same bound for the minimum number of distances among `n` planar points. -/
theorem plane_minimum_quadratic_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    n ≤ 2 * (minimalDistinctDistances ℝ² n)^2 + 2 := by
  obtain ⟨s, hs, hd⟩ := minimum_attained (X := ℝ²) n
  have h := plane_quadratic_lower_bound s (by omega)
  simpa only [hs, hd] using h

/-- For `n ≥ 4`, the minimum number of distances is at least `√n / 2`. -/
theorem plane_minimum_sqrt_lower_bound {n : ℕ} (hn : 4 ≤ n) :
    Real.sqrt (n : ℝ) ≤ 2 * (minimalDistinctDistances ℝ² n : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have h := plane_minimum_quadratic_lower_bound (n := n) (by omega)
    have hreal : (n : ℝ) ≤ 2 * (minimalDistinctDistances ℝ² n : ℝ)^2 + 2 := by
      exact_mod_cast h
    have hnreal : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith

/-- An unconditional, weaker asymptotic lower bound: `D(n)` is at least of order `√n`. -/
theorem plane_sqrt_isBigO_minimum :
    (fun n : ℕ => Real.sqrt (n : ℝ)) =O[atTop]
      (fun n => (minimalDistinctDistances ℝ² n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact plane_minimum_sqrt_lower_bound hn

/--
For a sequence of eventually nontrivial configurations, the size of any
concyclic subset is `O` of the number of distances in the full configuration.
The centers and radii may vary with the index.
-/
theorem plane_concyclic_subset_card_isBigO_distances
    (s t : ℕ → Finset ℝ²)
    (hsub : ∀ᶠ n in atTop, t n ⊆ s n)
    (hcircle : ∀ᶠ n in atTop,
      ∃ (c : ℝ²) (r : ℝ), ∀ p ∈ t n, dist p c = r)
    (hnontriv : ∀ᶠ n in atTop, 2 ≤ (s n).card) :
    (fun n => ((t n).card : ℝ)) =O[atTop]
      (fun n => (distinctDistances (s n) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, ?_⟩
  filter_upwards [hsub, hcircle, hnontriv] with n hnsub hncirc hncard
  obtain ⟨c, r, hncirc⟩ := hncirc
  have h := plane_concyclic_subset_linear_lower_bound (s n) (t n) hnsub c r hncirc
  have hdpos : 0 < distinctDistances (s n) := count_pos _ (by omega)
  have hreal : ((t n).card : ℝ) ≤ 2 * (distinctDistances (s n) : ℝ) + 1 := by
    exact_mod_cast h
  have hdge : (1 : ℝ) ≤ (distinctDistances (s n) : ℝ) := by
    have hn : 1 ≤ distinctDistances (s n) := by omega
    exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  linarith

/--
A sequence of `n`-point configurations with a positive fraction of its points
on a circle has linearly many distinct distances. This is conditional on the
specified subsets; it is not a bound for arbitrary configurations.
-/
theorem plane_linear_isBigO_of_large_concyclic_subset
    (s t : ℕ → Finset ℝ²) (α : ℝ) (hα : 0 < α)
    (hs : ∀ᶠ n in atTop, (s n).card = n)
    (hsub : ∀ᶠ n in atTop, t n ⊆ s n)
    (hcircle : ∀ᶠ n in atTop,
      ∃ (c : ℝ²) (r : ℝ), ∀ p ∈ t n, dist p c = r)
    (hlarge : ∀ᶠ n : ℕ in atTop, α * (n : ℝ) ≤ ((t n).card : ℝ)) :
    (fun n : ℕ => (n : ℝ)) =O[atTop]
      (fun n => (distinctDistances (s n) : ℝ)) := by
  have hnontriv : ∀ᶠ n : ℕ in atTop, 2 ≤ (s n).card := by
    filter_upwards [hs, Filter.eventually_ge_atTop 2] with n hn h2
    omega
  have htarget : (fun n : ℕ => (n : ℝ)) =O[atTop]
      (fun n => ((t n).card : ℝ)) := by
    rw [Asymptotics.isBigO_iff'']
    refine ⟨α, hα, ?_⟩
    filter_upwards [hlarge] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hn
  exact htarget.trans
    (plane_concyclic_subset_card_isBigO_distances s t hsub hcircle hnontriv)

/--
If the chosen concyclic subsets have size at least a positive multiple of
`n / √(log n)`, then that rate is `O` of the distance count for this sequence.
In particular, the conclusion concerns the given configurations, not the
unrestricted minimum over all configurations.
-/
theorem plane_log_rate_isBigO_of_large_concyclic_subset
    (s t : ℕ → Finset ℝ²) (α : ℝ) (hα : 0 < α)
    (hs : ∀ᶠ n in atTop, (s n).card = n)
    (hsub : ∀ᶠ n in atTop, t n ⊆ s n)
    (hcircle : ∀ᶠ n in atTop,
      ∃ (c : ℝ²) (r : ℝ), ∀ p ∈ t n, dist p c = r)
    (hlarge : ∀ᶠ n : ℕ in atTop,
      α * ((n : ℝ) / (n : ℝ).log.sqrt) ≤ ((t n).card : ℝ)) :
    (fun n : ℕ => (n : ℝ) / (n : ℝ).log.sqrt) =O[atTop]
      (fun n => (distinctDistances (s n) : ℝ)) := by
  have hnontriv : ∀ᶠ n : ℕ in atTop, 2 ≤ (s n).card := by
    filter_upwards [hs, Filter.eventually_ge_atTop 2] with n hn h2
    omega
  have htarget : (fun n : ℕ => (n : ℝ) / (n : ℝ).log.sqrt) =O[atTop]
      (fun n => ((t n).card : ℝ)) := by
    rw [Asymptotics.isBigO_iff'']
    refine ⟨α, hα, ?_⟩
    filter_upwards [hlarge] with n hn
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hn
  exact htarget.trans
    (plane_concyclic_subset_card_isBigO_distances s t hsub hcircle hnontriv)

/--
The exact Big-O proposition in the problem is equivalent to one positive
constant working for every finite planar configuration. For zero or one point
the numerator divided by the square root of the logarithm is zero in `ℝ`.
This equivalence is a reformulation, not a proof of the conjecture.
-/
theorem conjecture_iff_uniform_configuration_bound :
    ((fun (n : ℕ) => n/(n : ℝ).log.sqrt) =O[atTop]
      (fun n => (minimalDistinctDistances ℝ² n : ℝ))) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ s : Finset ℝ²,
      c * ((s.card : ℝ) / (s.card : ℝ).log.sqrt) ≤ (distinctDistances s : ℝ) := by
  constructor
  · intro h
    obtain ⟨C, hCpos, hC⟩ := Asymptotics.bound_of_isBigO_nat_atTop h
    refine ⟨C⁻¹, inv_pos.mpr hCpos, ?_⟩
    intro s
    by_cases hs : 2 ≤ s.card
    · have hminpos : 0 < minimalDistinctDistances ℝ² s.card := minimum_pos hs
      have hminne : (minimalDistinctDistances ℝ² s.card : ℝ) ≠ 0 := by
        exact_mod_cast hminpos.ne'
      have bound := hC hminne
      change ‖(s.card : ℝ) / (s.card : ℝ).log.sqrt‖ ≤
        C * ‖(minimalDistinctDistances ℝ² s.card : ℝ)‖ at bound
      rw [Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)),
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at bound
      have bound' : C⁻¹ * ((s.card : ℝ) / (s.card : ℝ).log.sqrt) ≤
          (minimalDistinctDistances ℝ² s.card : ℝ) := by
        rwa [inv_mul_le_iff₀ hCpos]
      apply bound'.trans
      exact_mod_cast minimum_le s
    · have hsmall : s.card = 0 ∨ s.card = 1 := by omega
      rcases hsmall with hzero | hone
      · simp [hzero]
      · simp [hone]
  · rintro ⟨c, hc, hbound⟩
    rw [Asymptotics.isBigO_iff'']
    refine ⟨c, hc, ?_⟩
    filter_upwards with n
    obtain ⟨s, hs, hmin⟩ := minimum_attained (X := ℝ²) n
    have h := hbound s
    rw [hs, hmin] at h
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact h

/-- The asymptotic conjecture expressed as an eventual uniform lower bound for
all configurations. This is a logical equivalence, not a proof of the bound. -/
theorem conjecture_iff_eventual_configuration_bound :
    ((fun (n : ℕ) => n / (n : ℝ).log.sqrt) =O[atTop]
      (fun n => (minimalDistinctDistances ℝ² n : ℝ))) ↔
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ s : Finset ℝ², s.card = n →
      c * ((n : ℝ) / (n : ℝ).log.sqrt) ≤ (distinctDistances s : ℝ) := by
  rw [Asymptotics.isBigO_iff'']
  simp only [Filter.eventually_atTop]
  constructor
  · rintro ⟨c, hc, N, hN⟩
    refine ⟨c, hc, N, ?_⟩
    intro n hn s hs
    have h := hN n hn
    change c * ‖(n : ℝ) / (n : ℝ).log.sqrt‖ ≤
      ‖(minimalDistinctDistances ℝ² n : ℝ)‖ at h
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at h
    have hm := minimum_le s
    rw [hs] at hm
    exact h.trans (by exact_mod_cast hm)
  · rintro ⟨c, hc, N, hN⟩
    refine ⟨c, hc, N, ?_⟩
    intro n hn
    obtain ⟨s, hs, hd⟩ := minimum_attained (X := ℝ²) n
    have h := hN n hn s hs
    rw [hd] at h
    change c * ‖(n : ℝ) / (n : ℝ).log.sqrt‖ ≤
      ‖(minimalDistinctDistances ℝ² n : ℝ)‖
    rwa [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]

/-- A disproof would require configurations of arbitrarily large sizes that
violate every positive constant. This is an exact negation equivalence; no such
configurations are asserted to exist. -/
theorem conjecture_neg_iff_arbitrarily_bad_configurations :
    (¬ ((fun (n : ℕ) => n / (n : ℝ).log.sqrt) =O[atTop]
      (fun n => (minimalDistinctDistances ℝ² n : ℝ)))) ↔
    ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∃ s : Finset ℝ², s.card = n ∧
        (distinctDistances s : ℝ) < c * ((n : ℝ) / (n : ℝ).log.sqrt) := by
  rw [conjecture_iff_eventual_configuration_bound]
  push Not
  rfl

end Erdos89Partial
