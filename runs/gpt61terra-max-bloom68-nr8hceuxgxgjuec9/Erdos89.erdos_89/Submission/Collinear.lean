import Submission.SupportingLine

/-!
# Collinear subsets and distinct distances

A finite collinear set has an extreme point from which all distances to the
other points are distinct. Thus a collinear subset of a configuration contains
at most one more point than the total number of distinct distances. In fact,
the geometric argument works in every real normed space, not just the plane.

The final results give conditional asymptotic bounds for configurations with
large collinear subsets. They do not prove the unrestricted Erdős conjecture.
-/

open Filter Asymptotics
open scoped EuclideanGeometry

namespace Erdos89Collinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mathlib's collinearity is exactly containment in a (possibly degenerate)
parametrized affine line. -/
theorem collinear_iff_affine_parametric (t : Finset E) :
    Collinear ℝ (t : Set E) ↔
      ∃ c v : E, ∀ p ∈ t, ∃ r : ℝ, p = c + r • v := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  simp only [vadd_eq_add, add_comm, Finset.mem_coe]

/-- A nonempty finite set on an affine line has an endpoint `a`, in the sense
that all of its points lie on one ray based at `a`. The direction may be zero. -/
theorem exists_extreme_of_affine_parametric (t : Finset E) (ht : t.Nonempty)
    (hline : ∃ c v : E, ∀ p ∈ t, ∃ r : ℝ, p = c + r • v) :
    ∃ a ∈ t, ∃ v : E, ∀ p ∈ t, ∃ r : ℝ, 0 ≤ r ∧ p = a + r • v := by
  classical
  obtain ⟨c, v, hline⟩ := hline
  -- Assign a parameter to each point of `t`; the values off `t` are irrelevant.
  let f (p : E) : ℝ := if hp : p ∈ t then Classical.choose (hline p hp) else 0
  have hf (p : E) (hp : p ∈ t) : p = c + f p • v := by
    dsimp only [f]
    rw [dif_pos hp]
    exact Classical.choose_spec (hline p hp)
  obtain ⟨a, ha, hmin⟩ := t.exists_min_image f ht
  refine ⟨a, ha, v, ?_⟩
  intro p hp
  refine ⟨f p - f a, sub_nonneg.mpr (hmin p hp), ?_⟩
  calc
    p = c + f p • v := hf p hp
    _ = (c + f a • v) + (f p - f a) • v := by rw [sub_smul]; abel
    _ = a + (f p - f a) • v :=
      congrArg (fun z : E => z + (f p - f a) • v) (hf a ha).symm

/-- On any ray, distance from its origin is injective, including the
zero-direction (singleton) ray. -/
theorem dist_injective_on_ray (a v : E) :
    Set.InjOn (fun p : E => dist p a)
      {p : E | ∃ r : ℝ, 0 ≤ r ∧ p = a + r • v} := by
  intro x hx y hy hdist
  obtain ⟨r, hr, hx⟩ := hx
  obtain ⟨s, hs, hy⟩ := hy
  by_cases hv : v = 0
  · simp only [hv, smul_zero, add_zero] at hx hy
    exact hx.trans hy.symm
  · have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hdx : dist x a = r * ‖v‖ := by
      rw [hx, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hr]
    have hdy : dist y a = s * ‖v‖ := by
      rw [hy, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hs]
    have hrs : r = s := mul_right_cancel₀ hvnorm (by rw [← hdx, ← hdy]; exact hdist)
    rw [hx, hy, hrs]

/-- A nonempty finite collinear set has an extreme point in the set, and
distance to that point is injective on the whole set. -/
theorem exists_extreme_injective_collinear (t : Finset E) (hne : t.Nonempty)
    (ht : Collinear ℝ (t : Set E)) :
    ∃ a ∈ t, ∃ v : E,
      (∀ p ∈ t, ∃ r : ℝ, 0 ≤ r ∧ p = a + r • v) ∧
      (t : Set E).InjOn (fun x => dist x a) := by
  obtain ⟨a, ha, v, hray⟩ := exists_extreme_of_affine_parametric t hne
    ((collinear_iff_affine_parametric t).mp ht)
  refine ⟨a, ha, v, hray, ?_⟩
  intro x hx y hy hd
  exact (dist_injective_on_ray a v) (hray x hx) (hray y hy) hd

/-- Every collinear subset `t` of a finite configuration `s` has at most
`D(s) + 1` points, where `D(s)` counts nonzero distances between points of
`s`. This includes empty sets and singletons, and works in any real normed
space. -/
theorem collinear_subset_card_le (s t : Finset E) (hsub : t ⊆ s)
    (ht : Collinear ℝ (t : Set E)) : t.card ≤ distinctDistances s + 1 := by
  classical
  by_cases hne : t.Nonempty
  · obtain ⟨a, ha, v, hray, hinj⟩ := exists_extreme_injective_collinear t hne ht
    have hc : (t.erase a).card ≤ distinctDistances s := by
      change (t.erase a).card ≤ (distanceSet s).card
      refine Finset.card_le_card_of_injOn (fun x => dist x a) ?_ ?_
      · intro x hx
        obtain ⟨hxa, hxt⟩ := Finset.mem_erase.mp hx
        exact (Erdos89Partial.distanceSet_mem_iff s (dist x a)).mpr
          ⟨x, hsub hxt, a, hsub ha, hxa, rfl⟩
      · intro x hx y hy hxy
        exact hinj (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2 hxy
    have hcard := Finset.card_erase_add_one ha
    omega
  · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [ht0]

/-- The requested specialization to the Euclidean plane. -/
theorem plane_collinear_subset_card_le (s t : Finset ℝ²) (hsub : t ⊆ s)
    (ht : Collinear ℝ (t : Set ℝ²)) : t.card ≤ distinctDistances s + 1 :=
  collinear_subset_card_le s t hsub ht

/-- With at least two points in the ambient set, the additive constant may
be absorbed, yielding `|t| ≤ 2 D(s)`. -/
theorem collinear_subset_card_le_twice (s t : Finset E) (hsub : t ⊆ s)
    (ht : Collinear ℝ (t : Set E)) (hs : 2 ≤ s.card) :
    t.card ≤ 2 * distinctDistances s := by
  have h := collinear_subset_card_le s t hsub ht
  have hd := Erdos89Partial.count_pos s (by omega)
  omega

/-- Quantitative conditional bound: if the indicated subset of every
sufficiently large `n`-point configuration has at least
`α n / √(log n)` points, then it determines at least half that quantity of
ambient distinct distances. No claim is made for configurations without
such a subset. -/
theorem plane_log_rate_eventually_of_large_collinear_subset
    (s t : ℕ → Finset ℝ²) (α : ℝ)
    (hs : ∀ᶠ n in atTop, (s n).card = n)
    (hsub : ∀ᶠ n in atTop, t n ⊆ s n)
    (hline : ∀ᶠ n in atTop, Collinear ℝ ((t n : Finset ℝ²) : Set ℝ²))
    (hlarge : ∀ᶠ n : ℕ in atTop,
      α * ((n : ℝ) / (n : ℝ).log.sqrt) ≤ ((t n).card : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      (α / 2) * ((n : ℝ) / (n : ℝ).log.sqrt) ≤
        (distinctDistances (s n) : ℝ) := by
  filter_upwards [hs, hsub, hline, hlarge, Filter.eventually_ge_atTop 2]
    with n hn hns hnl hng hn2
  have hc := collinear_subset_card_le_twice (s n) (t n) hns hnl (by omega)
  have hc' : ((t n).card : ℝ) ≤ 2 * (distinctDistances (s n) : ℝ) := by
    exact_mod_cast hc
  linarith

/-- For a sequence of `n`-point configurations with a collinear subset of
size `Ω(n / √(log n))`, the number of ambient distinct distances is
`Ω(n / √(log n))`. This is a conditional result for the given sequence only. -/
theorem plane_log_rate_isBigO_of_large_collinear_subset
    (s t : ℕ → Finset ℝ²) (α : ℝ) (hα : 0 < α)
    (hs : ∀ᶠ n in atTop, (s n).card = n)
    (hsub : ∀ᶠ n in atTop, t n ⊆ s n)
    (hline : ∀ᶠ n in atTop, Collinear ℝ ((t n : Finset ℝ²) : Set ℝ²))
    (hlarge : ∀ᶠ n : ℕ in atTop,
      α * ((n : ℝ) / (n : ℝ).log.sqrt) ≤ ((t n).card : ℝ)) :
    (fun n : ℕ => (n : ℝ) / (n : ℝ).log.sqrt) =O[atTop]
      (fun n => (distinctDistances (s n) : ℝ)) := by
  rw [Asymptotics.isBigO_iff'']
  refine ⟨α / 2, by positivity, ?_⟩
  filter_upwards [plane_log_rate_eventually_of_large_collinear_subset
    s t α hs hsub hline hlarge] with n hn
  rw [Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)),
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact hn


/- The bound is sharp: consecutive points on an ordinary horizontal line
realize exactly `n - 1` distinct distances. -/

private noncomputable def linePoint (n : ℕ) : ℝ² :=
  EuclideanSpace.single 0 (n : ℝ)

private lemma linePoint_injective : Function.Injective linePoint := by
  intro i j hij
  have heq := congrArg (fun p : ℝ² => p 0) hij
  have heq' : (i : ℝ) = (j : ℝ) := by
    simpa [linePoint, PiLp.single_apply] using heq
  exact_mod_cast heq'

private lemma linePoint_dist (i j : ℕ) :
    dist (linePoint i) (linePoint j) = (Nat.dist i j : ℝ) := by
  rw [linePoint, linePoint, PiLp.dist_single_same, Real.dist_eq]
  rcases le_total i j with hij | hji
  · rw [Nat.dist_eq_sub_of_le hij, Nat.cast_sub hij, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (by exact_mod_cast hij)
  · rw [Nat.dist_eq_sub_of_le_right hji, Nat.cast_sub hji, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast hji)

private noncomputable def linePoints (n : ℕ) : Finset ℝ² :=
  (Finset.range n).image linePoint

private lemma linePoints_card (n : ℕ) : (linePoints n).card = n := by
  unfold linePoints
  rw [Finset.card_image_of_injective _ linePoint_injective, Finset.card_range]

private lemma linePoints_collinear (n : ℕ) : Collinear ℝ (linePoints n : Set ℝ²) := by
  apply (collinear_iff_affine_parametric (linePoints n)).mpr
  refine ⟨0, linePoint 1, ?_⟩
  intro p hp
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
  refine ⟨(k : ℝ), ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [linePoint]

private lemma linePoints_count_le (n : ℕ) : distinctDistances (linePoints n) ≤ n - 1 := by
  classical
  have hsubset : distanceSet (linePoints n) ⊆
      (Finset.Ico 1 n).image (fun k : ℕ => (k : ℝ)) := by
    intro r hr
    obtain ⟨p, hp, q, hq, hpq, hdist⟩ :=
      (Erdos89Partial.distanceSet_mem_iff (linePoints n) r).mp hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have hij : i ≠ j := by
      intro heq
      subst j
      exact hpq rfl
    apply Finset.mem_image.mpr
    refine ⟨Nat.dist i j, Finset.mem_Ico.mpr ⟨Nat.dist_pos_of_ne hij, ?_⟩, ?_⟩
    · simp only [Finset.mem_range] at hi hj
      unfold Nat.dist
      omega
    · exact (linePoint_dist i j).symm.trans hdist
  calc
    distinctDistances (linePoints n) ≤
        ((Finset.Ico 1 n).image (fun k : ℕ => (k : ℝ))).card :=
      Finset.card_le_card hsubset
    _ ≤ (Finset.Ico 1 n).card := Finset.card_image_le
    _ = n - 1 := Nat.card_Ico 1 n

private lemma linePoints_count (n : ℕ) : distinctDistances (linePoints n) = n - 1 := by
  have h := plane_collinear_subset_card_le (linePoints n) (linePoints n)
    (Finset.Subset.refl _) (linePoints_collinear n)
  rw [linePoints_card] at h
  have hle := linePoints_count_le n
  omega

/-- For every `n`, there is an `n`-point collinear planar configuration with
exactly `n - 1` distinct distances (natural subtraction). Hence the additive
constant in the subset bound is sharp for every positive `n`. -/
theorem plane_collinear_examples_sharp (n : ℕ) :
    ∃ s : Finset ℝ², s.card = n ∧ Collinear ℝ (s : Set ℝ²) ∧
      distinctDistances s = n - 1 :=
  ⟨linePoints n, linePoints_card n, linePoints_collinear n, linePoints_count n⟩

/-- Equally spaced collinear points give an upper bound on the minimum. -/
theorem plane_minimum_le_pred (n : ℕ) :
    minimalDistinctDistances ℝ² n ≤ n - 1 := by
  obtain ⟨s, hs, _, hd⟩ := plane_collinear_examples_sharp n
  have h := Erdos89Partial.minimum_le s
  simpa only [hs, hd] using h

/-- The asymptotic hypothesis is nonvacuous: the constructed collinear
configurations themselves have at least `n / √(log n)` points for all large
`n`, and they have exactly `n - 1` distances. -/
theorem plane_log_rate_hypothesis_satisfiable :
    ∃ s : ℕ → Finset ℝ²,
      (∀ n, (s n).card = n ∧ Collinear ℝ ((s n : Finset ℝ²) : Set ℝ²) ∧
        distinctDistances (s n) = n - 1) ∧
      (∀ᶠ n : ℕ in atTop,
        (n : ℝ) / (n : ℝ).log.sqrt ≤ ((s n).card : ℝ)) := by
  refine ⟨linePoints, ?_, ?_⟩
  · intro n
    exact ⟨linePoints_card n, linePoints_collinear n, linePoints_count n⟩
  · have hlim : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
    have hden : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.sqrt (Real.log (n : ℝ)) :=
      hlim.eventually (Filter.eventually_ge_atTop 1)
    filter_upwards [hden] with n hn
    rw [linePoints_card]
    exact div_le_self (Nat.cast_nonneg _) hn

end Erdos89Collinear
