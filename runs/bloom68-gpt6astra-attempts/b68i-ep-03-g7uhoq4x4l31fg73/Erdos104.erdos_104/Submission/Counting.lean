import FormalConjecturesUtil

/-!
# Counting lemmas for unit circles

Finiteness, attainment of the maximum, an equivalent uniform formulation, and
an elementary quadratic upper bound. These lemmas do not assume either target
theorem from `Submission.Spec`.
-/
open Filter
open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104Structure

def circles (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

lemma circle_eq_of_three {s t : Sphere ℝ²} {a b c : ℝ²}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (ha' : a ∈ t) (hb' : b ∈ t) (hc' : c ∈ t) : s = t := by
  by_contra h
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (V := ℝ²) (by simp) h hab ha hb hc ha' hb' hc' with h | h
  · exact hac h.symm
  · exact hbc h.symm

lemma count_finite_and_le_choose (P : Finset ℝ²) :
    (circles P).Finite ∧ (circles P).ncard ≤ P.card.choose 3 := by
  classical
  have hchoose : ∀ s : circles P, ∃ T : Set ℝ²,
      T ⊆ {p ∈ (P : Set ℝ²) | p ∈ s.val} ∧ T.ncard = 3 := by
    intro s
    exact Set.exists_subset_card_eq s.property.2
  choose f hf hcard using hchoose
  have fin (s : circles P) : (f s).Finite :=
    P.finite_toSet.subset fun p hp => (hf s hp).1
  have hinj : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      (Set.two_lt_ncard_iff (fin s)).mp (by rw [hcard]; omega)
    exact circle_eq_of_three hab hac hbc (hf s ha).2 (hf s hb).2 (hf s hc).2
      (hf t (h ▸ ha)).2 (hf t (h ▸ hb)).2 (hf t (h ▸ hc)).2
  let T : Set (Set ℝ²) := {t ⊆ (P : Set ℝ²) | t.ncard = 3}
  have hT : T.Finite := P.finite_toSet.powerset.subset fun _ h => h.1
  have hmap : Set.MapsTo f Set.univ T := by
    intro s _
    exact ⟨fun p hp => (hf s hp).1, hcard s⟩
  have hfinit : (Set.univ : Set (circles P)).Finite :=
    hT.of_injOn hmap hinj.injOn
  have hbound : (Set.univ : Set (circles P)).ncard ≤ T.ncard :=
    Set.ncard_le_ncard_of_injOn f hmap hinj.injOn hT
  constructor
  · exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hfinit)
  · simpa [T, Set.ncard_powerset_ncard P.finite_toSet] using hbound

noncomputable def possible (n : ℕ) : Set ℕ :=
  {k | ∃ P : Finset ℝ², P.card = n ∧ (circles P).ncard = k}

lemma possible_nonempty (n : ℕ) : (possible n).Nonempty := by
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ℝ² n
  exact ⟨(circles P).ncard, P, hP, rfl⟩

lemma possible_bddAbove (n : ℕ) : BddAbove (possible n) := by
  refine ⟨n.choose 3, ?_⟩
  rintro k ⟨P, hP, rfl⟩
  simpa [hP] using (count_finite_and_le_choose P).2

lemma supremum_attained (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ (circles P).ncard = sSup (possible n) := by
  exact Nat.sSup_mem (possible_nonempty n) (possible_bddAbove n)

lemma formulation_iff_uniform_bound :
    ((fun n : ℕ => ((sSup (possible n) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → ((circles P).ncard : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  rw [Asymptotics.isLittleO_iff]
  simp only [Real.norm_natCast, norm_pow, Real.norm_natCast, eventually_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h hε
    refine ⟨N, ?_⟩
    intro P hP
    have hle : (circles P).ncard ≤ sSup (possible P.card) :=
      le_csSup (possible_bddAbove P.card) ⟨P, rfl, rfl⟩
    exact (Nat.cast_le.mpr hle).trans (hN P.card hP)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro n hn
    obtain ⟨P, hP, hcount⟩ := supremum_attained n
    simpa only [hP, hcount] using hN P (by simpa only [hP] using hn)

end Erdos104Structure

namespace Erdos104Structure

/-- The points of a finite configuration lying on a sphere. -/
noncomputable def pointsOn (P : Finset ℝ²) (s : Sphere ℝ²) : Finset ℝ² := by
  classical
  exact P.filter (fun p => p ∈ s)

@[simp] lemma card_pointsOn (P : Finset ℝ²) (s : Sphere ℝ²) :
    (pointsOn P s).card = {p ∈ (P : Set ℝ²) | p ∈ s}.ncard := by
  classical
  simpa only [pointsOn, Finset.coe_filter, Finset.mem_coe] using
    (Set.ncard_coe_finset (P.filter (fun p => p ∈ s))).symm

/-- The finite collection of qualifying unit circles. -/
noncomputable def circleFinset (P : Finset ℝ²) : Finset (Sphere ℝ²) :=
  (count_finite_and_le_choose P).1.toFinset

@[simp] lemma mem_circleFinset {P : Finset ℝ²} {s : Sphere ℝ²} :
    s ∈ circleFinset P ↔ s ∈ circles P := by
  exact Set.Finite.mem_toFinset _

@[simp] lemma card_circleFinset (P : Finset ℝ²) :
    (circleFinset P).card = (circles P).ncard := by
  exact (Set.ncard_eq_toFinset_card _ (count_finite_and_le_choose P).1).symm

/-- Swap a point and the center of a unit circle. -/
lemma center_mem_unit_sphere {s : Sphere ℝ²} (hs : s.radius = 1)
    {a : ℝ²} (ha : a ∈ s) : s.center ∈ (⟨a, 1⟩ : Sphere ℝ²) := by
  change dist s.center a = 1
  rw [dist_comm, ← hs]
  exact ha

/-- A third unit circle through two distinct points equals one of any two distinct
unit circles through those points. This is the planar sphere-intersection theorem
applied to the centers of the three circles. -/
lemma unit_circle_eq_of_pair {a b : ℝ²} (hab : a ≠ b)
    {s t u : Sphere ℝ²} (hs : s.radius = 1) (ht : t.radius = 1)
    (hu : u.radius = 1) (hst : s ≠ t)
    (has : a ∈ s) (hbs : b ∈ s) (hat : a ∈ t) (hbt : b ∈ t)
    (hau : a ∈ u) (hbu : b ∈ u) : u = s ∨ u = t := by
  have hcenters : s.center ≠ t.center := by
    intro h
    exact hst (Sphere.ext h (hs.trans ht.symm))
  have hdual : (⟨a, 1⟩ : Sphere ℝ²) ≠ (⟨b, 1⟩ : Sphere ℝ²) := by
    intro h
    exact hab (congrArg Sphere.center h)
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (V := ℝ²) (by simp) hdual hcenters
    (center_mem_unit_sphere hs has) (center_mem_unit_sphere ht hat)
    (center_mem_unit_sphere hu hau) (center_mem_unit_sphere hs hbs)
    (center_mem_unit_sphere ht hbt) (center_mem_unit_sphere hu hbu) with h | h
  · exact Or.inl (Sphere.ext h (hu.trans hs.symm))
  · exact Or.inr (Sphere.ext h (hu.trans ht.symm))

/-- Any finite family of unit circles through two distinct points has at most two members. -/
lemma unit_circles_through_pair_card_le_two {a b : ℝ²} (hab : a ≠ b)
    (C : Finset (Sphere ℝ²))
    (hC : ∀ s ∈ C, s.radius = 1 ∧ a ∈ s ∧ b ∈ s) : C.card ≤ 2 := by
  classical
  by_contra h
  obtain ⟨s, t, u, hsC, htC, huC, hst, hsu, htu⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < C.card)
  obtain ⟨hs, has, hbs⟩ := hC s hsC
  obtain ⟨ht, hat, hbt⟩ := hC t htC
  obtain ⟨hu, hau, hbu⟩ := hC u huC
  rcases unit_circle_eq_of_pair hab hs ht hu hst has hbs hat hbt hau hbu with h | h
  · exact hsu h.symm
  · exact htu h.symm

/-- The entire set of unit circles through two distinct points is finite and has
cardinality at most two, not just its finite subfamilies. -/
lemma unit_circles_through_pair_finite_and_ncard_le_two {a b : ℝ²} (hab : a ≠ b) :
    {s : Sphere ℝ² | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}.Finite ∧
      {s : Sphere ℝ² | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}.ncard ≤ 2 := by
  classical
  let S : Set (Sphere ℝ²) := {s | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}
  have hS : S.Finite := by
    by_cases h : S.Nontrivial
    · obtain ⟨s, hs, t, ht, hst⟩ := h
      apply (Set.toFinite ({s, t} : Set (Sphere ℝ²))).subset
      intro u hu
      rcases unit_circle_eq_of_pair hab hs.1 ht.1 hu.1 hst
        hs.2.1 hs.2.2 ht.2.1 ht.2.2 hu.2.1 hu.2.2 with h | h
      · simp [h]
      · simp [h]
    · exact (Set.not_nontrivial_iff.mp h).finite
  refine ⟨hS, ?_⟩
  change S.ncard ≤ 2
  rw [Set.ncard_eq_toFinset_card _ hS]
  exact unit_circles_through_pair_card_le_two hab hS.toFinset
    (fun s hs => hS.mem_toFinset.mp hs)

open Classical in
/-- Unordered pairs in `P` lying on `s` are exactly the two-element subsets of its
incident points. -/
lemma pairsOn_eq (P : Finset ℝ²) (s : Sphere ℝ²) :
    (P.powersetCard 2).filter (fun T => ∀ p ∈ T, p ∈ s) =
      (pointsOn P s).powersetCard 2 := by
  classical
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hTP, hcard⟩, hTs⟩
    exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hTP hp, hTs p hp⟩, hcard⟩
  · rintro ⟨hTP, hcard⟩
    exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hTP hp)).1, hcard⟩,
      fun p hp => (Finset.mem_filter.mp (hTP hp)).2⟩

/-- Strong pair-incidence bound for any finite family of distinct unit circles.
No lower bound on the number of points on each circle is required. -/
lemma pair_incidence_bound (P : Finset ℝ²) (C : Finset (Sphere ℝ²))
    (hunit : ∀ s ∈ C, s.radius = 1) :
    ∑ s ∈ C, (pointsOn P s).card.choose 2 ≤ 2 * P.card.choose 2 := by
  classical
  calc
    _ = ∑ s ∈ C, ((P.powersetCard 2).filter (fun T => ∀ p ∈ T, p ∈ s)).card := by
      apply Finset.sum_congr rfl
      intro s _
      rw [pairsOn_eq, Finset.card_powersetCard]
    _ = ∑ T ∈ P.powersetCard 2, (C.filter (fun s => ∀ p ∈ T, p ∈ s)).card := by
      exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := C) (t := P.powersetCard 2) (fun s T => ∀ p ∈ T, p ∈ s)
    _ ≤ ∑ T ∈ P.powersetCard 2, 2 := by
      apply Finset.sum_le_sum
      intro T hT
      obtain ⟨a, b, hab, rfl⟩ :=
        Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hT).2
      apply unit_circles_through_pair_card_le_two hab
      intro s hs
      obtain ⟨hsC, hsT⟩ := Finset.mem_filter.mp hs
      exact ⟨hunit s hsC, hsT a (by simp), hsT b (by simp)⟩
    _ = _ := by simp [mul_comm]

/-- The stronger incidence bound specialized to all qualifying circles of `P`. -/
lemma qualifying_pair_incidence_bound (P : Finset ℝ²) :
    ∑ s ∈ circleFinset P, {p ∈ (P : Set ℝ²) | p ∈ s}.ncard.choose 2 ≤
      2 * P.card.choose 2 := by
  simpa only [card_pointsOn] using
    pair_incidence_bound P (circleFinset P)
      (fun s hs => ((mem_circleFinset.mp hs) : s ∈ circles P).1)

/-- Each qualifying circle contributes at least three unordered pairs, while each
pair contributes to at most two unit circles. -/
theorem three_mul_count_le_two_mul_choose (P : Finset ℝ²) :
    3 * (circles P).ncard ≤ 2 * P.card.choose 2 := by
  classical
  calc
    _ = ∑ s ∈ circleFinset P, 3 := by simp [mul_comm]
    _ ≤ ∑ s ∈ circleFinset P, {p ∈ (P : Set ℝ²) | p ∈ s}.ncard.choose 2 := by
      apply Finset.sum_le_sum
      intro s hs
      have hthree := ((mem_circleFinset.mp hs) : s ∈ circles P).2
      exact (by decide : 3 = Nat.choose 3 2) ▸ Nat.choose_le_choose 2 hthree
    _ ≤ _ := qualifying_pair_incidence_bound P

/-- The quadratic bound in product form, valid for every finite configuration. -/
theorem three_mul_count_le_card_mul_pred (P : Finset ℝ²) :
    3 * (circles P).ncard ≤ P.card * (P.card - 1) := by
  have h := three_mul_count_le_two_mul_choose P
  have hchoose : 2 * P.card.choose 2 = P.card * (P.card - 1) := by
    simpa [Nat.descFactorial, Nat.factorial, Nat.mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose P.card 2).symm
  rwa [hchoose] at h

/-- The integer bound with division by three. -/
theorem count_le_card_mul_pred_div_three (P : Finset ℝ²) :
    (circles P).ncard ≤ P.card * (P.card - 1) / 3 := by
  exact (Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa [Nat.mul_comm] using three_mul_count_le_card_mul_pred P)

/-- A uniform real-valued quadratic bound, including configurations of size zero or one. -/
theorem count_le_sq_div_three (P : Finset ℝ²) :
    ((circles P).ncard : ℝ) ≤ (P.card : ℝ) ^ 2 / 3 := by
  have hnat : 3 * (circles P).ncard ≤ P.card ^ 2 := calc
    _ ≤ P.card * (P.card - 1) := three_mul_count_le_card_mul_pred P
    _ ≤ P.card * P.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = P.card ^ 2 := (pow_two _).symm
  have hreal : 3 * ((circles P).ncard : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    exact_mod_cast hnat
  linarith

/-- The maximum over configurations obeys the same product bound. -/
theorem three_mul_supremum_le_mul_pred (n : ℕ) :
    3 * sSup (possible n) ≤ n * (n - 1) := by
  obtain ⟨P, hP, hcount⟩ := supremum_attained n
  simpa only [hP, hcount] using three_mul_count_le_card_mul_pred P

/-- A real quadratic bound for the maximum number of qualifying unit circles. -/
theorem supremum_le_sq_div_three (n : ℕ) :
    ((sSup (possible n) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 3 := by
  obtain ⟨P, hP, hcount⟩ := supremum_attained n
  simpa only [hP, hcount] using count_le_sq_div_three P

/-- The maximum number of qualifying unit circles is `O(n²)`. This is not a
little-o assertion, and supplies no proof of the original Erdős conjecture. -/
theorem maximum_isBigO :
    (fun n : ℕ => ((sSup (possible n) : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (1 / 3 : ℝ) ?_
  filter_upwards [] with n
  simpa only [Real.norm_natCast, norm_pow, div_eq_mul_inv, one_mul, mul_comm] using
    supremum_le_sq_div_three n


end Erdos104Structure
