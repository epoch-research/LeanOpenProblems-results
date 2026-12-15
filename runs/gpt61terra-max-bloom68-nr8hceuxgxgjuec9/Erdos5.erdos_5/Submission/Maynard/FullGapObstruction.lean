import Submission.Maynard.LimitGeometry

/-!
# A finite-difference obstruction to the full conjecture

An initial interval, unbounded finite limit points, and even a global
three-position difference property do not by themselves imply that every
nonnegative real is a limit point.  This concrete closed-set countermodel
is purely geometric; it is not a statement about the actual prime gaps.
-/

open Set Finset

namespace Maynard.FullGapObstruction

/-- A closed set with an initial interval and a hole. -/
def countermodel : Set ℝ := Set.Icc 0 2 ∪ Set.Ici 4

/-- Every `k` distinct real positions have a positive pairwise difference
in the set.  This is stronger than restricting the positions to a bounded
initial interval. -/
def GlobalDifferenceProperty (S : Set ℝ) (k : ℕ) : Prop :=
  ∀ T : Finset ℝ, T.card = k →
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ y - x ∈ S

theorem countermodel_closed : IsClosed countermodel :=
  isClosed_Icc.union isClosed_Ici

theorem countermodel_contains_initial_interval : Set.Icc (0 : ℝ) 2 ⊆ countermodel :=
  Set.subset_union_left

theorem three_not_mem_countermodel : (3 : ℝ) ∉ countermodel := by
  norm_num [countermodel]

theorem countermodel_unbounded : ∀ R : ℝ, ∃ x : ℝ, R ≤ x ∧ x ∈ countermodel := by
  intro R
  refine ⟨max R 4, le_max_left _ _, ?_⟩
  right
  change (4 : ℝ) ≤ max R 4
  exact le_max_right _ _

/-- Of two adjacent nonnegative differences, either one is at most `2`,
or their sum is at least `4`. -/
theorem countermodel_triangle {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    y - x ∈ countermodel ∨ z - y ∈ countermodel ∨ z - x ∈ countermodel := by
  by_cases h₁ : y - x ≤ 2
  · left
    exact Or.inl ⟨by linarith, h₁⟩
  · by_cases h₂ : z - y ≤ 2
    · right; left
      exact Or.inl ⟨by linarith, h₂⟩
    · right; right; right
      change (4 : ℝ) ≤ z - x
      have h₁' : 2 < y - x := lt_of_not_ge h₁
      have h₂' : 2 < z - y := lt_of_not_ge h₂
      linarith

theorem countermodel_global_three_differences : GlobalDifferenceProperty countermodel 3 := by
  classical
  intro T hcard
  let β : Fin 3 → ℝ := T.orderEmbOfFin hcard
  have hβ : StrictMono β := (T.orderEmbOfFin hcard).strictMono
  have hm (i : Fin 3) : β i ∈ T := Finset.orderEmbOfFin_mem T hcard i
  have h01 : β 0 < β 1 := hβ (by decide)
  have h12 : β 1 < β 2 := hβ (by decide)
  rcases countermodel_triangle h01.le h12.le with h | h | h
  · exact ⟨β 0, hm 0, β 1, hm 1, h01, h⟩
  · exact ⟨β 1, hm 1, β 2, hm 2, h12, h⟩
  · exact ⟨β 0, hm 0, β 2, hm 2, h01.trans h12, h⟩

/-- The same countermodel has the global finite-difference property for
any number of positions at least three, including the nine-position shape
of the Banks--Freiberg--Maynard theorem. -/
theorem countermodel_global_differences {k : ℕ} (hk : 3 ≤ k) :
    GlobalDifferenceProperty countermodel k := by
  intro T hcard
  obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ T.card by omega)
  obtain ⟨x, hx, y, hy, hxy, hdiff⟩ := countermodel_global_three_differences U hUcard
  exact ⟨x, hUT hx, y, hUT hy, hxy, hdiff⟩

/-- Even the conjunction of all these properties does not entail that a
closed set contains all nonnegative reals. -/
theorem initial_and_global_three_do_not_force_full :
    ∃ S : Set ℝ, IsClosed S ∧ Set.Icc 0 2 ⊆ S ∧
      (∀ R : ℝ, ∃ x : ℝ, R ≤ x ∧ x ∈ S) ∧
      GlobalDifferenceProperty S 3 ∧ (3 : ℝ) ∉ S :=
  ⟨countermodel, countermodel_closed, countermodel_contains_initial_interval,
    countermodel_unbounded, countermodel_global_three_differences, three_not_mem_countermodel⟩

/-- The countermodel also satisfies the exact local property used in the
Pintz geometry, on every width and for every cardinality at least three. -/
theorem countermodel_local_differences (a : ℝ) {k : ℕ} (hk : 3 ≤ k) :
    Maynard.LimitGeometry.LocalDifferenceProperty countermodel a k := by
  intro T hcard hbound
  exact countermodel_global_differences hk T hcard

/-- A rescaled version whose prescribed positive number `c` is a hole. -/
def countermodelAt (c : ℝ) : Set ℝ := Set.Icc 0 (2 * c / 3) ∪ Set.Ici (4 * c / 3)

theorem countermodelAt_triangle {c x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    y - x ∈ countermodelAt c ∨ z - y ∈ countermodelAt c ∨
      z - x ∈ countermodelAt c := by
  by_cases h₁ : y - x ≤ 2 * c / 3
  · left
    exact Or.inl ⟨by linarith, h₁⟩
  · by_cases h₂ : z - y ≤ 2 * c / 3
    · right; left
      exact Or.inl ⟨by linarith, h₂⟩
    · right; right; right
      change 4 * c / 3 ≤ z - x
      have h₁' : 2 * c / 3 < y - x := lt_of_not_ge h₁
      have h₂' : 2 * c / 3 < z - y := lt_of_not_ge h₂
      linarith

theorem countermodelAt_global_three (c : ℝ) : GlobalDifferenceProperty (countermodelAt c) 3 := by
  classical
  intro T hcard
  let β : Fin 3 → ℝ := T.orderEmbOfFin hcard
  have hβ : StrictMono β := (T.orderEmbOfFin hcard).strictMono
  have hm (i : Fin 3) : β i ∈ T := Finset.orderEmbOfFin_mem T hcard i
  have h01 : β 0 < β 1 := hβ (by decide)
  have h12 : β 1 < β 2 := hβ (by decide)
  rcases countermodelAt_triangle h01.le h12.le with h | h | h
  · exact ⟨β 0, hm 0, β 1, hm 1, h01, h⟩
  · exact ⟨β 1, hm 1, β 2, hm 2, h12, h⟩
  · exact ⟨β 0, hm 0, β 2, hm 2, h01.trans h12, h⟩

/-- Even a global three-position difference theorem, together with closedness,
a positive initial interval, and unbounded points, does not determine any
prescribed positive point from these geometric properties alone. -/
theorem arbitrary_positive_point_may_be_a_hole (c : ℝ) (hc : 0 < c) :
    ∃ S : Set ℝ, IsClosed S ∧ Set.Icc 0 (2 * c / 3) ⊆ S ∧
      (∀ R : ℝ, ∃ x : ℝ, R ≤ x ∧ x ∈ S) ∧
      GlobalDifferenceProperty S 3 ∧ c ∉ S := by
  refine ⟨countermodelAt c, isClosed_Icc.union isClosed_Ici, Set.subset_union_left,
    ?_, countermodelAt_global_three c, ?_⟩
  · intro R
    refine ⟨max R (4 * c / 3), le_max_left _ _, ?_⟩
    right
    change 4 * c / 3 ≤ max R (4 * c / 3)
    exact le_max_right _ _
  · intro h
    rcases h with h | h
    · have : c ≤ 2 * c / 3 := h.2
      linarith
    · change 4 * c / 3 ≤ c at h
      linarith

#print axioms countermodel_closed
#print axioms countermodel_global_three_differences
#print axioms countermodel_global_differences
#print axioms initial_and_global_three_do_not_force_full
#print axioms countermodel_local_differences
#print axioms arbitrary_positive_point_may_be_a_hole

end Maynard.FullGapObstruction
