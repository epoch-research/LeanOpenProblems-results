import FormalConjecturesUtil

/-! # Upper bound for the chromatic number of the plane (explicit 7-colouring)

We colour the plane with `7` colours so that no two points at distance exactly `1` receive the
same colour.  The plane is cut into horizontal strips of height `h = 13/25`; the strip with index
`j` is cut into half-open tiles of width `w = 3/4`, shifted horizontally by `s * j` where
`s = 9/5`.  The tile with index `i` in its strip gets colour `i mod 7`.

Main results:

* `Erdos508.Upper.col_not_modEq`: two points at distance `1` never get the same colour;
* `Erdos508.Upper.colorable_seven`: the unit-distance graph of the plane is `7`-colourable;
* `Erdos508.Upper.chromaticNumber_le_seven`: its chromatic number is at most `7`;
* `Erdos508.Upper.chromaticNumber_eq_seven_iff`: its chromatic number is `7` if and only if it is
  not `6`-colourable.
-/

open SimpleGraph

namespace Erdos508.Upper

/-- Colour index: rows of height 13/25, tiles of width 3/4, each row shifted by 9/5. -/
noncomputable def col (p : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  ⌊(p 0 - (9/5 : ℝ) * (⌊p 1 / (13/25 : ℝ)⌋ : ℝ)) / (3/4 : ℝ)⌋

/-- The purely arithmetic heart of the argument: if `(x, y)` lies in the tile `(i, j)` and
`(x', y')` lies in the tile `(i', j')` with `i' - i` divisible by `7`, then the two points are not
at distance `1`. -/
theorem core (x y x' y' : ℝ) (i j i' j' m : ℤ)
    (hj1 : (j : ℝ) * (13/25) ≤ y) (hj2 : y < ((j : ℝ) + 1) * (13/25))
    (hj1' : (j' : ℝ) * (13/25) ≤ y') (hj2' : y' < ((j' : ℝ) + 1) * (13/25))
    (hi1 : (i : ℝ) * (3/4) ≤ x - 9/5 * (j : ℝ))
    (hi2 : x - 9/5 * (j : ℝ) < ((i : ℝ) + 1) * (3/4))
    (hi1' : (i' : ℝ) * (3/4) ≤ x' - 9/5 * (j' : ℝ))
    (hi2' : x' - 9/5 * (j' : ℝ) < ((i' : ℝ) + 1) * (3/4))
    (hm : i' - i = 7 * m)
    (hd : (x - x') ^ 2 + (y - y') ^ 2 = 1) : False := by
  -- both coordinate differences are at most `1` in absolute value
  obtain ⟨hx1, hx2⟩ : -1 ≤ x - x' ∧ x - x' ≤ 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (y - y')]))
  obtain ⟨hy1, hy2⟩ : -1 ≤ y - y' ∧ y - y' ≤ 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (x - x')]))
  -- write `j' = j + d` and `i' = i + 7 * m`
  obtain ⟨d, rfl⟩ : ∃ d : ℤ, j' = j + d := ⟨j' - j, by ring⟩
  obtain rfl : i' = i + 7 * m := by linarith
  push_cast at hj1' hj2' hi1' hi2'
  -- the differences `y' - y` and `x' - x` are confined to intervals determined by `d` and `m`
  have hY1 : ((d : ℝ) - 1) * (13/25) < y' - y := by linarith
  have hY2 : y' - y < ((d : ℝ) + 1) * (13/25) := by linarith
  have hX1 : (7 * (m : ℝ) - 1) * (3/4) + 9/5 * (d : ℝ) < x' - x := by linarith
  have hX2 : x' - x < (7 * (m : ℝ) + 1) * (3/4) + 9/5 * (d : ℝ) := by linarith
  clear hj1 hj2 hj1' hj2' hi1 hi2 hi1' hi2'
  -- integer bounds on `d`: `d ∈ {-2, -1, 0, 1, 2}`
  have hd1 : -3 < d := by
    have : (-3 : ℝ) < (d : ℝ) := by linarith
    exact_mod_cast this
  have hd2 : d < 3 := by
    have : (d : ℝ) < 3 := by linarith
    exact_mod_cast this
  -- integer bounds on `m`: `m ∈ {-1, 0, 1}`
  have hm1 : -2 < m := by
    have hd2' : (d : ℝ) < 3 := by exact_mod_cast hd2
    have : (-2 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hm2 : m < 2 := by
    have hd1' : (-3 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have : (m : ℝ) < 2 := by linarith
    exact_mod_cast this
  -- finitely many cases remain; all but three are linear, the remaining ones
  -- (`(d, m) = (0, 0), (2, -1), (-2, 1)`) need the products of the interval bounds
  interval_cases d <;> interval_cases m <;> push_cast at hX1 hX2 hY1 hY2 <;>
    first
    | linarith
    | nlinarith [mul_pos (sub_pos.2 hX1) (sub_pos.2 hX2), mul_pos (sub_pos.2 hY1) (sub_pos.2 hY2),
        mul_pos (sub_pos.2 hX1) (sub_pos.2 hX1), mul_pos (sub_pos.2 hX2) (sub_pos.2 hX2),
        mul_pos (sub_pos.2 hY1) (sub_pos.2 hY1), mul_pos (sub_pos.2 hY2) (sub_pos.2 hY2)]

/-- Two points of the plane at distance exactly `1` have colour indices which are not congruent
modulo `7`. -/
theorem col_not_modEq {p q : EuclideanSpace ℝ (Fin 2)} (h : dist p q = 1) :
    ¬ (col p ≡ col q [ZMOD 7]) := by
  intro hmod
  obtain ⟨m, hm⟩ := hmod.dvd
  have hd : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
    have h' : dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
      rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    rw [h'] at h
    exact Real.sqrt_eq_one.mp h
  have h13 : (0 : ℝ) < 13/25 := by norm_num
  have h34 : (0 : ℝ) < 3/4 := by norm_num
  exact core (p 0) (p 1) (q 0) (q 1) (col p) ⌊p 1 / (13/25 : ℝ)⌋ (col q) ⌊q 1 / (13/25 : ℝ)⌋ m
    ((le_div_iff₀ h13).mp (Int.floor_le _))
    ((div_lt_iff₀ h13).mp (Int.lt_floor_add_one _))
    ((le_div_iff₀ h13).mp (Int.floor_le _))
    ((div_lt_iff₀ h13).mp (Int.lt_floor_add_one _))
    ((le_div_iff₀ h34).mp (Int.floor_le _))
    ((div_lt_iff₀ h34).mp (Int.lt_floor_add_one _))
    ((le_div_iff₀ h34).mp (Int.floor_le _))
    ((div_lt_iff₀ h34).mp (Int.lt_floor_add_one _))
    hm hd

/-- The unit-distance graph of the plane is `7`-colourable. -/
theorem colorable_seven : (UnitDistancePlaneGraph Set.univ).Colorable 7 := by
  have key : (UnitDistancePlaneGraph Set.univ).Colorable (Fintype.card (ZMod 7)) :=
    (SimpleGraph.Coloring.mk (fun v => ((col v.1 : ℤ) : ZMod 7)) (by
      intro v w hvw heq
      have hvw' : dist (v : EuclideanSpace ℝ (Fin 2)) w = 1 := hvw
      exact col_not_modEq hvw' ((ZMod.intCast_eq_intCast_iff _ _ 7).mp heq))).colorable
  rwa [ZMod.card] at key

/-- The chromatic number of the plane is at most `7`. -/
theorem chromaticNumber_le_seven : (UnitDistancePlaneGraph Set.univ).chromaticNumber ≤ 7 :=
  colorable_seven.chromaticNumber_le

/-- The chromatic number of the plane equals `7` if and only if the plane is not `6`-colourable. -/
theorem chromaticNumber_eq_seven_iff :
    (UnitDistancePlaneGraph Set.univ).chromaticNumber = 7 ↔
      ¬ (UnitDistancePlaneGraph Set.univ).Colorable 6 := by
  constructor
  · intro h7 h6
    have h := h6.chromaticNumber_le
    rw [h7] at h
    exact absurd h (by decide)
  · intro h6
    refine le_antisymm chromaticNumber_le_seven ?_
    have hlt : (6 : ℕ∞) < (UnitDistancePlaneGraph Set.univ).chromaticNumber := by
      rw [← not_le]
      intro hle
      exact h6 (chromaticNumber_le_iff_colorable.mp hle)
    have := Order.add_one_le_of_lt hlt
    norm_num at this
    exact this

end Erdos508.Upper

#print axioms Erdos508.Upper.col_not_modEq
#print axioms Erdos508.Upper.colorable_seven
#print axioms Erdos508.Upper.chromaticNumber_le_seven
#print axioms Erdos508.Upper.chromaticNumber_eq_seven_iff
