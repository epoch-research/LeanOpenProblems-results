import Submission.LowerConstructionGeometry

/-!
# Realization of separated high joins

A finite collection of strictly sloping linear inequalities can be satisfied
by one sufficiently large real parameter. Applied twice, this realizes the
separated high join by translating its right-hand point set. No abstract
order-type realizability assumption is used.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace ESLower

/-- A finite real-valued family has a strict upper bound, including the empty family. -/
theorem exists_strict_upper_bound {ι : Type*} [Finite ι] (f : ι → ℝ) :
    ∃ M : ℝ, ∀ i, f i < M := by
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  refine ⟨M + 1, fun i => ?_⟩
  have hi := hM (Set.mem_range_self i)
  linarith

/-- One large parameter satisfies finitely many affine inequalities of positive slope. -/
theorem exists_parameter {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    ∃ T : ℝ, ∀ i, 0 < a i → 0 < a i * T + b i := by
  obtain ⟨T, hT⟩ := exists_strict_upper_bound (fun i => -b i / a i)
  refine ⟨T, fun i hi => ?_⟩
  have ht := (div_lt_iff₀ hi).mp (hT i)
  nlinarith

/-- Translation vector with prescribed Cartesian coordinates. -/
def vec (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

@[simp] theorem vec_zero (x y : ℝ) : vec x y 0 = x := rfl
@[simp] theorem vec_one (x y : ℝ) : vec x y 1 = y := rfl

theorem orient_aab_translate (a b c : ℝ²) (X Y : ℝ) :
    orient a b (c + vec X Y) =
      (b 0 - a 0) * Y + orient a b (c + vec X 0) := by
  simp [orient, PiLp.add_apply]
  ring

theorem orient_abb_translate (a b c : ℝ²) (X Y : ℝ) :
    orient a (b + vec X Y) (c + vec X Y) =
      -(c 0 - b 0) * Y + orient a (b + vec X 0) (c + vec X 0) := by
  simp [orient, PiLp.add_apply]
  ring

/-- Any two finite planar configurations admit a separated high join by translation.
The internal coordinates and therefore all internal oriented areas are preserved. -/
theorem exists_highJoin (A B : Finset ℝ²) :
    ∃ v : ℝ², HighJoin (A : Set ℝ²) ((fun p => p + v) '' (B : Set ℝ²)) := by
  classical
  obtain ⟨X, hX⟩ := exists_strict_upper_bound
    (fun p : {a // a ∈ A} × {b // b ∈ B} => (p.1 : ℝ²) 0 - (p.2 : ℝ²) 0)
  let I := ({a // a ∈ A} × {b // b ∈ A} × {c // c ∈ B}) ⊕
    ({a // a ∈ A} × {b // b ∈ B} × {c // c ∈ B})
  let coeff : I → ℝ := Sum.elim
    (fun p => (p.2.1 : ℝ²) 0 - (p.1 : ℝ²) 0)
    (fun p => (p.2.2 : ℝ²) 0 - (p.2.1 : ℝ²) 0)
  let const : I → ℝ := Sum.elim
    (fun p => orient p.1 p.2.1 ((p.2.2 : ℝ²) + vec X 0))
    (fun p => -orient p.1 ((p.2.1 : ℝ²) + vec X 0) ((p.2.2 : ℝ²) + vec X 0))
  obtain ⟨Y, hY⟩ := exists_parameter coeff const
  refine ⟨vec X Y, ?_⟩
  constructor
  · intro a ha b hb
    obtain ⟨b, hb, rfl⟩ := hb
    have hh := hX (⟨a, ha⟩, ⟨b, hb⟩)
    simp only [PiLp.add_apply, vec_zero]
    dsimp at hh
    linarith
  · intro a ha b hb c hc hab
    obtain ⟨c, hc, rfl⟩ := hc
    have hh := hY (Sum.inl (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩)) (sub_pos.mpr hab)
    rw [orient_aab_translate]
    exact hh
  · intro a ha b hb c hc hbc
    obtain ⟨b, hb, rfl⟩ := hb
    obtain ⟨c, hc, rfl⟩ := hc
    have hbc' : b 0 < c 0 := by simpa [PiLp.add_apply] using hbc
    have hh := hY (Sum.inr (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩)) (sub_pos.mpr hbc')
    dsimp [coeff, const] at hh
    rw [orient_abb_translate]
    linarith

end ESLower
