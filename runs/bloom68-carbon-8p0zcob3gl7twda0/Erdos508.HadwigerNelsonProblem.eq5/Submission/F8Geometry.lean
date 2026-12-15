import Mathlib.Analysis.InnerProductSpace.PiL2
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph

namespace Erdos508

/-- Exact numerator coordinates in `F_8 = ℚ(√-3, √5, √-11)` over a common integer denominator `den`.
For `s3 = √3`, `s5 = √5`, `s11 = √11`:
- `x = (v0 + v2 * s5 - v9 * (s3 * s11) - v11 * (s3 * s5 * s11)) / den`
- `y = (v1 * s3 + v3 * (s3 * s5) + v8 * s11 + v10 * (s5 * s11)) / den` -/
structure F8Point where
  v0  : Int
  v1  : Int
  v2  : Int
  v3  : Int
  v8  : Int
  v9  : Int
  v10 : Int
  v11 : Int
deriving DecidableEq, Repr

namespace F8Point

def sub (p q : F8Point) : F8Point :=
  ⟨p.v0 - q.v0, p.v1 - q.v1, p.v2 - q.v2, p.v3 - q.v3,
   p.v8 - q.v8, p.v9 - q.v9, p.v10 - q.v10, p.v11 - q.v11⟩

/-- Rational part of `den^2 * |z|^2`. -/
def c1 (p : F8Point) : Int :=
  p.v0 ^ 2 + 3 * p.v1 ^ 2 + 5 * p.v2 ^ 2 + 15 * p.v3 ^ 2 +
  11 * p.v8 ^ 2 + 33 * p.v9 ^ 2 + 55 * p.v10 ^ 2 + 165 * p.v11 ^ 2

/-- Coefficient of `2 * √5` in `den^2 * |z|^2`. -/
def c5 (p : F8Point) : Int :=
  p.v0 * p.v2 + 3 * p.v1 * p.v3 + 11 * p.v8 * p.v10 + 33 * p.v9 * p.v11

/-- Coefficient of `2 * √3 * √11` in `den^2 * |z|^2`. -/
def c33 (p : F8Point) : Int :=
  -p.v0 * p.v9 + p.v1 * p.v8 - 5 * p.v2 * p.v11 + 5 * p.v3 * p.v10

/-- Coefficient of `2 * √3 * √5 * √11` in `den^2 * |z|^2`. -/
def c165 (p : F8Point) : Int :=
  -p.v0 * p.v11 + p.v1 * p.v10 - p.v2 * p.v9 + p.v3 * p.v8

/-- Decidable algebraic check that `|p / den|^2 = 1`. -/
def IsUnit (den : Int) (p : F8Point) : Bool :=
  decide (p.c1 = den ^ 2 ∧ p.c5 = 0 ∧ p.c33 = 0 ∧ p.c165 = 0)

lemma isUnit_iff (den : Int) (p : F8Point) :
    p.IsUnit den = true ↔ p.c1 = den ^ 2 ∧ p.c5 = 0 ∧ p.c33 = 0 ∧ p.c165 = 0 := by
  simp [IsUnit]

/-- Euclidean plane embedding of `p / den`. -/
noncomputable def toR2 (den : Int) (p : F8Point) : EuclideanSpace ℝ (Fin 2) :=
  let s3 := Real.sqrt 3
  let s5 := Real.sqrt 5
  let s11 := Real.sqrt 11
  WithLp.toLp 2
    ![((p.v0 : ℝ) + (p.v2 : ℝ) * s5 - (p.v9 : ℝ) * (s3 * s11) - (p.v11 : ℝ) * (s3 * s5 * s11)) / (den : ℝ),
      ((p.v1 : ℝ) * s3 + (p.v3 : ℝ) * (s3 * s5) + (p.v8 : ℝ) * s11 + (p.v10 : ℝ) * (s5 * s11)) / (den : ℝ)]

@[simp] lemma toR2_zero (den : Int) (p : F8Point) :
    (p.toR2 den) 0 =
      ((p.v0 : ℝ) + (p.v2 : ℝ) * Real.sqrt 5 -
        (p.v9 : ℝ) * (Real.sqrt 3 * Real.sqrt 11) -
        (p.v11 : ℝ) * (Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 11)) / (den : ℝ) := rfl

@[simp] lemma toR2_one (den : Int) (p : F8Point) :
    (p.toR2 den) 1 =
      ((p.v1 : ℝ) * Real.sqrt 3 + (p.v3 : ℝ) * (Real.sqrt 3 * Real.sqrt 5) +
        (p.v8 : ℝ) * Real.sqrt 11 + (p.v10 : ℝ) * (Real.sqrt 5 * Real.sqrt 11)) / (den : ℝ) := rfl

lemma dist_sq_mul_den_sq (den : Int) (hden : (den : ℝ) ≠ 0) (p q : F8Point) :
    dist (p.toR2 den) (q.toR2 den) ^ 2 * (den : ℝ) ^ 2 =
      ((p.sub q).c1 : ℝ) +
      2 * ((p.sub q).c5 : ℝ) * Real.sqrt 5 +
      2 * ((p.sub q).c33 : ℝ) * (Real.sqrt 3 * Real.sqrt 11) +
      2 * ((p.sub q).c165 : ℝ) * (Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 11) := by
  rw [PiLp.dist_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, toR2_zero, toR2_one, Real.dist_eq, sq_abs]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hsub0 :
      (((p.v0 : ℝ) + (p.v2 : ℝ) * Real.sqrt 5 -
          (p.v9 : ℝ) * (Real.sqrt 3 * Real.sqrt 11) -
          (p.v11 : ℝ) * (Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 11)) / (den : ℝ) -
        (((q.v0 : ℝ) + (q.v2 : ℝ) * Real.sqrt 5 -
          (q.v9 : ℝ) * (Real.sqrt 3 * Real.sqrt 11) -
          (q.v11 : ℝ) * (Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 11)) / (den : ℝ))) ^ 2 * (den : ℝ) ^ 2 =
      (((p.v0 : ℝ) - q.v0) + ((p.v2 : ℝ) - q.v2) * Real.sqrt 5 -
        ((p.v9 : ℝ) - q.v9) * (Real.sqrt 3 * Real.sqrt 11) -
        ((p.v11 : ℝ) - q.v11) * (Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 11)) ^ 2 := by
    field_simp [hden]
    ring
  have hsub1 :
      (((p.v1 : ℝ) * Real.sqrt 3 + (p.v3 : ℝ) * (Real.sqrt 3 * Real.sqrt 5) +
          (p.v8 : ℝ) * Real.sqrt 11 + (p.v10 : ℝ) * (Real.sqrt 5 * Real.sqrt 11)) / (den : ℝ) -
        (((q.v1 : ℝ) * Real.sqrt 3 + (q.v3 : ℝ) * (Real.sqrt 3 * Real.sqrt 5) +
          (q.v8 : ℝ) * Real.sqrt 11 + (q.v10 : ℝ) * (Real.sqrt 5 * Real.sqrt 11)) / (den : ℝ))) ^ 2 * (den : ℝ) ^ 2 =
      (((p.v1 : ℝ) - q.v1) * Real.sqrt 3 + ((p.v3 : ℝ) - q.v3) * (Real.sqrt 3 * Real.sqrt 5) +
        ((p.v8 : ℝ) - q.v8) * Real.sqrt 11 + ((p.v10 : ℝ) - q.v10) * (Real.sqrt 5 * Real.sqrt 11)) ^ 2 := by
    field_simp [hden]
    ring
  rw [add_mul, hsub0, hsub1]
  simp only [sub, c1, c5, c33, c165, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg,
    Int.cast_pow, Int.cast_ofNat]
  ring_nf
  rw [hs3, hs5, hs11]
  ring

lemma dist_eq_one_of_isUnit {den : Int} (hden : den ≠ 0) {p q : F8Point}
    (h : (p.sub q).IsUnit den = true) :
    dist (p.toR2 den) (q.toR2 den) = 1 := by
  rw [isUnit_iff] at h
  have hdenR : (den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hden
  have hsq_den := dist_sq_mul_den_sq den hdenR p q
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2] at hsq_den
  push_cast at hsq_den
  have hden2_pos : 0 < (den : ℝ) ^ 2 := sq_pos_of_ne_zero hdenR
  have hsq : dist (p.toR2 den) (q.toR2 den) ^ 2 = 1 := by
    nlinarith
  have hnonneg : 0 ≤ dist (p.toR2 den) (q.toR2 den) := dist_nonneg
  nlinarith

lemma adj_univ_of_isUnit {den : Int} (hden : den ≠ 0) {p q : F8Point}
    (h : (p.sub q).IsUnit den = true) :
    (SimpleGraph.UnitDistancePlaneGraph Set.univ).Adj
      ⟨p.toR2 den, Set.mem_univ _⟩ ⟨q.toR2 den, Set.mem_univ _⟩ :=
  dist_eq_one_of_isUnit hden h

end F8Point

end Erdos508
