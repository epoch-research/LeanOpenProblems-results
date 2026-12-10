import FormalConjecturesUtil

/-!
# Exact arithmetic certificate for a seven-point integral configuration

The coordinates are the integer 7-cluster of Kurz--Noll--Rathbun--Simmons.
All arithmetic below is over `ℤ`.  The determinant certificates quantify over
all pairwise distinct indices, without imposing a sorting condition.
This file supplies only the arithmetic certificate, not the geometric bridge.
-/

namespace Erdos213.SevenCertificate

/-- The seven horizontal coordinates, in the prescribed order. -/
def x : Fin 7 → ℤ :=
  ![0, 374400, 1081600, -453024, 426725, 569088, -439040]

/-- The seven vertical coordinates, in the prescribed order. -/
def y : Fin 7 → ℤ :=
  ![0, -2230800, -1488240, -1630200, -1630200, -1291680, -1308720]

/-- The exact nonnegative integer distances, with zero diagonal. -/
def d : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![0, 2262000, 1839760, 1691976, 1685125, 1411488, 1380400],
    ![2262000, 0, 1025440, 1022424, 602875, 959088, 1229600],
    ![1839760, 1025440, 0, 1541176, 670085, 548912, 1531200],
    ![1691976, 1022424, 1541176, 0, 879749, 1076712, 321784],
    ![1685125, 602875, 670085, 879749, 0, 367237, 923525],
    ![1411488, 959088, 548912, 1076712, 367237, 0, 1008272],
    ![1380400, 1229600, 1531200, 321784, 923525, 1008272, 0]]

/-- Squared norm, used in the circle determinant. -/
def normSq (i : Fin 7) : ℤ := (x i) ^ 2 + (y i) ^ 2

/-- Twice the oriented area of the indexed triangle. -/
def area (i j k : Fin 7) : ℤ :=
  (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)

/-- The `3 × 3` determinant with rows the differences from row `i` of
`[x, y, x² + y²]`, in the row order `j, k, l`. -/
def circle (i j k l : Fin 7) : ℤ :=
  (x j - x i) * ((y k - y i) * (normSq l - normSq i) -
    (normSq k - normSq i) * (y l - y i)) -
  (y j - y i) * ((x k - x i) * (normSq l - normSq i) -
    (normSq k - normSq i) * (x l - x i)) +
  (normSq j - normSq i) * ((x k - x i) * (y l - y i) -
    (y k - y i) * (x l - x i))

-- These finite certificates use kernel reduction and proved arithmetic normalization.
set_option maxRecDepth 65536 in
/-- Every matrix entry has the required squared distance. -/
theorem distance_sq :
    ∀ i j : Fin 7, (x i - x j) ^ 2 + (y i - y j) ^ 2 = (d i j) ^ 2 := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- Every matrix entry is nonnegative. -/
theorem distance_nonneg : ∀ i j : Fin 7, 0 ≤ d i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [d]

set_option maxRecDepth 65536 in
/-- The coordinate pairs are all distinct. -/
theorem point_injective : Function.Injective (fun i : Fin 7 => (x i, y i)) := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- Every ordered triple of pairwise distinct indices has nonzero area. -/
theorem area_ne_zero :
    ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k → area i j k ≠ 0 := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- Every ordered quadruple of pairwise distinct indices has nonzero circle determinant. -/
theorem circle_ne_zero :
    ∀ i j k l : Fin 7,
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → circle i j k l ≠ 0 := by
  decide +kernel

end Erdos213.SevenCertificate
