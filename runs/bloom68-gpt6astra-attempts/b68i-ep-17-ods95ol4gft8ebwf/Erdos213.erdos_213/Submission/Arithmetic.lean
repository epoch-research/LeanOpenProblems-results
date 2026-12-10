import Mathlib

/- Pure integer-arithmetic certificate for the published seven-point lattice
   cluster. This is not a formalization of the Euclidean geometry bridge and
   is not a proof of Erdős 213 for arbitrary n. -/
namespace Erdos213Arithmetic

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def x : Fin 7 → ℤ := ![0, 374400, 1081600, -453024, 426725, 569088, -439040]
def y : Fin 7 → ℤ := ![0, -2230800, -1488240, -1630200, -1630200, -1291680, -1308720]
def d : Fin 7 → Fin 7 → ℤ :=
  ![![0, 2262000, 1839760, 1691976, 1685125, 1411488, 1380400],
    ![2262000, 0, 1025440, 1022424, 602875, 959088, 1229600],
    ![1839760, 1025440, 0, 1541176, 670085, 548912, 1531200],
    ![1691976, 1022424, 1541176, 0, 879749, 1076712, 321784],
    ![1685125, 602875, 670085, 879749, 0, 367237, 923525],
    ![1411488, 959088, 548912, 1076712, 367237, 0, 1008272],
    ![1380400, 1229600, 1531200, 321784, 923525, 1008272, 0]]

def orient (i j k : Fin 7) : ℤ :=
  (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)

def circle (i j k l : Fin 7) : ℤ :=
  let ux := x j - x i
  let uy := y j - y i
  let vx := x k - x i
  let vy := y k - y i
  let wx := x l - x i
  let wy := y l - y i
  (ux^2 + uy^2) * (vx * wy - vy * wx) -
    ux * ((vx^2 + vy^2) * wy - vy * (wx^2 + wy^2)) +
    uy * ((vx^2 + vy^2) * wx - vx * (wx^2 + wy^2))

theorem distance_squares : ∀ i j : Fin 7,
    (x i - x j)^2 + (y i - y j)^2 = (d i j)^2 := by decide

theorem distance_nonnegative : ∀ i j : Fin 7, 0 ≤ d i j := by decide

theorem x_distinct : ∀ i j : Fin 7, i ≠ j → x i ≠ x j := by decide

theorem orientation_cert : ∀ i j k : Fin 7, i < j → j < k → orient i j k ≠ 0 := by
  decide

theorem circle_cert : ∀ i j k l : Fin 7,
    i < j → j < k → k < l → circle i j k l ≠ 0 := by decide

end Erdos213Arithmetic
