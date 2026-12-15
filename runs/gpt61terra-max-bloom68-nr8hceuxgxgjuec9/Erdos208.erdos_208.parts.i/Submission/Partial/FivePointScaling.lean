import Submission.Partial.FivePoint

/-!
Explicit scale selection for the five-point determinant. This is partial work;
it does not claim the 1/5+epsilon squarefree gap theorem.
-/
namespace Independent208FivePointScaling

open Independent208FivePoint
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- If `T` dominates `X^(1/5)`, `(XH)^(1/6)`, and `H^(1/2)`,
then a cell of length at most `D/(10T)` is small enough for every
five-point integer determinant to vanish. The proof is polynomial and
avoids any choice of real roots. -/
theorem cell_small_of_fifth_root_scales (D L X H T : ℝ)
    (hD : 0 < D) (hL : 0 ≤ L) (hX : 0 ≤ X) (hH : 0 ≤ H) (hT : 0 < T)
    (hXT : X ≤ T^5) (hXHT : X*H ≤ T^6) (hHT : H ≤ T^2)
    (hcell : 10*T*L ≤ D) :
    X^2*L^10 + 400*X*H*L^6*D^4 + 640*H^2*L^4*D^6 < D^10 := by
  let W := 10*T*L
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hW : W ≤ D := hcell
  have h1 : 10000000000*X^2*L^10 ≤ D^10 := by
    calc
      _ ≤ 10000000000*(T^5)^2*L^10 := by gcongr
      _ = W^10 := by dsimp [W]; ring
      _ ≤ D^10 := by gcongr
  have h2 : 1000000*(X*H)*L^6*D^4 ≤ D^10 := by
    calc
      _ ≤ 1000000*T^6*L^6*D^4 := by gcongr
      _ = W^6*D^4 := by dsimp [W]; ring
      _ ≤ D^6*D^4 := by gcongr
      _ = D^10 := by ring
  have h3 : 10000*H^2*L^4*D^6 ≤ D^10 := by
    calc
      _ ≤ 10000*(T^2)^2*L^4*D^6 := by gcongr
      _ = W^4*D^6 := by dsimp [W]; ring
      _ ≤ D^4*D^6 := by gcongr
      _ = D^10 := by ring
  have hp : 0 < D^10 := pow_pos hD _
  nlinarith only [h1, h2, h3, hp]

/-- The explicit 1/5-scale determinant-vanishing criterion. -/
theorem five_point_det_zero_fifth_root_scales (D L X H T : ℝ) (d k : Fin 5 → ℤ)
    (hD : 0 < D) (hL : 0 ≤ L) (hX : 0 ≤ X) (hH : 0 ≤ H) (hT : 0 < T)
    (hXT : X ≤ T^5) (hXHT : X*H ≤ T^6) (hHT : H ≤ T^2)
    (hcell : 10*T*L ≤ D)
    (hroot : ∀ i, D ≤ (d i : ℝ) ∧ (d i : ℝ) ≤ 2*D)
    (hspan : ∀ i j, |(d i : ℝ) - (d j : ℝ)| ≤ L)
    (herr : ∀ i, |(d i : ℝ)^2*(k i : ℝ)-X| ≤ H) :
    (witnessMatrix d k).det = 0 :=
  five_point_det_zero_of_small D L X H d k hD hL hX hH hroot hspan herr
    (cell_small_of_fifth_root_scales D L X H T hD hL hX hH hT hXT hXHT hHT hcell)

end Independent208FivePointScaling
