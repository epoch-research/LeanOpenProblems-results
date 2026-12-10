import Submission.QBounds713
import Submission.TwinPaths713
import Submission.TwinBalls713
import Submission.TwinRows713

/-! # Quantitative quotient extraction at the two-path saturation threshold

A finite graph with twin-supported common neighborhoods, a sharp palette bound,
and a near-extremal mean degree can be compressed to a nearly Moore-sized
ordinary quotient with low repeated-join mass. The retained quotient pairs are
nearly complete bipartite graphs between actual disjoint clusters in the host.
-/

namespace Erdos713.Compress

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (T : V → Finset V)

/-- Produce all the compression data. `u` may be fixed arbitrarily once `η` is
chosen; subsequent scale and accuracy requirements do not constrain `η` further. -/
theorem compress_of_twin_inputs {s d u η : ℝ} (H : TwinInputs G T s d u)
    (hs : 0 < s) (hd : 0 < d) (hu : 0 < u) (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (huη : u ≤ η^2 / 100000) (hscale : d^2 = s * (Fintype.card V : ℝ))
    (habsorb : 1 ≤ u^10 * d) (hsd : s ≤ u*d)
    (hmean : (1-u^10) * (Fintype.card V : ℝ) * d ≤ ∑ x, (G.degree x : ℝ)) :
    ∃ (good : Finset V) (P : Packing G good (5*u*d) ((1-30*u)*s) ((1+100*u)*s)),
      Compressed G P s d η := by
  have he0 : 0 ≤ η := hη.le
  have hu_small : u ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hη1 he0
    nlinarith only [this, huη, hη1]
  have hu1 : u ≤ 1 := by linarith only [hu_small]
  have h10 : u ^ 10 ≤ u := pow_le_of_le_one hu.le hu1 (by decide)
  have B : SatBounds G s d (u^10) := sat_saturation G hs hd (pow_nonneg hu.le _) (by linarith only [h10, hu_small]) hscale habsorb hmean H.tail
  obtain ⟨good, hnum, hg⟩ := twin_good_rows G T B H hscale hs hd hu hu_small
  have h2 : 1 ≤ u^2*d := habsorb.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hu.le hu1 (by decide : 2 ≤ 10)) hd.le)
  have hb (x : V) (hx : x ∈ good) := by
    obtain ⟨hdeg, hbad, hlow, hleak⟩ := hg x hx
    exact twin_ball_bounds G T x hs hd hu hu_small hdeg (H.mem x) (H.cap x)
      (twin_square_lower G T x hs hd hu hu_small h2 hdeg hlow hleak) hbad
  obtain ⟨P⟩ := exists_packing G good (show 0 ≤ 5*u*d by positivity)
    (fun x hx => (hb x hx).1) (fun x hx => (hb x hx).2)
  exact ⟨good, P, compressed_of_packing G P B hs hd hu hη hη1 huη hscale hsd hmean hnum
    (fun x hx => (hg x hx).1)⟩

end Erdos713.Compress
