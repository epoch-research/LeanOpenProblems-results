import Submission.E713.MixedLinkLower
import Submission.E713.MixedLinkUpper
import Submission.E713.MixedLinkGraph

/-! # Finite link inequalities for the single graph `E713.J`

`link_one` and `link_two` are (1) and (2) of *Mixed pair links*, §1.
`lower_bound`, `upper_bound`, and `square_bound` are division-free natural-number
versions for counting arguments. In the notation of the note `M = d.W.card`,
`t_A = (d.N A).card`, `b_h = (d.F h).card`, `f_hy = (d.FF h y).card`,
`t_hy = (d.common h y).card`, and `E_* = d.E`.

Select a single orientation per unordered pair to obtain exactly the paper's
counts. Even keeping both orientations is allowed with the constants below.
`free_cut` transfers ordinary non-induced `J.Free` to the side-preserving
hypothesis. No disjointness or matching assumption is imposed on `W`.
-/
namespace E713.MixedLink
open Finset
open scoped BigOperators Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y] {d : Data X Y} {K L b : ℕ}

/-- (2), with the actual (oriented) mixed-path count on both sides. -/
theorem link_two (hf : d.Free) (bd : Bounds d K L b) :
    (b : ℝ)^2 / 8 * ((d.S : ℝ)^2 / Fintype.card Y - (L : ℝ)^2*d.S) ≤ d.E ∧
    (d.E : ℝ) ≤ 928 * (L : ℝ)^2 * K * b * ∑ A ∈ d.W, ∑ V ∈ d.W, (d.R A V : ℝ) := by
  constructor
  · by_cases hz : Fintype.card Y = 0
    · rw [hz]; simp only [Nat.cast_zero,div_zero,zero_sub,mul_neg]
      exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
    · have hn : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Nat.pos_of_ne_zero hz
      have h : (b : ℝ)^2 * (d.S : ℝ)^2 ≤
          Fintype.card Y * ((b : ℝ)^2 * (L : ℝ)^2 * d.S + 8*d.E) := by
        exact_mod_cast lower_bound bd
      have hh : (b : ℝ)^2 * (d.S : ℝ)^2 / Fintype.card Y ≤
          (b : ℝ)^2 * (L : ℝ)^2 * d.S + 8*d.E :=
        (div_le_iff₀ hn).mpr (by simpa only [mul_comm (Fintype.card Y : ℝ)] using h)
      calc
        _ = ((b : ℝ)^2*(d.S : ℝ)^2 / Fintype.card Y - (b : ℝ)^2*(L : ℝ)^2*d.S)/8 := by ring
        _ ≤ _ := by linarith
  · exact_mod_cast upper_bound hf bd

/-- Squared finite bound before taking a square root; no nonempty-side assumption. -/
theorem square_bound (hf : d.Free) (bd : Bounds d K L b) :
    d.S^2 ≤ Fintype.card Y * (L^2 * d.S + 14848*K*d.W.card*d.H.card*L^2) := by
  apply Nat.le_of_mul_le_mul_left (c := b^2) _ (Nat.pow_pos bd.pos)
  calc
    _ ≤ Fintype.card Y * (b^2 * L^2 * d.S + 8*d.E) := lower_bound bd
    _ ≤ Fintype.card Y * (b^2 * L^2 * d.S + 8*(1856*K*d.W.card*d.H.card*b^2*L^2)) := by
      gcongr; exact upper_coarse hf bd
    _ = _ := by ring

/-- (1), with an absolute constant on the square-root term. -/
theorem link_one (hf : d.Free) (bd : Bounds d K L b) :
    (d.S : ℝ) ≤ (L : ℝ)^2 * Fintype.card Y +
      128 * L * Real.sqrt ((K : ℝ) * d.W.card * d.H.card * Fintype.card Y) := by
  let T : ℝ := (K : ℝ) * d.W.card * d.H.card * Fintype.card Y
  let a : ℝ := (L : ℝ)^2 * Fintype.card Y
  let c : ℝ := 128 * L * Real.sqrt T
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ht : 0 ≤ T := by dsimp [T]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have h : (d.S : ℝ)^2 ≤ Fintype.card Y * ((L : ℝ)^2 * d.S +
      14848*K*d.W.card*d.H.card*(L : ℝ)^2) := by exact_mod_cast square_bound hf bd
  have hb : (d.S : ℝ)^2 ≤ a*d.S + c^2 := by
    calc
      _ ≤ a*d.S + 14848 * ((L : ℝ)^2*T) := h.trans_eq (by dsimp [a,T]; ring)
      _ ≤ _ := by
        dsimp only [c]; rw [mul_pow,Real.sq_sqrt ht]; nlinarith only [mul_nonneg (sq_nonneg (L : ℝ)) ht]
  change (d.S : ℝ) ≤ a+c
  by_contra! hn
  have hp : 0 < ((d.S : ℝ)-a-c)*(d.S+c) := mul_pos (by linarith) (by linarith)
  nlinarith only [hp,hb,mul_nonneg ha hc]

end
end E713.MixedLink
