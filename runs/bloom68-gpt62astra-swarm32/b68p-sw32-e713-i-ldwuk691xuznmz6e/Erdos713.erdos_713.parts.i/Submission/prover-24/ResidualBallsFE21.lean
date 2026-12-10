import Submission.ResidualBridge21
import Submission.MacroDirect
import Submission.CapBallsFE

/-! # Feeding residual and fine cap inputs to the ball estimate

This optional wrapper assumes the distinct-wedge and tail estimates; it does not independently
prove a residual bound or a tail estimate for any graph class. The degree cap is used by the
macro bound and by the ball theorem, never for the diagonal correction.
-/

open Finset Filter SimpleGraph
namespace Erdos713.ResidualBridge
open BundleCap CapBallsFE

open Classical in
/-- A `BundleCap`-style pair of bounds with the same graph predicate `A` gives
`BallData`. The tail tolerance is queried *after* both list-size bounds. -/
theorem eventual_ballData {W : Type*} [Fintype W] (H : SimpleGraph W) (hbip : H.IsBipartite)
    (A : (n : ℕ) → SimpleGraph (Fin n) → Prop) {ε K : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/1000)
    (t h L : ℕ) (ht : 50 ≤ densityTol ε*t) (hh : t ≤ h) (hh' : h ≤ t+5) (hL : L ≤ 5)
    (free : ∀ᶠ n : ℕ in atTop, ∀ G, A n G → H.Free G)
    (deg : ∀ᶠ n : ℕ in atTop, ∀ G, A n G → ∀ v, (G.degree v : ℝ) ≤ K * Real.sqrt n)
    (res : ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G, A n G →
      ∃ T : Fin n → Finset (Fin n), (∀ a, a ∈ T a) ∧ (∀ a z, z ∈ T a → a ∈ T z) ∧
        (∀ a, #(T a) ≤ b) ∧ (#(residualWedges G T L) : ℝ) ≤ (n : ℝ)^2)
    (cap : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n : ℕ in atTop, ∀ G, A n G →
      (QuotTail.tailMass G.Adj h : ℝ) ≤ ρ*(n : ℝ)^2) :
    ∀ᶠ n : ℕ in atTop, ∀ G, A n G →
      (1-densityTol ε)*(n : ℝ)*Real.sqrt (t*(n : ℝ)) ≤ 2*(#G.edgeFinset : ℝ) →
      BallData G (Real.sqrt (t*(n : ℝ))) ε t := by
  have ht0 : 0 < t := by by_contra! hzero; norm_num [Nat.eq_zero_of_le_zero hzero] at ht
  have hcut : ∀ᶠ n : ℕ in atTop, (1/2 : ℝ)*Real.sqrt n ≤ Real.sqrt ((t : ℝ)*n)/2 := by
    apply Eventually.of_forall; intro n
    have hn : (n : ℝ) ≤ t*n := le_mul_of_one_le_left (by positivity) (by exact_mod_cast ht0)
    linarith only [Real.sqrt_le_sqrt hn]
  obtain ⟨B, lists⟩ := eventual_lists A L hcut res (by
    obtain ⟨m, hm⟩ := MacroDirect.eventually_bounded_lists H hbip (K:=K) (η:=1/2) (by norm_num)
    refine ⟨m, ?_⟩
    filter_upwards [hm, free, deg] with n hn hf hd G hG a
    rw [macroList_eq_insert_ceil]
    exact hn G (hf G hG) (hd G hG) a)
  obtain ⟨ρ, hρ, balls⟩ := eventual_balls (K:=K) hε hε' t h L B ht hh hh' hL
  filter_upwards [lists, balls, cap ρ hρ, deg] with n hl hb hc hd G hG hflags
  obtain ⟨T, _, hs, hsize, hlist, hres⟩ := hl G hG
  exact hb G T hs hsize hlist (hd G hG) hflags (hc G hG) hres

end Erdos713.ResidualBridge
