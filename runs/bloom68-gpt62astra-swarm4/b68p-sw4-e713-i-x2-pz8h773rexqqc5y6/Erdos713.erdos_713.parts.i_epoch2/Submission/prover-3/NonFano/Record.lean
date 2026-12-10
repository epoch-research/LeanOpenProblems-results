import Submission.NonFano.WireMono
import Submission.NonFano.Trim

/-! # Bounding a record three-halves density

At a density record `c=e/n^(3/2)`, the local induced bound has exactly the same
constant `c`. Isolating the vertices above `512*c*sqrt n` retains at least half
the edges. On that spanning graph the squared-edge inequality absorbs its own
maximum-degree error, giving a bound on `c` depending only on the wiring.
-/

namespace NonFano
open SimpleGraph Finset
universe u

/-- A purely numerical convenience, including `n=0`. -/
theorem scale32_sq (n : ℕ) : scale32 n ^ 2 = (n : ℝ)^3 := by
  rw [scale32, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- The constant bounds every positive record density of an arbitrary no-wiring
host. `exists_noWire_bound` in `Extremal` removes the record assumption. -/
theorem exists_record_bound (t T₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], NoWire t T₀ G → 0 < Fintype.card V → ∀ c : ℝ, 0 < c →
      (G.edgeFinset.card : ℝ) = c * scale32 (Fintype.card V) → InducedBound G c → c ≤ C := by
  -- `a = 2*512²` leaves a factor two for absorbing the degree term.
  obtain ⟨B,hB⟩ := exists_edge_sq_bound.{u} t T₀ 524288 (by decide)
  let C := Real.sqrt (2*((B : ℝ)+1))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro V _ _ G _ hG hn c hc he hprofile
  let n := Fintype.card V
  let D := 512*c*Real.sqrt n
  let H := trimmed G D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hH : NoWire t T₀ H := hG.of_le (trimmed_le G D)
  have htr := trim_loss_le G (K := 512*c) hc.le (by positivity) hprofile
  have hcoeff : 8*c*Real.sqrt (2*c) / Real.sqrt (512*c) = c/2 := by
    rw [show 512*c = (16 : ℝ)^2*(2*c) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num : 0 ≤ (16 : ℝ))]
    field_simp [ne_of_gt (Real.sqrt_pos_of_pos (show 0 < 2*c by positivity))]
    ring
  rw [hcoeff] at htr
  change (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + c / 2 * scale32 n at htr
  change (G.edgeFinset.card : ℝ) = c * scale32 n at he
  have hhalf : c * scale32 n ≤ 2 * (H.edgeFinset.card : ℝ) := by linarith only [he,htr]
  have he2 := pow_le_pow_left₀ (mul_nonneg hc.le (scale32_nonneg n)) hhalf 2
  rw [mul_pow c, scale32_sq] at he2
  have hd2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) H.maxDegree) (trimmed_maxDegree_le G hD) 2
  change (H.maxDegree : ℝ)^2 ≤ (512*c*Real.sqrt n)^2 at hd2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hd2
  have hsq : (524288 : ℝ) * (2 * (H.edgeFinset.card : ℝ))^2 ≤
      524288 * ((B : ℝ)+1) * (n : ℝ)^3 + (n : ℝ)^2 * (H.maxDegree : ℝ)^2 := by
    exact_mod_cast hB H hH
  have hh : 524288 * (c^2 * (n : ℝ)^3) ≤
      524288 * ((B : ℝ)+1) * (n : ℝ)^3 + (n : ℝ)^2 * ((512*c)^2*n) := calc
    _ ≤ 524288 * (2 * (H.edgeFinset.card : ℝ))^2 := by gcongr 524288 * ?_
    _ ≤ _ := hsq
    _ ≤ _ := by gcongr _ + (_ * ?_)
  have hpos : 0 < (n : ℝ)^3 := by have : 0 < n := hn; positivity
  have hc2 : c^2 ≤ 2*((B : ℝ)+1) := (mul_le_mul_iff_left₀ hpos).mp <| by nlinarith only [hh]
  exact Real.le_sqrt_of_sq_le hc2

end NonFano
