import Submission.CFSIteration

/-!
# One hundred rounds suffice above an absolute degree threshold

This specializes the complete conditional CFS theorem to ε=1/10 and shows
that one hundred rounds reduce the initial edge budget `n D^32` to
`n D^(1/1024)`. The threshold `30^81920` is an absolute constant.
-/

open scoped Classical

set_option maxHeartbeats 800000

namespace CFSApproximation

open SimpleGraph

universe u

variable {V : Type u} [Fintype V] {K : ℝ}

lemma hundred_round_exponent :
    32 * ((9 : ℝ) / 10) ^ (100 : ℕ) ≤ 7 / 8192 := by norm_num

/-- **One hundred actual contraction rounds.** The large threshold is fixed,
not graph-dependent. The conclusion includes a genuine residual graph and
an exact edge-disjoint packing with at most `100(1+2K)n` paid pieces. -/
theorem OrderApproximation.hundred_rounds
    (happrox : OrderApproximation.{u} K ((1 : ℝ) / 10)) (hK : 0 ≤ K)
    (G : SimpleGraph V) {D : ℝ} (hD : (30 : ℝ) ^ (81920 : ℕ) ≤ D)
    (hm : (G.edgeFinset.card : ℝ) ≤ Fintype.card V * D ^ (32 : ℕ)) :
    ∃ P : Packing G,
      (P.pieces.card : ℝ) ≤ 100 * (1 + 2 * K) * Fintype.card V ∧
      (P.residual.edgeFinset.card : ℝ) ≤ Fintype.card V * D ^ ((1 : ℝ) / 1024) := by
  have hD₁ : 1 ≤ D := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 30)).trans hD
  have hD₀ : 0 ≤ D := le_trans zero_le_one hD₁
  have hDp : 0 < D := lt_of_lt_of_le zero_lt_one hD₁
  have hDpow : 1 ≤ D ^ (32 : ℕ) := one_le_pow₀ hD₁
  obtain ⟨P, hPc, hPr⟩ := happrox.iterate hK (by norm_num) (by norm_num) G hm 100
  have heps₁ : 1 / ((1 : ℝ) / 10) = 10 := by norm_num
  have heps₂ : 1 - ((1 : ℝ) / 10) = 9 / 10 := by norm_num
  rw [heps₁, heps₂, max_eq_right hDpow] at hPr
  refine ⟨P, by simpa only [Nat.cast_ofNat] using hPc, hPr.trans ?_⟩
  have hconst : (30 : ℝ) ^ (10 : ℝ) ≤ D ^ ((1 : ℝ) / 8192) := by
    calc
      (30 : ℝ) ^ (10 : ℝ) = ((30 : ℝ) ^ (81920 : ℕ)) ^ ((1 : ℝ) / 8192) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 30)]
        norm_num
      _ ≤ D ^ ((1 : ℝ) / 8192) := Real.rpow_le_rpow (by positivity) hD (by norm_num)
  have hsmall : (D ^ (32 : ℕ)) ^ (((9 : ℝ) / 10) ^ (100 : ℕ)) ≤
      D ^ ((7 : ℝ) / 8192) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD₀]
    exact Real.rpow_le_rpow_of_exponent_le hD₁ hundred_round_exponent
  calc
    Fintype.card V * (30 : ℝ) ^ (10 : ℝ) *
        (D ^ (32 : ℕ)) ^ (((9 : ℝ) / 10) ^ (100 : ℕ))
      ≤ Fintype.card V * D ^ ((1 : ℝ) / 8192) *
          (D ^ (32 : ℕ)) ^ (((9 : ℝ) / 10) ^ (100 : ℕ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst (by positivity))
          (Real.rpow_nonneg (by positivity) _)
    _ ≤ Fintype.card V * D ^ ((1 : ℝ) / 8192) * D ^ ((7 : ℝ) / 8192) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = Fintype.card V * D ^ ((1 : ℝ) / 1024) := by
      rw [mul_assoc, ← Real.rpow_add hDp]
      norm_num

/-- The standard large base `2^(2^20)` exceeds the absolute threshold used
above. No evaluation of these enormous powers is needed in the proof. -/
lemma hundred_round_threshold_le_dyadic_base :
    (30 : ℝ) ^ (81920 : ℕ) ≤ (2 : ℝ) ^ ((2 : ℕ) ^ (20 : ℕ)) := by
  calc
    (30 : ℝ) ^ (81920 : ℕ) ≤ ((2 : ℝ) ^ (5 : ℕ)) ^ (81920 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (2 : ℝ) ^ (5 * 81920 : ℕ) := (pow_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ ((2 : ℕ) ^ (20 : ℕ)) := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- A real upper bound for all degrees is also an edge budget per vertex.
(The handshaking identity actually gives twice this strength.) -/
lemma edge_count_le_card_mul_of_degree_le (G : SimpleGraph V) {d : ℝ}
    (hd : ∀ v, (G.degree v : ℝ) ≤ d) :
    (G.edgeFinset.card : ℝ) ≤ Fintype.card V * d := by
  have hs : (∑ v, (G.degree v : ℝ)) ≤ Fintype.card V * d := by
    calc
      (∑ v, (G.degree v : ℝ)) ≤ ∑ _v : V, d := Finset.sum_le_sum fun v _ => hd v
      _ = Fintype.card V * d := by simp
  have he : (∑ v, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hn : (0 : ℝ) ≤ G.edgeFinset.card := by positivity
  linarith

/-- A direct maximum-degree input for the global wrapper. -/
theorem OrderApproximation.hundred_rounds_of_maxDegree
    (happrox : OrderApproximation.{u} K ((1 : ℝ) / 10)) (hK : 0 ≤ K)
    (G : SimpleGraph V) {D : ℝ} (hD : (30 : ℝ) ^ (81920 : ℕ) ≤ D)
    (hmax : (G.maxDegree : ℝ) ≤ D ^ (32 : ℕ)) :
    ∃ P : Packing G,
      (P.pieces.card : ℝ) ≤ 100 * (1 + 2 * K) * Fintype.card V ∧
      (P.residual.edgeFinset.card : ℝ) ≤ Fintype.card V * D ^ ((1 : ℝ) / 1024) := by
  apply happrox.hundred_rounds hK G hD
  apply edge_count_le_card_mul_of_degree_le
  intro v
  exact (show (G.degree v : ℝ) ≤ G.maxDegree by exact_mod_cast G.degree_le_maxDegree v).trans hmax

end CFSApproximation
