import Submission.CFSContraction

/-!
# Fixed-round CFS contraction

Rounding the degree threshold costs only an absolute constant. Iteration
retains exact original-edge accounting through `Packing.comp`.
-/

open scoped Classical

set_option maxHeartbeats 800000

namespace CFSApproximation

open SimpleGraph

universe u

variable {V : Type u} [Fintype V] {K ε : ℝ}

/-- A real-threshold version with a uniform absolute coefficient, valid also
below degree one. -/
theorem OrderApproximation.contract_real (happrox : OrderApproximation.{u} K ε)
    (hK : 0 ≤ K) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (G : SimpleGraph V) {d : ℝ}
    (hm : (G.edgeFinset.card : ℝ) ≤ Fintype.card V * d) :
    ∃ P : Packing G,
      (P.pieces.card : ℝ) ≤ (1 + 2 * K) * Fintype.card V ∧
      (P.residual.edgeFinset.card : ℝ) ≤
        30 * Fintype.card V * (max 1 d) ^ (1 - ε) := by
  let D : ℕ := ⌈max 1 d⌉₊ + 3
  have hd₁ : 1 ≤ max 1 d := le_max_left _ _
  have hd₀ : 0 ≤ max 1 d := le_trans zero_le_one hd₁
  have hceil := Nat.le_ceil (max 1 d)
  have hdD : d ≤ (D : ℝ) := by
    have hd := le_max_right 1 d
    dsimp [D]
    push_cast
    linarith
  have hmD : G.edgeFinset.card ≤ Fintype.card V * D := by
    have hh := hm.trans (mul_le_mul_of_nonneg_left hdD (by positivity : (0 : ℝ) ≤ Fintype.card V))
    exact_mod_cast hh
  obtain ⟨P, hPc, hPr⟩ := happrox.contract_nat hK hε₁ G (by dsimp [D]; omega) hmD
  refine ⟨P, hPc, hPr.trans ?_⟩
  have hceil' := Nat.ceil_lt_add_one hd₀
  have hDsmall : (D : ℝ) ≤ 5 * max 1 d := by
    dsimp [D]
    push_cast
    linarith
  have hr : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁
  have hp : (15 : ℝ) ^ (1 - ε) ≤ 15 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
  calc
    2 * Fintype.card V * (3 * (D : ℝ)) ^ (1 - ε)
      ≤ 2 * Fintype.card V * (15 * max 1 d) ^ (1 - ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith) hr) (by positivity)
    _ = 2 * Fintype.card V * ((15 : ℝ) ^ (1 - ε) * (max 1 d) ^ (1 - ε)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 15) hd₀]
    _ ≤ 2 * Fintype.card V * (15 * (max 1 d) ^ (1 - ε)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hd₀ _)) (by positivity)
    _ = 30 * Fintype.card V * (max 1 d) ^ (1 - ε) := by ring

/-- The fixed point of the power-contraction recurrence. -/
lemma contraction_fixed_point {C ε : ℝ} (hC : 0 < C) (hε : ε ≠ 0) :
    C * (C ^ (1 / ε)) ^ (1 - ε) = C ^ (1 / ε) := by
  calc
    C * (C ^ (1 / ε)) ^ (1 - ε)
      = C ^ (1 : ℝ) * C ^ ((1 / ε) * (1 - ε)) := by
        rw [Real.rpow_one, Real.rpow_mul hC.le]
    _ = C ^ (1 + (1 / ε) * (1 - ε)) := (Real.rpow_add hC _ _).symm
    _ = C ^ (1 / ε) := by
      congr 1
      field_simp
      <;> ring

/-- A general fixed-round API. The step hypothesis must provide genuine
`Packing`s; a numerical bound without exact edge accounting is not enough.
The coefficient `C^(1/ε)` is independent of the number of rounds. -/
theorem iterate_contraction {A C ε : ℝ} (hC : 1 ≤ C) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (step : ∀ (H : SimpleGraph V) (d : ℝ),
      (H.edgeFinset.card : ℝ) ≤ Fintype.card V * d →
      ∃ P : Packing H,
        (P.pieces.card : ℝ) ≤ A * Fintype.card V ∧
        (P.residual.edgeFinset.card : ℝ) ≤
          C * Fintype.card V * (max 1 d) ^ (1 - ε))
    (G : SimpleGraph V) {d : ℝ}
    (hm : (G.edgeFinset.card : ℝ) ≤ Fintype.card V * d) (t : ℕ) :
    ∃ P : Packing G,
      (P.pieces.card : ℝ) ≤ (t : ℝ) * A * Fintype.card V ∧
      (P.residual.edgeFinset.card : ℝ) ≤
        Fintype.card V * C ^ (1 / ε) * (max 1 d) ^ ((1 - ε) ^ t) := by
  have hd₁ : 1 ≤ max 1 d := le_max_left _ _
  have hd₀ : 0 ≤ max 1 d := le_trans zero_le_one hd₁
  have hfix₁ : 1 ≤ C ^ (1 / ε) := Real.one_le_rpow hC (by positivity)
  have hfix₀ : 0 ≤ C ^ (1 / ε) := le_trans zero_le_one hfix₁
  have hr : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁
  induction t with
  | zero =>
    refine ⟨Packing.refl G, ?_, ?_⟩
    · simp only [Packing.refl_pieces, Finset.card_empty, Nat.cast_zero, zero_mul, le_refl]
    · simp only [pow_zero, Real.rpow_one, edgeFinset_card, Set.fintypeCard_eq_ncard] at hm ⊢
      change (G.edgeSet.ncard : ℝ) ≤ Fintype.card V * C ^ (1 / ε) * max 1 d
      calc
        (G.edgeSet.ncard : ℝ) ≤ Fintype.card V * d := hm
        _ ≤ Fintype.card V * max 1 d :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        _ ≤ Fintype.card V * C ^ (1 / ε) * max 1 d :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) hfix₁) hd₀
  | succ t ih =>
    obtain ⟨P, hPc, hPr⟩ := ih
    let B : ℝ := C ^ (1 / ε) * (max 1 d) ^ ((1 - ε) ^ t)
    have hB₁ : 1 ≤ B :=
      one_le_mul_of_one_le_of_one_le hfix₁ (Real.one_le_rpow hd₁ (pow_nonneg hr t))
    have hPrB : (P.residual.edgeFinset.card : ℝ) ≤ Fintype.card V * B := by
      dsimp [B]
      simpa only [mul_assoc] using hPr
    obtain ⟨Q, hQc, hQr⟩ := step P.residual B hPrB
    have hBstep : C * (max 1 B) ^ (1 - ε) =
        C ^ (1 / ε) * (max 1 d) ^ ((1 - ε) ^ (t + 1)) := by
      rw [max_eq_right hB₁]
      dsimp [B]
      rw [Real.mul_rpow hfix₀ (Real.rpow_nonneg hd₀ _), ← Real.rpow_mul hd₀,
        ← mul_assoc, contraction_fixed_point (lt_of_lt_of_le zero_lt_one hC) hε₀.ne']
      rw [pow_succ]
    refine ⟨P.comp Q, ?_, ?_⟩
    · calc
        ((P.comp Q).pieces.card : ℝ) ≤ P.pieces.card + Q.pieces.card := by
          exact_mod_cast P.comp_card_le Q
        _ ≤ (t : ℝ) * A * Fintype.card V + A * Fintype.card V := add_le_add hPc hQc
        _ = ((t + 1 : ℕ) : ℝ) * A * Fintype.card V := by push_cast; ring
    · have hQr' : (Q.residual.edgeFinset.card : ℝ) ≤
          Fintype.card V * C ^ (1 / ε) * (max 1 d) ^ ((1 - ε) ^ (t + 1)) := by
        calc
          (Q.residual.edgeFinset.card : ℝ) ≤
              C * Fintype.card V * (max 1 B) ^ (1 - ε) := hQr
          _ = Fintype.card V * (C * (max 1 B) ^ (1 - ε)) := by ring
          _ = Fintype.card V * C ^ (1 / ε) * (max 1 d) ^ ((1 - ε) ^ (t + 1)) := by
            rw [hBstep, mul_assoc]
      simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hQr' ⊢
      change (Q.residual.edgeSet.ncard : ℝ) ≤ _
      exact hQr'

/-- Fixed-round CFS contraction derived from the explicit order approximation.
For ε=1/10 the residual is at most `30^10 n max(1,d)^((9/10)^t)`.
The number of paid pieces is at most `t(1+2K)n`. -/
theorem OrderApproximation.iterate (happrox : OrderApproximation.{u} K ε)
    (hK : 0 ≤ K) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (G : SimpleGraph V) {d : ℝ}
    (hm : (G.edgeFinset.card : ℝ) ≤ Fintype.card V * d) (t : ℕ) :
    ∃ P : Packing G,
      (P.pieces.card : ℝ) ≤ (t : ℝ) * (1 + 2 * K) * Fintype.card V ∧
      (P.residual.edgeFinset.card : ℝ) ≤
        Fintype.card V * (30 : ℝ) ^ (1 / ε) * (max 1 d) ^ ((1 - ε) ^ t) := by
  apply iterate_contraction (by norm_num : (1 : ℝ) ≤ 30) hε₀ hε₁
      (fun H d hm => happrox.contract_real hK hε₀.le hε₁ H hm) G hm t

end CFSApproximation
