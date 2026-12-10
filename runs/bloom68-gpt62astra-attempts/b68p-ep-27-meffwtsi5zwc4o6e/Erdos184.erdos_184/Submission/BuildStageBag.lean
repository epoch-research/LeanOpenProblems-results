import Submission.Stage

/-! Per-bag edge accounts at the degree scale `q^1000`. -/

namespace EG.StageProof

/-- Bounds linear in the number `n` of vertex copies. The same reserve must work
for every choice of the subgraph `U` later presented for repair. -/
structure Account (E R J : ES) (n : ℕ) (C m : ℝ) : Prop where
  subR : R ⊆ E
  subJ : J ⊆ E \ R
  sizeJ : (J.card : ℝ) ≤ m * n
  paid : (cost (E \ (R ∪ J)) : ℝ) ≤ C * n
  repair : ∀ U ⊆ R, (cost U : ℝ) ≤ C * n

/-- A high-degree star in the input has enough edges in the reserve. -/
def Preserves (q : ℝ) (E R : ES) : Prop :=
  ∀ x, q^1000/2 ≤ (deg E x : ℝ) → q^990/10 ≤ (deg R x : ℝ)

/-- The small extra power in thinning fits within a factor `q²`. The remaining
factor `q` absorbs both the thinning coefficient and the doubling of bag order. -/
private lemma thinning_budget {q C n : ℝ} (hq : 2 ≤ q) (hCq : 2*C ≤ q)
    (hn : 0 ≤ n) (hnq : n ≤ 2*q^1020) : C * n^(1 + (0.001 : ℝ)) ≤ (q^3/2)*n := by
  have hq₁ : 1 ≤ q := by linarith only [hq]
  have hq₀ := zero_le_one.trans hq₁
  have hupper : n ≤ q^2000 := calc
    n ≤ 2*q^1020 := hnq
    _ ≤ q*q^1020 := mul_le_mul_of_nonneg_right hq (pow_nonneg hq₀ _)
    _ = q^1021 := (pow_succ' q 1020).symm
    _ ≤ _ := pow_le_pow_right₀ hq₁ (by decide)
  have hroot : n^(0.001 : ℝ) ≤ q^2 := calc
    _ ≤ (q^(2000 : ℕ))^(0.001 : ℝ) := Real.rpow_le_rpow hn hupper (by norm_num)
    _ = q^2 := by rw [← Real.rpow_natCast_mul hq₀]; norm_num
  rw [Real.rpow_one_add' hn (by norm_num : (1 : ℝ) + 0.001 ≠ 0)]
  calc
    C * (n * n^(0.001 : ℝ)) ≤ (q/2) * (n * q^2) :=
      mul_le_mul (by linarith only [hCq]) (mul_le_mul_of_nonneg_left hroot hn)
        (mul_nonneg hn (Real.rpow_nonneg hn _)) (by positivity)
    _ = _ := by ring

/-- Uniform local rates. First take the reserve, then thin only the nonreserve. -/
theorem bag_accounts : ∃ C Q : ℝ, 0 ≤ C ∧ 0 ≤ Q ∧ ∀ {q : ℝ}, Q ≤ q →
    ∀ (S : VS) (E : ES), Valid S E → (S.card : ℝ) ≤ 2*q^1020 →
      ∃ R J, Account E R J S.card C (q^3/2) ∧ Preserves q E R := by
  obtain ⟨B, hB, thin⟩ := thinning_pos (0.001 : ℝ) (by norm_num)
  let C := max B (Reserve.billConstant 512 : ℝ)
  have hBC : B ≤ C := le_max_left ..
  have hRC : (Reserve.billConstant 512 : ℝ) ≤ C := le_max_right ..
  refine ⟨C, max 2 (2*B), hB.le.trans hBC, (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left ..), ?_⟩
  intro q hq S E hv hs
  have hq₂ : 2 ≤ q := (le_max_left ..).trans hq
  have hq₀ : 0 ≤ q := by linarith only [hq₂]
  have horder : (q^1000)^(1.02 : ℝ) = q^1020 := by
    rw [← Real.rpow_natCast_mul hq₀]; norm_num
  have hdegree : (q^1000)^(0.99 : ℝ) = q^990 := by
    rw [← Real.rpow_natCast_mul hq₀]; norm_num
  obtain ⟨R, hr, _, high, bill⟩ := reserve (d := q^1000) (pow_nonneg hq₀ _) hv (by rwa [horder])
  obtain ⟨J, hj, paid, size⟩ := thin S (E \ R) (Thin.validSub hv Finset.sdiff_subset)
  have hdel : (E \ R) \ J = E \ (R ∪ J) := sdiff_sdiff_left
  rw [hdel] at paid
  refine ⟨R, J, ⟨hr, hj, size.trans (thinning_budget hq₂ ((le_max_right ..).trans hq)
    (Nat.cast_nonneg _) hs), paid.trans (mul_le_mul_of_nonneg_right hBC (Nat.cast_nonneg _)), ?_⟩, ?_⟩
  · intro U hU
    have hb : (cost U : ℝ) ≤ (Reserve.billConstant 512 : ℝ) * S.card := by exact_mod_cast bill U hU
    exact hb.trans (mul_le_mul_of_nonneg_right hRC (Nat.cast_nonneg _))
  · simpa only [Preserves, hdegree] using high

end EG.StageProof
