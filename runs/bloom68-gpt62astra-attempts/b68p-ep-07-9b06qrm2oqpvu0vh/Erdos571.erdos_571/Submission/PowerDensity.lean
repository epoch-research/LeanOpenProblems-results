import Submission.DensityMoments
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! # Density off an arbitrary exceptional polynomial

For `a < b` and `1 ≤ d`, one coefficient tuple gives both a nonzero value of
`B` and at least half the expected edge count. The threshold can be taken to be
`max 9 (2 * B.totalDegree)`; no structural hypotheses on `B` or on a pattern
are needed.
-/

namespace Power571
open MvPolynomial AlgebraicLower571 Density
open scoped BigOperators Classical

/-- Schwartz–Zippel for coefficient tuples indexed by an arbitrary finite type,
with the nonzero formal polynomial base-changed to the sampling field. -/
private lemma prob_zero_le {H k K : Type} [DecidableEq H] [Fintype H] [Field k] [Field K] [Fintype K]
    [Algebra k K] (B : MvPolynomial H k) (hB : B ≠ 0) :
    (𝔼 c : H → K, bit (aeval c B = 0)) ≤ (B.totalDegree : ℚ) / Fintype.card K := by
  let e := Fintype.equivFin H
  let R := rename e B
  let P := MvPolynomial.map (algebraMap k K) R
  have hR : R ≠ 0 := by simpa only [R, map_zero] using (rename_injective _ e.injective).ne hB
  have hP : P ≠ 0 := by
    simpa only [P, map_zero] using (MvPolynomial.map_injective _ (algebraMap k K).injective).ne hR
  have hdeg : P.totalDegree ≤ R.totalDegree := Finset.sup_mono (support_map_subset _ _)
  calc
    _ = (𝔼 x : Fin (Fintype.card H) → K, bit (eval x P = 0)) := by
      symm
      apply Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl K))
      intro x
      change bit (eval x P = 0) = bit (aeval (x ∘ e) B = 0)
      simp only [P, eval_map, ← aeval_def, R, aeval_rename]
    _ ≤ (P.totalDegree : ℚ) / Fintype.card K := by
      have h := schwartz_zippel_totalDegree hP (Finset.univ : Finset K)
      rw [Fintype.piFinset_univ, Finset.card_univ] at h
      simpa only [Fintype.expect_eq_sum_div_card, bit, Finset.sum_boole, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow, NNRat.coe_div, NNRat.coe_natCast, NNRat.coe_pow] using
          (NNRat.coe_le_coe.mpr h)
    _ ≤ _ := by gcongr; exact hdeg.trans (totalDegree_rename_le e B)

/-- If the variance is at most the mean `μ > 8`, the lower tail below `μ/2`
cannot contain an event of probability at least `1/2`. -/
private lemma exists_large {C : Type*} [Fintype C] {E : C → ℚ} {G : C → Prop} {μ : ℚ}
    (hμ : 8 < μ) (hv : (𝔼 c, (E c - μ) ^ 2) ≤ μ) (hG : 1/2 ≤ 𝔼 c, bit (G c)) :
    ∃ c, G c ∧ μ ≤ 2 * E c := by
  by_contra! h
  have hpoint (c : C) : bit (G c) * (μ/2)^2 ≤ (E c - μ)^2 := by
    by_cases hc : G c
    · have he := h c hc
      simp only [bit, if_pos hc, one_mul]
      rw [← neg_sq (E c - μ), neg_sub]
      exact (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
    · simpa [bit, hc] using sq_nonneg (E c - μ)
  have hh : (1/2 : ℚ) * (μ/2)^2 ≤ μ := calc
    _ ≤ (𝔼 c, bit (G c)) * (μ/2)^2 := mul_le_mul_of_nonneg_right hG (sq_nonneg _)
    _ = 𝔼 c, bit (G c) * (μ/2)^2 := Finset.expect_mul ..
    _ ≤ 𝔼 c, (E c - μ)^2 := Finset.expect_le_expect fun c _ => hpoint c
    _ ≤ μ := hv
  nlinarith [mul_pos (sub_pos.mpr hμ) (show 0 < μ by linarith)]

/-- A dense polynomial host can be chosen off *any* given nonzero exceptional
polynomial, uniformly over all sufficiently large finite extensions of `ZMod 2`. -/
theorem generic_density {a b d : ℕ} (hab : a < b) (hd : 1 ≤ d)
    (B : MvPolynomial (CoeffIdx a b d) (ZMod 2)) (hB : B ≠ 0) :
    ∃ Q₀ : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K],
      Q₀ ≤ Fintype.card K → ∃ c : CoeffIdx a b d → K, aeval c B ≠ 0 ∧
        (Fintype.card K)^(2*b-a) ≤ 2 * edgeCount (tests c) := by
  refine ⟨max 9 (2 * B.totalDegree), ?_⟩
  intro K _ _ _ hQ
  obtain ⟨h9, hdeg⟩ := max_le_iff.mp hQ
  have hμ : 8 < (Fintype.card K : ℚ)^(2*b-a) := by
    exact_mod_cast (show 8 < (Fintype.card K)^(2*b-a) from
      calc 8 < Fintype.card K := by omega
           _ ≤ _ := Nat.le_self_pow (by omega) _)
  have hp : (1/2 : ℚ) ≤ 𝔼 c : CoeffIdx a b d → K, bit (aeval c B ≠ 0) := by
    have hhalf : (B.totalDegree : ℚ) / Fintype.card K ≤ 1/2 := by
      apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := K))).mpr
      linarith [show 2 * (B.totalDegree : ℚ) ≤ Fintype.card K by exact_mod_cast hdeg]
    have hind (c : CoeffIdx a b d → K) : bit (aeval c B ≠ 0) = 1 - bit (aeval c B = 0) := by
      by_cases hc : aeval c B = 0 <;> simp [bit, hc]
    simp_rw [hind, Finset.expect_sub_distrib, Fintype.expect_const]
    calc
      (1/2 : ℚ) = 1 - 1/2 := by norm_num
      _ ≤ _ := sub_le_sub_left ((prob_zero_le (K := K) B hB).trans hhalf) _
  obtain ⟨c, hc, he⟩ := exists_large hμ (edgeCount_variance (by omega : a ≤ 2*b) hd) hp
  exact ⟨c, hc, by exact_mod_cast he⟩

end Power571
