import Mathlib

/-!
# Finite-field avoidance of a nonzero coefficient polynomial

The installed Schwartz--Zippel theorem is transported from `Fin` variables and
nonnegative rational probabilities to arbitrary finite variable types and real
cardinal inequalities. Mapping from the prime field preserves nonzeroness and
total degree.
-/

noncomputable section

namespace Submission.Lower.Random

open MvPolynomial

open Classical in
/-- Schwartz--Zippel for the full finite affine space, with arbitrary labels. -/
theorem card_zeros_le {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [Fintype K]
    (h : MvPolynomial σ K) (hne : h ≠ 0) :
    (Fintype.card {x : σ → K // eval x h = 0} : ℝ) ≤
      (h.totalDegree : ℝ) / Fintype.card K * Fintype.card (σ → K) := by
  classical
  let e := Fintype.equivFin σ
  let p : MvPolynomial (Fin (Fintype.card σ)) K := rename e h
  have hp : p ≠ 0 := by
    intro he
    apply hne
    exact (rename_injective e e.injective) (he.trans (map_zero _).symm)
  let coords : (σ → K) ≃ (Fin (Fintype.card σ) → K) := {
    toFun := fun x => x ∘ e.symm
    invFun := fun x => x ∘ e
    left_inv := fun x => by funext j; simp
    right_inv := fun x => by funext j; simp }
  have heval (x : σ → K) : eval (coords x) p = eval x h := by
    simp [p, coords, eval_rename, Function.comp_def]
  have hc : Fintype.card {x : σ → K // eval x h = 0} =
      Fintype.card {x : Fin (Fintype.card σ) → K // eval x p = 0} :=
    Fintype.card_congr (coords.subtypeEquiv fun x => by rw [heval])
  have hs := schwartz_zippel_totalDegree hp (Finset.univ : Finset K)
  rw [Fintype.piFinset_univ, Finset.card_univ, ← Fintype.card_subtype] at hs
  have hr : (Fintype.card {x : Fin (Fintype.card σ) → K // eval x p = 0} : ℝ) /
      (Fintype.card K : ℝ) ^ Fintype.card σ ≤
        (p.totalDegree : ℝ) / Fintype.card K := by
    simpa only [NNRat.cast_div, NNRat.cast_pow, NNRat.cast_natCast] using
      (NNRat.cast_le (K := ℝ)).mpr hs
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hd : (p.totalDegree : ℝ) ≤ h.totalDegree := by
    exact_mod_cast totalDegree_rename_le e h
  rw [hc, Fintype.card_fun, Nat.cast_pow]
  calc
    _ ≤ (p.totalDegree : ℝ) / Fintype.card K * (Fintype.card K : ℝ) ^ Fintype.card σ :=
      (div_le_iff₀ (pow_pos hq _)).mp hr
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd hq.le)
      (by positivity)

open Classical in
/-- At field order at least twice the polynomial degree, at most half the
coefficient vectors are exceptional. -/
theorem card_aeval_zeros_le_half {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [Fintype K]
    [Algebra (ZMod 2) K] (h : MvPolynomial σ (ZMod 2)) (hne : h ≠ 0)
    (hq : 2 * h.totalDegree ≤ Fintype.card K) :
    ((Finset.univ.filter fun x : σ → K => aeval x h = 0).card : ℝ) ≤
      (Fintype.card (σ → K) : ℝ) / 2 := by
  classical
  let p : MvPolynomial σ K := map (algebraMap (ZMod 2) K) h
  have hinj : Function.Injective (algebraMap (ZMod 2) K) := (algebraMap (ZMod 2) K).injective
  have hp : p ≠ 0 := by
    intro he
    apply hne
    exact (map_injective _ hinj) (he.trans (map_zero _).symm)
  have hd : p.totalDegree = h.totalDegree := by
    unfold MvPolynomial.totalDegree
    rw [support_map_of_injective h hinj]
  have hbound := card_zeros_le p hp
  have hval (x : σ → K) : eval x p = aeval x h := by
    simp only [p, eval_map, aeval_def]
  simp_rw [hval] at hbound
  rw [Fintype.card_subtype, hd] at hbound
  have hqpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hdegree : (h.totalDegree : ℝ) / Fintype.card K ≤ 1 / 2 := by
    apply (div_le_iff₀ hqpos).mpr
    have hr : 2 * (h.totalDegree : ℝ) ≤ Fintype.card K := by exact_mod_cast hq
    linarith
  calc
    _ ≤ (h.totalDegree : ℝ) / Fintype.card K * Fintype.card (σ → K) := hbound
    _ ≤ (1 / 2 : ℝ) * Fintype.card (σ → K) :=
      mul_le_mul_of_nonneg_right hdegree (Nat.cast_nonneg _)
    _ = _ := by ring

end Submission.Lower.Random
