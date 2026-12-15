import Submission.PrimeTuples
import Submission.Rows

/-!
# Exclusion of intervening primes on thin progressions

The triple condition in the finite cycle argument follows from a size bound
on the entire set of live shifts `V`. Neither independence nor a conjecture on
prime triples is required for this step.
-/

open Finset Real

namespace Erdos5

open Sift

theorem upper_triples {w R L u M W : ℕ} {A B V : Finset ℕ}
    (hw : 6 ≤ w) (hr : w ≤ R) (hu : R < u) (hM : R^48 ≤ M) (hw' : 0 < W)
    (hW : ∀ p ∈ band w R, Nat.Coprime p W) (hl : L ≤ w^2)
    (ha : A ⊆ V) (hb : B ⊆ V) (hv : V ⊆ Icc 0 L) (hab : Disjoint A B)
    (hlive : ∀ m < M, ∀ c ≤ L, (u + W*m + c).Prime → c ∈ V) :
    (progression u W M).avg (fun n => (blockCount A n : ℝ) * (blockCount B n : ℝ) *
      ((blockCount (Icc 0 L) n - 2 : ℕ) : ℝ)) ≤
      (A.card : ℝ) * B.card * V.card * (2048 * scaleFactor w R ^ 3) := by
  have hR : 1 < R := by omega
  have := scaleFactor_pos (w := w) hR
  refine progression_triples hw' ((show 0 < R^48 by positivity).trans_le hM) (by positivity)
    ha hb hv hab hlive ?_
  intro a ha' b hb' c hc hca hcb
  have hne : a ≠ b := by rintro rfl; exact disjoint_left.mp hab ha' hb'
  exact triple_bound hw hr hu hM hW hl (mem_Icc.mp (hv (ha ha'))).2 (mem_Icc.mp (hv (hb hb'))).2
    (mem_Icc.mp (hv hc)).2 hne hca hcb

/-- Progression form of the finite moment criterion. The reference mass at each
vertex is the block size times a common prime density `d`. -/
theorem atScale_on_progression {C ε X : ℝ} {w R L u M W r T : ℕ} {V : Finset ℕ}
    {A : ℕ → Finset ℕ} {d η D δ : ℝ} {B : ℕ → ℕ → ℕ → ℝ}
    (hw : 6 ≤ w) (hr : w ≤ R) (hu : R < u) (hM : R^48 ≤ M) (hw' : 0 < W)
    (hW : ∀ p ∈ band w R, Nat.Coprime p W) (hl : L ≤ w^2)
    (hX : X ≤ u) (hY : ((u + W*M + L : ℕ) : ℝ) ≤ 3 * X)
    (hv : V ⊆ Icc 0 L) (hlive : ∀ m < M, ∀ c ≤ L, (u + W*m + c).Prime → c ∈ V)
    (hthin : V.card * (2048 * scaleFactor w R ^ 3) ≤ d ^ 2 * δ)
    (hodd : Odd r) (hsub : ∀ i ≤ r, A i ⊆ V) (hn : ∀ i ≤ r, (A i).Nonempty)
    (hband : ∀ i < r, ∀ a ∈ A i, ∀ b ∈ A (i+1),
      a ≠ b ∧ |(Nat.dist a b : ℝ) / log X - C| < ε)
    (hd : 0 < d) (hsmall : (2 * (r : ℝ)^2 + 3) * δ < 1) (herr : 4 * η + D / T ≤ δ)
    (hstats : (progression u W M).TierBounds r T
      (fun i n => blockCount (A i) n / ((A i).card * d)) B η D) : AtScale C ε X := by
  refine atScale_of_tiers (L := L) (μ := fun i => (A i).card * d) hodd ?_ ?_ hband ?_ hsmall herr hstats ?_
  · intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have hm' := (mem_range.mp hm).le
    refine ⟨hX.trans (by exact_mod_cast Nat.le_add_right u (W*m)), ?_⟩
    exact le_trans (Nat.cast_le.mpr (by gcongr)) hY
  · exact fun i hi a ha => (mem_Icc.mp (hv (hsub i hi ha))).2
  · exact fun i hi => mul_pos (Nat.cast_pos.mpr (card_pos.mpr (hn i hi))) hd
  · intro i hi
    have hdis : Disjoint (A i) (A (i+1)) :=
      disjoint_left.mpr fun {a} ha hb => (hband i hi a ha a hb).1 rfl
    refine (upper_triples hw hr hu hM hw' hW hl (hsub i hi.le) (hsub (i+1) hi) hv hdis hlive).trans ?_
    rw [mul_assoc ((A i).card * ((A (i+1)).card : ℝ))]
    refine (mul_le_mul_of_nonneg_left hthin (by positivity)).trans_eq ?_
    ring

end Erdos5
