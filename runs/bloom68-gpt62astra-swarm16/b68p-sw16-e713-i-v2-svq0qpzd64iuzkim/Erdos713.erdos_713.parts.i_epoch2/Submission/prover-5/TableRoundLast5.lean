import Submission.TableThin5
import Submission.Research6.Stable

/-!
# Rounding the size of a thinned table

Dividing the disagreement count by the positive table size converts the hypotheses of
`Bounds` to the hypotheses of `Erdos713.Stability.stable_card`. The resulting window is
for `A.card`; the two bounds on `A.card` turn it into a window for `d`.
-/

namespace Plane713.TableThin

open Erdos713.Stability Finset

/-- The fraction of inputs where two permutations disagree. Left multiplication relabels
outputs injectively, and right multiplication reindexes the inputs by a bijection. -/
noncomputable def normalizedHamming (d : ℕ) : BiDist (Equiv.Perm (Fin d)) where
  d p q := (hammingDist p.toFun q.toFun : ℝ) / d
  refl p := by simp
  symm p q := by rw [hammingDist_comm p.toFun q.toFun]
  tri p q r := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    exact_mod_cast hammingDist_triangle p.toFun q.toFun r.toFun
  left a p q := congrArg (fun n : ℕ ↦ (n : ℝ) / d)
    (hammingDist_comp (x := p.toFun) (y := q.toFun) (fun _ : Fin d ↦ a.toFun)
      (fun _ ↦ a.injective))
  right a p q := by
    apply congrArg (fun n : ℕ ↦ (n : ℝ) / d)
    unfold hammingDist
    apply Finset.card_equiv a
    intro x
    rw [mem_filter_univ, mem_filter_univ]
    rfl

/-- A positive table size satisfying the thinning bounds lies within the stated window
of a power of two. -/
theorem exists_pow_two_of_bounds {d : ℕ} {A B : Finset (Equiv.Perm (Fin d))}
    (hd : 0 < d) (h : Bounds A B) :
    ∃ p : ℕ, (9 / 10 : ℝ) * d ≤ 2 ^ p ∧ (2 : ℝ) ^ p ≤ (11 / 10 : ℝ) * d := by
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hAl := h.cardA_lower
  have hAu : (A.card : ℝ) ≤ d := by exact_mod_cast h.cardA_upper
  have hA : A.Nonempty := card_pos.mp <| Nat.cast_pos.mp <|
    (mul_pos (by norm_num [t] : 0 < 1 - t) hdR).trans_le hAl
  have hsep : Sep (normalizedHamming d) A (1 - t) := by
    intro p hp q hq hpq
    exact (le_div_iff₀ hdR).2 (h.sep p hp q hq hpq)
  have hgood : ∀ p ∈ B, Good (normalizedHamming d) A t p := by
    intro p hp
    simpa only [Good, closeDom, normalizedHamming, div_le_iff₀ hdR] using h.products p hp
  obtain ⟨p, hl, hu⟩ := stable_card (normalizedHamming d) A B t_pos.le t_le hA h.subset
    h.cardB_lower hsep hgood (fun a ha ↦ (div_le_iff₀ hdR).2 (h.invol a ha))
  dsimp only [t] at hAl hl hu
  exact ⟨p, by linarith only [hdR, hAl, hl], by linarith only [hdR, hAu, hu]⟩

end Plane713.TableThin
