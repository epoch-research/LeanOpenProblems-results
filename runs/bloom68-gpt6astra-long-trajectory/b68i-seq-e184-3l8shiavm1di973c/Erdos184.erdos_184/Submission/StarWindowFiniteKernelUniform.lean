import Submission.StarWindowFiniteKernel

/-!
# Actual finite available-choice rows

Uniform next draws on finite candidate rows supply return-target and allowed-
color kernels. Empty rows have an explicit deterministic fallback, so a process
can be defined at unreachable histories without inventing a conditional law.
Availability proofs are required only where the application uses uniformity.
-/

open scoped BigOperators Classical
noncomputable section
namespace StarWindowFiniteKernel
open FiniteLaw
variable {Ω : Type*} [Fintype Ω]

/-- Uniform law on a nonempty actual candidate row. -/
def uniformOn (s : Finset Ω) (hs : s.Nonempty) : Distribution Ω where
  weight x := if x ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  total := by
    have hc : (s.card : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hs.card_pos)
    simp [Finset.sum_ite_mem, hc]

lemma uniformOn_weight (s : Finset Ω) (hs : s.Nonempty) (x : Ω) :
    (uniformOn s hs).weight x = if x ∈ s then (s.card : ℝ)⁻¹ else 0 := rfl

lemma uniformOn_pos_iff (s : Finset Ω) (hs : s.Nonempty) (x : Ω) :
    0 < (uniformOn s hs).weight x ↔ x ∈ s := by
  rw [uniformOn_weight]
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  by_cases hx : x ∈ s <;> simp [hx, inv_pos.mpr hc]

/-- Total definition at all histories; on an empty row the fallback is explicit. -/
def uniformOr (s : Finset Ω) (fallback : Ω) : Distribution Ω :=
  if hs : s.Nonempty then uniformOn s hs else Distribution.pointMass fallback

lemma uniformOr_of_nonempty (s : Finset Ω) (fallback : Ω) (hs : s.Nonempty) :
    uniformOr s fallback = uniformOn s hs := by simp [uniformOr, hs]

lemma uniformOr_empty (fallback : Ω) : uniformOr (∅ : Finset Ω) fallback =
    Distribution.pointMass fallback := by simp [uniformOr]

/-- Actual candidate availability implies a target-probability envelope.
For normal returns use `a=k/4`, and for exceptional returns use `a=k/2`. -/
lemma uniformOr_weight_le (s : Finset Ω) (fallback : Ω) {a : ℝ}
    (ha : 0 < a) (hs : a ≤ s.card) (x : Ω) : (uniformOr s fallback).weight x ≤ 1 / a := by
  have hc : (0 : ℝ) < s.card := ha.trans_le hs
  have hn : s.Nonempty := Finset.card_pos.mp (by exact_mod_cast hc)
  rw [uniformOr_of_nonempty s fallback hn, uniformOn_weight]
  split_ifs
  · simpa only [one_div] using one_div_le_one_div_of_le ha hs
  · exact (one_div_pos.mpr ha).le

/-- Zero-mass candidate outcomes are not accidentally counted as legal choices. -/
lemma uniformOr_supported (s : Finset Ω) (fallback : Ω) (hs : s.Nonempty) (x : Ω)
    (hx : 0 < (uniformOr s fallback).weight x) : x ∈ s := by
  rw [uniformOr_of_nonempty s fallback hs] at hx
  exact (uniformOn_pos_iff s hs x).mp hx

end StarWindowFiniteKernel
