import Submission.R970.MeshDirty15

/-! # Natural-height dirty budget on one shared rational dictionary

This adapter packages the two inputs of `DirtyFamily6.dirty_fraction_of_budget`.
It uses p15's proved count and margin. `δ` is a fixed tolerance for the discarded
parent mass, not the mode/endpoint bias. No new pairing or divisor estimate.
-/

namespace Erdos970.DirtyDictionary6
open Filter Real DirtyCount6

structure Paid (H : ℕ) (D : Finset ℚ) (A c δ : ℝ) : Prop where
  count (M : Finset ℕ) (r : ℕ → ℤ) (pos : ∀ m ∈ M, 0 < m) :
    ((badPrefixes M D r ((H : ℝ)^(1/1000 : ℝ))).card : ℝ) ≤ (H : ℝ)^(0.01 : ℝ)
  margin {Q X T base : ℝ} (lo : (log H)^A ≤ Q) (hi : Q ≤ (log H)^(2*A))
      (axis : X = (H : ℝ)/(2*Q)) (cofactor : T ≤ (H : ℝ)^(0.44 : ℝ))
      (mass : c*log Q/(log H)^2 ≤ base) :
    (H : ℝ)^(0.01 : ℝ)*T/X ≤ δ*base

/-- Use on `(tags.image Tag.m).erase 0` without requiring every tag to be nonempty. -/
theorem Paid.count_erase {H D A c δ} (h : Paid H D A c δ) (M : Finset ℕ) (r : ℕ → ℤ) :
    ((badPrefixes (M.erase 0) D r ((H : ℝ)^(1/1000 : ℝ))).card : ℝ) ≤ (H : ℝ)^(0.01 : ℝ) :=
  h.count _ r fun _ hm => Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hm)

/-- Threshold before `D`, every prefix set, every row label and all dyads. -/
theorem eventually_paid (K A c δ : ℝ) (hA : 0 < A) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ D : Finset ℚ, (D.card : ℝ) ≤ (log H)^K →
      (∀ x ∈ D, (x.num.natAbs : ℝ) ≤ (H : ℝ)^3 ∧ (x.den : ℝ) ≤ (H : ℝ)^3) →
      Paid H D A c δ := by
  filter_upwards [(MeshDirty15.eventually_badPrefixes_card_le K).natCast_atTop,
    (MeshDirty15.eventually_dirty_margin A c δ hA hc hδ).natCast_atTop] with H count fee D size height
  exact ⟨fun M r pos => count M D r pos size height,
    fun lo hi axis cofactor mass => fee lo hi axis cofactor mass (rpow_nonneg (Nat.cast_nonneg H) _) le_rfl⟩

end Erdos970.DirtyDictionary6
