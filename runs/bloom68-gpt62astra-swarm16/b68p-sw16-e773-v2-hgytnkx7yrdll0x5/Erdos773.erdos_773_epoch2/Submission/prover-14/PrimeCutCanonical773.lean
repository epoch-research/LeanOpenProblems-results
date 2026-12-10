import Submission.FlatScale773
import Submission.PrimeCutReady773

/-! # The separated cut on the actual split-prime sequence

The input loss is indexed *after* passage to the subsequence.  It need not be
obtained by restricting a slow loss on the parent sequence.
-/

namespace Erdos773.PrimeCut
open Filter FlatScale

/-- The cut envelope, not the crossed-pair numerator `FlatScale.K`. -/
noncomputable abbrev canonicalGeom (s : ℕ → ℕ) (D : ℕ → ℝ) (k : ℕ) : ℝ :=
  geom (M (s k)) (P (s k)).card (D k)

set_option exponentiation.threshold 1024 in
/-- On every strictly increasing subsequence of the *same* favorable dyads,
`D` alone pays for a ready law, the hit denominator `2*D`, and `K ≤ M`. -/
theorem ready_canonical {s : ℕ → ℕ} (hs : StrictMono s) {D : ℕ → ℝ}
    (hD : Slow (N ∘ s) D) :
    Slow (N ∘ s) (canonicalGeom s D) ∧ Slow (N ∘ s) (fun k ↦ 2 * D k) ∧
      ∀ᶠ k in atTop, Ready (M (s k)) (P (s k)) (D k) ∧ canonicalGeom s D k ≤ (M (s k) : ℝ) := by
  have ht := hs.tendsto_atTop
  have hC : Slow (N ∘ s) (fun k ↦ ratio (M (s k)) (P (s k)).card) :=
    ⟨ht.eventually slow_pool_ratio.one_le, fun _ hε ↦ ht.eventually (slow_pool_ratio.bound hε)⟩
  obtain ⟨hK, hd, hr⟩ := ready_seq (P := P ∘ s) (tendsto_M.comp ht)
    (Eventually.of_forall fun k ↦ ⟨J_pos (s k), J_le_M (s k)⟩)
    (Eventually.of_forall fun k ↦ P_bounds (s k))
    (Eventually.of_forall fun k _ hp ↦
      ⟨(mem_P.mp hp).2.2.1, ((two_le_M (s k)).trans_lt (mem_P.mp hp).1).ne'⟩) hC hD
  refine ⟨hK, hd, ?_⟩
  filter_upwards [hr, hK.bound (by norm_num : (0:ℝ) < 1/1000)] with k hready hk
  exact ⟨hready, hk.trans_eq (M_eq_N_rpow (s k)).symm⟩

end Erdos773.PrimeCut
