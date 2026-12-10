import Submission.EG.Heavy
import Submission.EG.SimFamily
import Submission.EG.Crude
import Submission.EG.One
import Submission.EG.UnionBudget
import Submission.EG.Scales

/-! # Conditional cleanup of a union of expanding cores -/

namespace EG

/-- Compress just the edges between heavy blocks, lift their small-support
partition, then apply the single-core bound on the surviving block interiors. -/
theorem union_cleanup_of (w : HasCompression) {a : ℝ} (ha : 0 ≤ a) (single : SingleBound a) :
    ∃ c ≥ (0 : ℝ), UnionBound c := by
  obtain ⟨N₀, geometry⟩ := Heavy.uniform_geometry
  obtain ⟨N₁, budgets⟩ := Filter.eventually_atTop.mp Union.eventually_parameters
  obtain ⟨q, hq, crude⟩ := crude_cover (5/1000) (by norm_num)
  let N := max N₀ N₁
  let K := 4*q + 50 + a
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨max K (N : ℝ), hK.trans (le_max_left ..), ?_⟩
  intro S E C onE cores allCores
  by_cases hn : N ≤ S.card
  · let F := Heavy.interblock E C (Heavy.threshold S.card)
    have geo := geometry S E C ((le_max_left N₀ N₁).trans hn) onE cores allCores
    have remF : F ⊆ Cores.remainder E C := Finset.subset_sdiff.mpr ⟨geo.sub, geo.free⟩
    obtain ⟨p⟩ := budgets S.card ((le_max_right N₀ N₁).trans hn) F.card C.card geo.card_F geo.core_count
    obtain ⟨T, J, _, onJ, _, order, lift⟩ := SimFamily.sparseIntercore w onE cores allCores remF
      le_rfl le_rfl p.pos p.pair p.proxy
    have price := mul_le_mul_of_nonneg_left (Union.crude_price p.order (order.trans p.ports)) hq
    obtain ⟨U, hu, survives, paid⟩ := lift _ (crude T J onJ)
    apply Scales.cover_mono (geo.combine hu survives paid single)
    calc
      _ ≤ q * (4 * S.card) + 50 * S.card + a * S.card := add_le_add (add_le_add price p.fee) le_rfl
      _ = K * S.card := by dsimp [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)
  · have small : (S.card : ℝ) ≤ N := Nat.cast_le.mpr (lt_of_not_ge hn).le
    exact Scales.cover_mono (Scales.cover_single_edges onE)
      (mul_le_mul_of_nonneg_right (small.trans (le_max_right ..)) (Nat.cast_nonneg _))

end EG
