import Submission.EG.Contracts
import Submission.EG.SingleLedger
import Submission.EG.Crude

/-! # Unconditional linear cleanup of a single expander -/
namespace EG
namespace Single

private theorem on_support {S : VSet} {E F : Edges} {U : Fin 3 → VSet} (onE : On S E)
    (hF : F ⊆ Arms.interiors E U) : On (Arms.support U) F := by
  intro x y he
  obtain ⟨i, hi, hiE⟩ := Finset.mem_biUnion.mp (hF he)
  obtain ⟨hE, hx, hy⟩ := Cores.mem_inside_mk.mp hiE
  have sub := Finset.subset_biUnion_of_mem U hi
  exact ⟨sub hx, sub hy, (onE hE).2.2⟩

/-- The crude bound of exponent `5/4` is linear in the original order:
`(68/100) * (5/4) = 17/20 ≤ 1`. -/
private theorem thin_price {n k : ℕ} (hn : 1 ≤ n) (hk : (k : ℝ) ≤ 3 * Reservoir.sizeCap n) :
    (k : ℝ)^(1+1/4 : ℝ) ≤ (3 : ℝ)^(1+1/4 : ℝ) * n := by
  have hp : (n : ℝ)^((68/100 : ℝ)*(1+1/4)) ≤ n := calc
    _ ≤ (n : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    _ = _ := Real.rpow_one _
  calc
    _ ≤ (3 * (n : ℝ)^(68/100 : ℝ))^(1+1/4 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hk (by norm_num)
    _ = (3 : ℝ)^(1+1/4 : ℝ) * (n : ℝ)^((68/100 : ℝ)*(1+1/4)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (Real.rpow_nonneg (Nat.cast_nonneg _) _), Real.rpow_mul (Nat.cast_nonneg n)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

end Single

/-- One absolute constant pays for an exact cycle/single-edge partition of
every graph with expansion at least the single-core threshold. -/
theorem single_cleanup : ∃ c ≥ (0 : ℝ), SingleBound c := by
  obtain ⟨N, alloc⟩ := Arms.three_allocated
  obtain ⟨c, hc, crude⟩ := crude_cover (1/4) (by norm_num)
  let K := 9 + c * (3 : ℝ)^(1+1/4 : ℝ)
  refine ⟨max ((N+1 : ℕ) : ℝ) K, (Nat.cast_nonneg _).trans (le_max_left ..), ?_⟩
  intro S E onE exp
  by_cases hn : N+1 ≤ S.card
  · obtain ⟨U, ⟨a⟩⟩ := alloc (by omega : N ≤ S.card) onE le_rfl exp
    obtain ⟨F, hF, lift⟩ := Single.finish_allocation a onE
    have paid := lift (crude (Arms.support U) F (Single.on_support onE hF))
    apply Scales.cover_mono paid
    calc
      _ ≤ 9*S.card + c * ((3 : ℝ)^(1+1/4 : ℝ) * S.card) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Single.thin_price (by omega : 1 ≤ S.card) a.support_size) hc)
      _ = K * S.card := by dsimp [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)
  · exact Scales.cover_mono (Scales.cover_single_edges onE) (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (by omega : S.card ≤ N+1)).trans (le_max_left ..)) (Nat.cast_nonneg _))

end EG
