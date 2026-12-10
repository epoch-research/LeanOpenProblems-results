import Submission.LayerTests
import Submission.ChooseColors
import Submission.SupplyTail
import Submission.ColorRouter

/-! # Coloring all clustered reservoirs simultaneously -/

namespace Erdos184.Dense

variable {W K : Type*} [Fintype W] [Fintype K]

open scoped Classical in
theorem cluster_colors (A : SimpleGraph W) (cl : W → K) (supply : K → K → Finset (W × W))
    (n q : ℕ) (hq : 10 ^ 8 ≤ q) (_h1 : q ^ 100 ≤ n) (h2 : n ≤ 2 * q ^ 100)
    (hv : Fintype.card W ≤ n) (hk : Fintype.card K ≤ 2 * q ^ 4)
    (ap : ClusterApprox A cl (q ^ 96) (q ^ 30) (200 * n) (q ^ 50) supply) :
    ∃ c : W → Palette,
      (∀ v a, q ^ 88 ≤ (Finset.univ.filter (fun w => A.Adj v w ∧ cl w = cl v ∧ c w = a)).card) ∧
      (∀ i j b, 10 * ((supply i j).filter (fun z => (c z.1).1 = b ∧ c z.1 = c z.2)).card ≤ (supply i j).card) ∧
      (∀ i j b, (supply i j).card ≤ 8 * ((supply i j).filter (fun z =>
        (c z.1).1 = b ∧ (c z.2).1 = b ∧ (c z.1).2 ≠ (c z.2).2)).card) ∧
      ∀ k b, RobustRouter (router A (cell cl k) c b) ((cell cl k).filter (fun x => (c x).1 = b))
        (q ^ 10 + 2) (q ^ 58) (2 * (q ^ 62 + q ^ 42)) := by
  classical
  obtain ⟨rank,T,hT,hsize,hlay,hN,hP⟩ := prepare_tests A cl supply n q hq h2 hv ap
  have hqpos : 0 < q := (by decide : 0 < 10 ^ 8).trans_le hq
  obtain ⟨c,hc,hs,hd⟩ := choose_colors T supply n q hq h2 hk hT hsize (fun i j b e => by
    simpa only [Nat.cast_pow] using supply_tail A cl supply _ _ _ _ (pow_pos hqpos _) ap i j b e)
  refine ⟨c, ?_, hs, hd, ?_⟩
  · intro v a
    simpa only [colorIn, nb, cell, Finset.filter_filter, and_assoc, and_left_comm, and_comm]
      using hc _ (hN v) a
  · intro k b
    refine robustRouter_of_colored_layers A (cell cl k) c b _ _ _ (q ^ 88) rank ?_ ?_ ?_ ?_
    · intro r h
      obtain rfl := mem_cell.mp h
      exact ⟨(hlay r).bounded, (hlay r).near, fun _ _ _ => Nat.zero_le _⟩
    · intro v hv' i
      obtain rfl := mem_cell.mp hv'
      exact hc _ (hN v) _
    · intro r hr v hv' hRank i
      obtain rfl := mem_cell.mp hr
      exact hc _ (hP _ _ (mem_cell.mp hv') hRank) _
    · have h58 := Nat.pow_le_pow_right hqpos (by decide : 58 ≤ 62)
      have h42 := Nat.pow_le_pow_right hqpos (by decide : 42 ≤ 62)
      have h62 : 1 ≤ q ^ 62 := pow_pos hqpos _
      have h9 : 12 ≤ q := (by decide : 12 ≤ 10 ^ 8).trans hq
      have : 12 * q ^ 62 ≤ q ^ 88 := calc
        12 * q ^ 62 ≤ q * q ^ 62 := Nat.mul_le_mul_right _ h9
        _ = q ^ 63 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hqpos (by decide)
      omega

end Erdos184.Dense
