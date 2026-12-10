import Submission.Trident.OpenLayout
import Submission.Trident.OpenPairLimit
import Submission.Trident.OpenAlgebra
import Submission.Trident.OpenCountDescent

/-! Open-triple scarcity at the twenty-five-sheet peak. -/
namespace Trident.OpenTriple
open SimpleGraph Filter Fintype Finset Descent
open scoped Topology Classical

/-- For a capped fan, non-identical rooted join lists at the critical density are negligible.
Combined with `exists_design_quotient_of_open` this supplies the descent to one sheet. -/
theorem open_scarce {r b p : ℕ} (T : Fan r b p) (hc : T.Capped 25)
    (n D : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))) (hn : Tendsto n atTop atTop)
    (hdeg : ∀ i v, (G i).degree v ≤ D i)
    (h5 : Tendsto (fun i => (D i : ℝ) / Real.sqrt (n i)) atTop (𝓝 5))
    (hvol : Tendsto (fun i => (vol (G i) : ℝ) / ((n i : ℝ) * D i)) atTop (𝓝 1))
    (hex : Tendsto (fun i => (excess 25 (G i) : ℝ) / (n i : ℝ)^2) atTop (𝓝 0))
    (hf : ∀ i, T.graph.Free (G i)) :
    Tendsto (fun i => ((∑ l, openN (G i) 25 l : ℕ) : ℝ) / ((n i : ℝ) * (D i : ℝ)^3)) atTop (𝓝 0) := by
  obtain ⟨hB,hL⟩ := tendsto_badPairs_card_and_sum_badN n D G hn h5 hvol hex
  apply tendsto_raw_open_div_of_div_sqrt_five n D (fun i => (blocks (G i) 25).card)
    (fun i => (badPairs (G i) 25).card) _ _ (card (Fin p ⊕ T.Point)) 25 hn h5 hB hL
  · intro i; simpa only [Fintype.card_fin] using card_blocks_le (G i) 25 (D i) (hdeg i)
  · intro i; exact sum_openN_le_blocks_add_sum_badN (G i) 25 (D i) (hdeg i)
  · intro i
    simpa only [Fintype.card_fin] using cubic_bound T (G i) 25 (D i) (by decide) hc (hf i) (hdeg i)
/-- Direct input from degree refinement, with no conversion of square-root normalizations needed. -/
theorem open_scarce_refined {r b p : ℕ} (T : Fan r b p) (hc : T.Capped 25)
    {n D : ℕ → ℕ} {Gs H : ∀ i, SimpleGraph (Fin (n i))} (hn : Tendsto n atTop atTop)
    (refi : DegreeRefinement n 25 Gs H D) (hf : ∀ i,T.graph.Free (H i)) :
    Tendsto (fun i => ((∑ l, openN (H i) 25 l : ℕ) : ℝ) / ((n i : ℝ) * (D i : ℝ)^3)) atTop (𝓝 0) := by
  apply open_scarce T hc n D H hn refi.degree_le _ refi.vol_limit refi.excess_limit hf
  have h5 (m : ℕ) : peakDegree 25 m = 5 * Real.sqrt m := by
    change Real.sqrt ((25:ℝ)*m) = _
    rw [Real.sqrt_mul (by norm_num)]; norm_num
  have hl := refi.degree_scale.mul_const 5
  rw [one_mul] at hl
  apply hl.congr (fun i => ?_)
  rw [h5, mul_comm 5 (Real.sqrt _), ← div_div, div_mul_cancel₀ _ (by norm_num)]
end Trident.OpenTriple
