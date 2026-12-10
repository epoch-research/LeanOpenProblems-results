import Submission.WireFinite
import Submission.WireEndgame
import Submission.Research.WireFrameAbundance

/-! # Exclusion of sharp pair-free hosts at the off-dyadic orders

Use one tolerance for the finite copy rule and the abundant trim. All counts
are for the same oriented relation on the original vertices of the host.
-/

namespace Erdos713.WireOff

open Filter SimpleGraph WireEndgame WireNearTrim
open scoped Classical

/-- Both APIs count all ordered pairs, including isolated diagonals. -/
private theorem missingPairs_eq {P : Type*} [Fintype P] (J : P → P → Prop) :
    WT.Plane.missingPairs J = (Trim.missingPairs J).card := by
  classical
  simp only [WT.Plane.missingPairs, Nat.card_eq_fintype_card, Fintype.card_subtype, Trim.missingPairs]

/-- A sufficiently accurate trim with the absolute frame fraction forces an
ordinary copy of the fixed wire graph in the host. -/
theorem copies : ∃ δ > (0 : ℝ), ∃ M : ℕ, ∀ q ≥ M, ∀ (G : SimpleGraph (Fin (q^2)))
    (J : Fin (q^2) → Fin (q^2) → Prop), IsNearTrim G q δ J →
    q^8 ≤ 2^61 * Nat.card (WT.Frame J) → Nonempty (WireGraph.H.Copy G) := by
  obtain ⟨δ, hδ, M, force⟩ := WireFinite.force_copy (c := 1 / (2 : ℝ)^61) (by positivity)
  refine ⟨δ, hδ, M, ?_⟩
  intro q hq G J hJ hF
  apply force hq hJ.plane G hJ.sub (Fintype.card_fin _)
  · have hf : (q : ℝ)^8 ≤ (2 : ℝ)^61 * (Nat.card (WT.Frame J) : ℝ) := by exact_mod_cast hF
    rw [IsNearTrim.plane_I, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    simpa only [mul_comm] using hf
  · simp only [IsNearTrim.plane_I, missingPairs_eq]
    exact hJ.missing

/-- Uniform finite forcing: eventually on the off sequence, any `C₄`-free
host above the given density threshold contains `H`. -/
theorem finite_forcing : ∃ η > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
    ∀ G : SimpleGraph (Fin ((off j)^2)), (cycleGraph 4).Free G →
    (1 - η) * (off j : ℝ)^3 ≤ 2 * (G.edgeFinset.card : ℝ) → Nonempty (WireGraph.H.Copy G) := by
  obtain ⟨δ, hδ, M, hcopy⟩ := copies
  obtain ⟨η, hη, N, hab⟩ := exists_abundant_trim hδ
  refine ⟨η, hη, ?_⟩
  filter_upwards [off_tendsto.eventually_ge_atTop M, off_tendsto.eventually_ge_atTop N] with j hjM hjN
  intro G hC he
  obtain ⟨J, hJ, hF⟩ := hab (j + 200) (off j) rfl hjN G hC he
  exact hcopy (off j) hjM G J hJ hF

/-- The normalized counts of pair-free hosts cannot converge to one along `off`. -/
theorem noSharp : ¬ WireEndgame.SharpSequence WireEndgame.off := by
  rintro ⟨G, hfree, ht⟩
  obtain ⟨η, hη, hcopy⟩ := finite_forcing
  have hd := ht.eventually_const_lt (show 1 - η < (1 : ℝ) by linarith)
  obtain ⟨j, hj, hjd⟩ := (hcopy.and hd).exists
  have hq : 0 < off j := by unfold off; positivity
  have hq3 : 0 < (off j : ℝ)^3 := by positivity
  exact (hfree j).2 (hj (G j) (hfree j).1 ((le_div_iff₀ hq3).mp hjd.le))

end Erdos713.WireOff
