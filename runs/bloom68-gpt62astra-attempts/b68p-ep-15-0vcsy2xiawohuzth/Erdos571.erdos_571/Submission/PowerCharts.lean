import Submission.PowerModel
import Submission.PowerChartData

/-! Excluding diagrams by chart dimension. The vertex labels and observations are
arbitrary: only injectivity of the edge inputs and the rule equations are used. -/

noncomputable section
namespace Erdos571.Power

open Finset CleanPowerCertificates

namespace Charts.Chart

variable {K L : Type} {r a d k : ℕ} (j : Chart K r a d k)

/-- Omitting a full block saves `a * (k * (a+d))` coordinates, paying for
all the nonroot vertices. The excess over the coefficient budget is `r*(a+d)+1`. -/
theorem dimension [Fintype K] [DecidableEq K] (hk : r * (a+d) + 1 < k) :
    Fintype.card j.Param < Fintype.card (Fin k ⊕ Coeff K a d k) := by
  have hc := Fintype.card_congr (Equiv.optionSubtypeNe j.node)
  rw [Fintype.card_option] at hc
  simp only [Param, Vert, Pos, Coeff, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  rw [← hc]
  calc
    _ = (r * (a+d) + 1) + (Fintype.card {μ : K // μ ≠ j.node} + 1) * (a * (k * (a+d))) := by ring
    _ < _ := Nat.add_lt_add_right hk _

/-- Actual parameters: keep all the vertex coordinates and just the free coefficients. -/
def point (A : Vert r a k → Vec a d L) (c : Coeff K a d k → L) (v : L) : j.Param → L :=
  Sum.elim (fun (t, s) => A t s)
    (Sum.elim (fun (μ, i, q) => c (μ.val, i, q)) (fun _ => v))

variable [Field K] [Fintype K] [DecidableEq K] [Field L] [Algebra K L]

/-- At a separating node the equations on the edges uniquely determine the omitted
block. The same inverse denominator works simultaneously for every head coordinate. -/
theorem covers (A : Vert r a k → Vec a d L) (c : Coeff K a d k → L) (z : Fin k → L)
    (ht : Function.Injective (edgeNode A j.left j.right j.node))
    (hf : ∀ e i, A (j.right e) (.inl i) =
      rule k c (A (j.left e)) (fun w => A (j.right e) (.inr w)) i)
    (hz : ∀ i, A (j.obs i) j.coord = z i) :
    ∃ u : j.Param → L, (fun b => MvPolynomial.aeval u (j.polys b)) = Sum.elim z c := by
  let t := edgeNode A j.left j.right j.node
  let u := j.point A c (∏ e, den t e)⁻¹
  have hval (i : Fin a) (e : EIdx a d k) :
      (blockPoly (fun q => c (j.node, i, q))).eval (t e) = j.residual u i e := by
    rw [blockPoly_eval, residual, eq_sub_iff_add_eq]
    change _ = A (j.right e) (.inl i)
    rw [hf]
    exact (Fintype.sum_eq_add_sum_subtype_ne
      (fun μ : K => blockVal (fun q => c (μ, i, q)) (edgeNode A j.left j.right μ e)) j.node).symm
  have hrec (i : Fin a) : blockPoly (fun q => c (j.node, i, q)) = j.interpolant u i := by
    apply block_recovery t (j.residual u i) ht
    · simpa only [EIdx, Fintype.card_prod, Fintype.card_fin] using
        blockPoly_degree (fun q => c (j.node, i, q))
    · exact hval i
  refine ⟨u, funext fun b => ?_⟩
  rw [j.specialize]
  rcases b with s | ⟨μ, i, q⟩
  · exact hz s
  · by_cases hh : μ = j.node
    · subst μ
      simp [output, ← hrec i, blockPoly_coeff]
    · simp only [output, Sum.elim_inr, dif_neg hh]
      rfl

end Charts.Chart

open Charts

/-- Over every sufficiently large finite extension one rule excludes every
large coordinate grid, uniformly over edge labels and observations. -/
theorem noGrid_exists (r a d k p : ℕ) [Fact p.Prime] (hk : r*(a+d)+1 < k)
    (hp : (k*(a+d))^2*(a+2*d) < p) :
    ∃ D : ℕ, ∀ (L : Type) [Field L] [Fintype L] [Algebra (ZMod p) L],
      D < Fintype.card L → ∃ f : Rule a d L, NoGrid r k D f := by
  classical
  have hcard : (Fintype.card (EIdx a d k))^2 * Fintype.card (Pos a d ⊕ Fin d) <
      Fintype.card (ZMod p) := by
    simpa only [EIdx, Pos, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, ZMod.card,
      two_mul, Nat.add_assoc] using hp
  obtain ⟨D, hD⟩ := finite_chart_obstruction (K := ZMod p)
    (fun j : Chart (ZMod p) r a d k => j.Param) (fun j => j.dimension hk) (fun j => j.polys)
  refine ⟨D, ?_⟩
  intro L _ _ _ hL
  obtain ⟨c, hgood⟩ := hD (L := L) hL
  refine ⟨rule k c, ?_⟩
  intro S hS
  obtain ⟨z, hmem, hz, hout⟩ := hgood S hS
  refine ⟨z, hmem, hz, ?_⟩
  intro A l h obs s hin hf hobs
  have hi : Function.Injective (edgeInput A l h) :=
    (Equiv.sumArrowEquivProdArrow (Pos a d) (Fin d) L).symm.injective.comp hin
  obtain ⟨μ, hμ⟩ := exists_projection (edgeInput A l h) hi hcard
  let j : Chart (ZMod p) r a d k := ⟨l, h, obs, s, μ⟩
  obtain ⟨u, hu⟩ := j.covers A c z hμ hf hobs
  exact hout j u hu

end Erdos571.Power
