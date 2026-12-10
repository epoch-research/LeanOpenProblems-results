import Submission.Proof.ThresholdPhysical
import Submission.Proof.SingleWeakDefinitions
import Submission.Proof.InactiveGreedy
import Submission.Proof.CoverageAssembly
import Submission.Proof.NormalFormPeeling

/-!
# Same-carrier tools for the unconditional bounded normal form

The real-threshold peel is the actual finite current-degree algorithm. No
vertices are discarded. The inactive statistic is literally `InactiveGrid.L`;
the grid restriction changes only its active subgraph, never its ambient host.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset SimpleGraph
open scoped Classical
namespace F160Bridge.NormalForm
noncomputable section
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

omit [Fintype V] in
lemma free_mono {J G : SimpleGraph V} (hJG : J ≤ G)
    (hf : F160.graph.Free G) : F160.graph.Free J := by
  rintro ⟨f⟩
  exact hf ⟨(SimpleGraph.Copy.ofLE J G hJG).comp f⟩

lemma degree_cap_mono {J G : SimpleGraph V} (hJG : J ≤ G) {D : ℝ}
    (hd : ∀ x, (G.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V)) :
    ∀ x, (J.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V) := by
  intro x
  exact (Nat.cast_le.mpr (J.degree_le_of_le (v := x) hJG)).trans (hd x)

lemma offBMesocap_mono {J G : SimpleGraph V} (hJG : J ≤ G)
    {B : Set (Sym2 V)} {U U' : ℝ} (hU : U ≤ U')
    (hcap : SingleWeak.OffBMesocap G B U) : SingleWeak.OffBMesocap J B U' := by
  intro x y hxy hB
  exact (Nat.cast_le.mpr (WeakSector.codeg_mono G J hJG x y)).trans
    ((hcap x y hxy hB).trans hU)

omit [Fintype V] in
lemma grids_restrict {T' T H : SimpleGraph V} (hT : T' ≤ T)
    (hg : Coverage.Grids T H) : Coverage.Grids T' H := by
  intro b a hba
  exact hg b a (hT hba)

omit [Fintype V] in
/-- Restrict active edges to the peeled graph. Its inactive edges can only
come from the old inactive residual, even though the grids stay in the old host. -/
lemma difference_inter_le {J G T : SimpleGraph V} (hJG : J ≤ G) :
    J \ (T ⊓ J) ≤ G \ T := by
  intro x y hxy
  exact ⟨hJG hxy.1, fun ht => hxy.2 ⟨ht,hxy.1⟩⟩

/-- Monotonicity of the actual once-counted unordered physical-square statistic. -/
lemma inactive_L_mono {J G : SimpleGraph V} (hJG : J ≤ G) (B : SimpleGraph V) :
    InactiveGrid.L J B ≤ InactiveGrid.L G B :=
  card_le_card (InactiveGrid.allowedSquares_mono hJG B)

/-- The last ledger edge term is paid at a prehost square-root cutoff. -/
lemma remaining_edges_bill (G : SimpleGraph V) {D ζ : ℝ} (hζ : 0 < ζ)
    (hd : ∀ x, (G.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V))
    (hlarge : 18 * D / ζ ≤ Real.sqrt (Fintype.card V)) :
    18 * (G.edgeFinset.card : ℝ) ≤ ζ / 2 * (Fintype.card V : ℝ)^2 := by
  have hbase : 18 * D ≤ Real.sqrt (Fintype.card V) * ζ :=
    (div_le_iff₀ hζ).mp hlarge
  have hmul : 18 * D * ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) ≤
      ζ * (Fintype.card V : ℝ)^2 := by
    calc
      _ ≤ (Real.sqrt (Fintype.card V) * ζ) *
          ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = ζ * (Fintype.card V : ℝ) * (Real.sqrt (Fintype.card V))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have he := InitialThreshold.edges_le_degree_cap G hd
  nlinarith only [hmul,he]

end
end F160Bridge.NormalForm
