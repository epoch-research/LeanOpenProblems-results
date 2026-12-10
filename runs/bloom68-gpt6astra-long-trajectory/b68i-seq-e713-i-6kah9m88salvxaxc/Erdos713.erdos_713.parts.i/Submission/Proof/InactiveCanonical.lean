import Submission.Proof.CoverageAssembly
import Submission.Proof.CoreBridgeEndpoint

/-! The canonical active graph is ALL original edges with robust fresh grids
in the original ambient graph at BOTH centres. This is a finite predicate on
actual maps; its witnesses are not assumptions about an unknown core. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace InactiveGrid
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- TOTAL budget 590, including both prescribed endpoints; all seven other
images avoid the SAME physical used set. -/
def EdgeGrids (G : SimpleGraph V) (b a : V) : Prop :=
  ∀ W : Finset V, a ∈ W → b ∈ W → W.card ≤ 590 →
    ∃ φ : SquareCore.grid3.Copy G, φ 0 = b ∧ φ 1 = a ∧
      ∀ i : Fin 9, i ≠ 0 → i ≠ 1 → φ i ∉ W

/-- Exact finite-map presentation: finitely many used sets and maps on the
original type, with physical injectivity and every required grid edge. -/
lemma edgeGrids_finite_iff (G : SimpleGraph V) (b a : V) :
    EdgeGrids G b a ↔
      ∀ W ∈ (univ : Finset V).powerset, a ∈ W → b ∈ W → W.card ≤ 590 →
        ∃ f ∈ (univ : Finset (Fin 9 → V)), Function.Injective f ∧
          (∀ i j, SquareCore.grid3.Adj i j → G.Adj (f i) (f j)) ∧
          f 0 = b ∧ f 1 = a ∧ ∀ i : Fin 9, i ≠ 0 → i ≠ 1 → f i ∉ W := by
  constructor
  · intro h W _ ha hb hW
    obtain ⟨φ,h0,h1,hfresh⟩ := h W ha hb hW
    exact ⟨φ,mem_univ _,φ.injective,fun _ _ h => φ.toHom.map_rel' h,h0,h1,hfresh⟩
  · intro h W ha hb hW
    obtain ⟨f,_,hi,he,h0,h1,hfresh⟩ := h W (mem_powerset.mpr (subset_univ _)) ha hb hW
    exact ⟨⟨⟨f,fun {_ _} h => he _ _ h⟩,hi⟩,h0,h1,hfresh⟩

/-- ALL grid-capable original edges. No degree floor, external B, packing,
or choice of a positive core is part of this definition. -/
def active (G : SimpleGraph V) : SimpleGraph V where
  Adj b a := G.Adj b a ∧ EdgeGrids G b a ∧ EdgeGrids G a b
  symm := ⟨by intro a b h; exact ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨by intro a h; exact G.irrefl h.1⟩

def inactive (G : SimpleGraph V) : SimpleGraph V := G \ active G

@[simp] lemma active_adj (G : SimpleGraph V) (b a : V) :
    (active G).Adj b a ↔ G.Adj b a ∧ EdgeGrids G b a ∧ EdgeGrids G a b := Iff.rfl

@[simp] lemma inactive_adj (G : SimpleGraph V) (b a : V) :
    (inactive G).Adj b a ↔ G.Adj b a ∧ ¬(active G).Adj b a := Iff.rfl

lemma active_le (G : SimpleGraph V) : active G ≤ G := fun _ _ h => h.1
lemma inactive_le (G : SimpleGraph V) : inactive G ≤ G := fun _ _ h => h.1

lemma active_grids (G : SimpleGraph V) : Coverage.Grids (active G) G :=
  fun _ _ h => h.2.1

lemma grids_mono {K H G : SimpleGraph V} (hHG : H ≤ G)
    (hg : Coverage.Grids K H) : Coverage.Grids K G := by
  intro b a hba W ha hb hW
  obtain ⟨φ,h0,h1,hfresh⟩ := hg b a hba W ha hb hW
  exact ⟨(SimpleGraph.Copy.ofLE H G hHG).comp φ,h0,h1,hfresh⟩

/-- Any actual subgraph with both-centre grids in G is contained in the
canonical graph. This is the direction used in the CoreBridge contradiction. -/
lemma le_active_of_grids {K G : SimpleGraph V} (hKG : K ≤ G)
    (hgrids : Coverage.Grids K G) : K ≤ active G := by
  intro b a hba
  exact ⟨hKG hba,hgrids b a hba,hgrids a b hba.symm⟩

lemma no_nonempty_grid_subgraph {K G : SimpleGraph V} (hKI : K ≤ inactive G)
    (hg : Coverage.Grids K K) : ¬∃ a b, K.Adj a b := by
  have hKG : K ≤ G := hKI.trans (inactive_le G)
  have hKT : K ≤ active G := le_active_of_grids hKG (grids_mono hKG hg)
  rintro ⟨a,b,hab⟩
  exact (hKI hab).2 (hKT hab)

lemma mass_pos_supported_edge {G : SimpleGraph V} (w : SquareWeight G) (hm : 0 < w.mass) :
    ∃ a b, (SquareCore.supportedGraph w).Adj a b := by
  obtain ⟨Q,hQ,hpos⟩ := (sum_pos_iff_of_nonneg (fun Q _ => w.nonneg Q)).mp hm
  obtain ⟨r,s,hs,rfl⟩ := mem_squares_iff.mp hQ
  refine ⟨r.1,r.2,?_⟩
  exact hpos.trans_le (w.incident_le_edgeLoad ((incident_key_iff hs _).mpr (Or.inl rfl)))

/-- Stronger than a grid in the ambient host: the terminal core's grids are
in the SAME current supported graph. No off-B assumption is used here. -/
lemma closed_core_grids_in_support {G B : SimpleGraph V} {w : SquareWeight G}
    {t : Sym2 V → ℝ} {k θ d R : ℝ} {a0 : Sym2 V → ℝ}
    (C : SquareCore.ClosedPhysicalCore G B w t k θ d R a0) :
    Coverage.Grids (SquareCore.supportedGraph (w.restrict C.mask))
      (SquareCore.supportedGraph (w.restrict C.mask)) := by
  intro b a hba W ha hb hW
  exact C.grids b a hba W hb ha (by simpa [SquareCore.forbiddenBudget] using hW)

/-- Only POSITIVITY and the uncoloured fresh-grid conclusion of the ACTUAL
fixed-input endpoint are consumed. Near-fullness relative to the incoming
weight, and equality of the internal frozen relation with external B, are
neither asserted nor needed. -/
lemma endpoint_impossible_on_inactive {G : SimpleGraph V} {v : SquareWeight (inactive G)}
    {D σ₀ k M ε : ℝ} {a0 : Sym2 V → ℝ} {T : Retune713.Schedule.{u} D σ₀ k}
    (E : CoreBridge.Endpoint (inactive G) v D σ₀ k M a0 T ε) : False := by
  let w := E.retuning.normalization.pack.restrict E.core.physical.mask
  have hKI : SquareCore.supportedGraph w ≤ inactive G :=
    (SquareCore.supportedGraph_le w).trans E.retuning.normalization.host_le
  have hg : Coverage.Grids (SquareCore.supportedGraph w) (SquareCore.supportedGraph w) :=
    closed_core_grids_in_support E.core.physical
  exact no_nonempty_grid_subgraph hKI hg (mass_pos_supported_edge w E.core.physical.positive)

/-- A paid inactive cut preserves ALL active physical edges. Their grid
witnesses continue to be in the unchanged ORIGINAL ambient G. -/
lemma active_le_delete {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (hC : C ⊆ (inactive G).edgeFinset) : active G ≤ G.deleteEdges C := by
  intro a b hab
  refine deleteEdges_adj.mpr ⟨(active_le G) hab,?_⟩
  intro he
  have hi : (inactive G).Adj a b := mem_edgeFinset.mp (hC he)
  exact hi.2 hab

lemma inactive_after_cut (G : SimpleGraph V) (C : Finset (Sym2 V)) :
    (G.deleteEdges C) \ active G = (inactive G).deleteEdges C := by
  ext a b
  simp only [sdiff_adj,deleteEdges_adj,inactive_adj]
  tauto

end
end InactiveGrid
