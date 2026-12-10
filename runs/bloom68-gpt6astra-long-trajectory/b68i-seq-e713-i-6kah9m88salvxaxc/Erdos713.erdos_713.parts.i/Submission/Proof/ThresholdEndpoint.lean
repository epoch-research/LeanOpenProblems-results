import Submission.Proof.ThresholdBands
import Submission.Proof.ThresholdSchedule
import Submission.Proof.PreclusterStar
import Submission.Proof.SingleWeakDefinitions

/-! Unconditional initial threshold/clustering normal form for the literal
F160.  D, ε, u*, every threshold, K, and all tail guards precede the host.
There is no density, light-count, packing, model, or prior cluster premise. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset SimpleGraph
open scoped Classical
namespace InitialThreshold
noncomputable section
universe u
attribute [local instance] Classical.propDecidable
attribute [local instance 2000] WeakSector.graphDecidable

lemma localNine_of_star {V : Type u} [Fintype V] (J B : SimpleGraph V)
    (h : StarRetune134.LocalDegreeCap J B) : SquareCore.LocalNine J B := by
  intro x y hxy
  have he : (J.neighborFinset x).filter (B.Adj y) =
      J.neighborFinset x ∩ B.neighborFinset y := by
    ext z
    simp
  rw [he]
  exact h x y hxy

/-- The requested finite existence theorem. Original order is used throughout,
including for graphs with isolates. K and N are uniform over all such hosts. -/
theorem initial_threshold_clustering (D ε uStar : ℝ)
    (hD : 0 < D) (hε : 0 < ε) (huStar : 0 < uStar) :
    ∃ K N : ℕ, 1 ≤ N ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        N ≤ Fintype.card V → F160.graph.Free G →
        (∀ x, (G.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V)) →
        ∃ J B : SimpleGraph V, J ≤ G ∧
          (G.edgeFinset.card : ℝ) - (J.edgeFinset.card : ℝ) ≤
            ε * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) ∧
          ActualContext.LocallyClustered J B ∧
          SquareCore.LocalNine J B ∧
          SingleWeak.OffBMesocap J (B.edgeFinset : Set (Sym2 V))
            (uStar * Real.sqrt (Fintype.card V)) ∧
          B.maxDegree ≤ K := by
  let m := bandCount D ε
  let t := thresholdSeq D ε uStar
  have hm : 0 < m := bandCount_pos D ε
  have ht : Antitone t := thresholdSeq_antitone hε huStar
  have htpos : ∀ i, 0 < t i := thresholdSeq_pos hε huStar
  let K := Retune713.K D (t m)
  obtain ⟨Ns,hNs⟩ := StarRetune134.paid_precluster_star_cleanup.{u}
    K D (ε/2) hD (by positivity)
  let N := max 1 (max Ns (allGuards D ε uStar m))
  refine ⟨K,N,le_max_left _ _,?_⟩
  intro V _ G hn hf hd
  have hNsle : Ns ≤ Fintype.card V :=
    (le_max_left Ns _).trans ((le_max_right 1 _).trans hn)
  have hguard : allGuards D ε uStar m ≤ Fintype.card V :=
    (le_max_right Ns _).trans ((le_max_right 1 _).trans hn)
  have hnpos : 0 < Fintype.card V :=
    lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hn)
  let : Nonempty V := Fintype.card_pos_iff.mp hnpos
  have hmax : (G.maxDegree : ℝ) ≤ D * Real.sqrt (Fintype.card V) := by
    obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
    rw [hx]
    exact hd x
  have hdegrees : ∀ i, i ≤ m → ∀ x,
      (Retune713.frozen G (t i)).degree x ≤ Retune713.K D (t i) := by
    intro i hi
    exact Retune713.frozen_degree G hf hD (htpos i) hd
      (allGuards_spec hguard hi)
  let A := Retune713.frozen G (t m)
  have hA : A.maxDegree ≤ K := A.maxDegree_le_of_forall_degree_le K (hdegrees m le_rfl)
  obtain ⟨C₀,hC₀,hcost₀,hJ₀G,_,hstar⟩ := hNs V G A hNsle hA hmax hf
  let J₀ := G.deleteEdges C₀
  have h9 : SquareCore.LocalNine J₀ A := localNine_of_star J₀ A hstar
  have hprice : rootPrice J₀ (Retune713.frozen G (t m)).edgeFinset ≤
      (m : ℝ) * (ε/4 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) := by
    have hE : (J₀.edgeFinset.card : ℝ) ≤ (G.edgeFinset.card : ℝ) :=
      Nat.cast_le.mpr (card_le_card (SimpleGraph.edgeFinset_mono hJ₀G))
    have hmD : 18 * D ≤ (m : ℝ) * ε := bandCount_budget hε
    have hmul := mul_le_mul_of_nonneg_right hmD
      (show 0 ≤ (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) by positivity)
    calc
      _ ≤ 9 * (J₀.edgeFinset.card : ℝ) := rootPrice_le_nine_edges J₀ A h9
      _ ≤ 9 * (D/2 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) :=
        mul_le_mul_of_nonneg_left (hE.trans (edges_le_degree_cap G hd)) (by norm_num)
      _ ≤ _ := by nlinarith only [hmul]
  obtain ⟨i,hi,hcheap⟩ := exists_cheap_band G J₀ t ht hm hprice
  have him : i ≤ m := Nat.le_of_lt (mem_range.mp hi)
  let B := Retune713.frozen G (t i)
  let P := frozenBand G (t i) (t (i+1))
  let C₁ := rootCut J₀ P
  let J₁ := J₀.deleteEdges C₁
  have hC₁ : C₁ ⊆ J₀.edgeFinset := rootCut_subset J₀ P
  have hcost₁ : (C₁.card : ℝ) ≤ ε/4 * (Fintype.card V : ℝ) *
      Real.sqrt (Fintype.card V) := (rootCut_cost J₀ P).trans hcheap
  have hcap : PathCap J₁ B (t (i+1) * Real.sqrt (Fintype.card V)) :=
    bandCut_pathCap hJ₀G (htpos (i+1)).le
  obtain ⟨C₂,hC₂,hcost₂,hcluster⟩ := paid_path_cleanup J₁ B
    (mul_nonneg (htpos (i+1)).le (Real.sqrt_nonneg _))
    (hdegrees i him) hcap
  have hcost₂' : (C₂.card : ℝ) ≤ ε/4 * (Fintype.card V : ℝ) *
      Real.sqrt (Fintype.card V) := by
    have hp := thresholdSeq_payment (D := D) hε huStar i
    have hp' := mul_le_mul_of_nonneg_right hp
      (show 0 ≤ (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) by positivity)
    apply hcost₂.trans
    change (Fintype.card V : ℝ) * (Retune713.K D (t i) : ℝ)^2 *
      (t (i+1) * Real.sqrt (Fintype.card V)) ≤ _
    change t (i+1) * (Retune713.K D (t i) : ℝ)^2 *
      ((Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) ≤ _ at hp'
    nlinarith only [hp']
  let J := J₁.deleteEdges C₂
  have hJJ₀ : J ≤ J₀ := (J₁.deleteEdges_le C₂).trans (J₀.deleteEdges_le C₁)
  have hJG : J ≤ G := hJJ₀.trans hJ₀G
  have hBA : B ≤ A := frozen_antitone G (ht him)
  refine ⟨J,B,hJG,?_,hcluster,localNine_mono hJJ₀ hBA h9,?_,?_⟩
  · have he₀ := edge_loss_of_cut G C₀ hC₀
    have he₁ := edge_loss_of_cut J₀ C₁ hC₁
    have he₂ := edge_loss_of_cut J₁ C₂ hC₂
    rw [F160.Upper.rpow_three_halves (Nat.cast_nonneg _)] at hcost₀
    change (G.edgeFinset.card : ℝ) - (J₀.edgeFinset.card : ℝ) = _ at he₀
    change (J₀.edgeFinset.card : ℝ) - (J₁.edgeFinset.card : ℝ) = _ at he₁
    change (J₁.edgeFinset.card : ℝ) - (J.edgeFinset.card : ℝ) = _ at he₂
    nlinarith only [he₀,he₁,he₂,hcost₀,hcost₁,hcost₂']
  · intro x z hne hoff
    have hc := (Retune713.off_frozen_codegree_real hJG (t i) x z hne hoff).le
    rw [Retune713.pairCodeg_eq] at hc
    apply hc.trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact ht (Nat.zero_le i)
  · apply B.maxDegree_le_of_forall_degree_le K
    intro x
    exact (B.degree_le_of_le (v := x) hBA).trans (hdegrees m le_rfl x)

/-- Physical-cut presentation, with exact conservation and preservation of every
original isolate. This is a consequence of the unconditional theorem above. -/
theorem initial_threshold_clustering_cut (D ε uStar : ℝ)
    (hD : 0 < D) (hε : 0 < ε) (huStar : 0 < uStar) :
    ∃ K N : ℕ, 1 ≤ N ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        N ≤ Fintype.card V → F160.graph.Free G →
        (∀ x, (G.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V)) →
        ∃ (C : Finset (Sym2 V)) (B : SimpleGraph V), C ⊆ G.edgeFinset ∧
          (C.card : ℝ) ≤ ε * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) ∧
          ActualContext.LocallyClustered (G.deleteEdges C) B ∧
          SquareCore.LocalNine (G.deleteEdges C) B ∧
          SingleWeak.OffBMesocap (G.deleteEdges C) (B.edgeFinset : Set (Sym2 V))
            (uStar * Real.sqrt (Fintype.card V)) ∧
          B.maxDegree ≤ K ∧
          (G.deleteEdges C).edgeFinset.card + C.card = G.edgeFinset.card ∧
          (∀ x, G.degree x = 0 → (G.deleteEdges C).degree x = 0) := by
  obtain ⟨K,N,hN,h⟩ := initial_threshold_clustering.{u} D ε uStar hD hε huStar
  refine ⟨K,N,hN,?_⟩
  intro V _ G hn hf hd
  obtain ⟨J,B,hJG,hpay,hcl,h9,hoff,hB⟩ := h V G hn hf hd
  let C := G.edgeFinset \ J.edgeFinset
  have hC : C ⊆ G.edgeFinset := sdiff_subset
  have hEq : G.deleteEdges C = J := by
    simpa only [C, coe_sdiff, coe_edgeFinset] using
      (SimpleGraph.deleteEdges_sdiff_eq_of_le hJG)
  refine ⟨C,B,hC,?_,?_,?_,?_,hB,?_,?_⟩
  · rw [← edge_loss_of_cut G C hC, hEq]
    exact hpay
  · simpa only [hEq] using hcl
  · simpa only [hEq] using h9
  · simpa only [hEq] using hoff
  · rw [G.edgeFinset_deleteEdges C]
    exact card_sdiff_add_card_eq_card hC
  · intro x hx
    have hdeg := (G.deleteEdges C).degree_le_of_le (v := x) (G.deleteEdges_le C)
    omega

end
end InitialThreshold
