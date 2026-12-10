import Submission.Proof.ModelPadding

/-! Actual R98 Fin models, with the padded quotient of the very same R109 Y.
All original vertices are retained. No model hypothesis is used. -/
open Finset
open scoped BigOperators
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Finite713
variable {U V : Type*}

/-- Relabeling a base relabels every full clone block. -/
def blowupIso {A : SimpleGraph U} {B : SimpleGraph V} (e : A ≃g B) (k : ℕ) :
    blowup A k ≃g blowup B k where
  toEquiv := e.toEquiv.prodCongr (Equiv.refl (Fin k))
  map_rel_iff' := by
    rintro ⟨u,i⟩ ⟨v,j⟩
    exact e.map_rel_iff


/-- Isolate padding contributes no edges. -/
theorem edgecard_sum_bot [Fintype U] [Fintype V] (A : SimpleGraph U) :
    (A ⊕g (⊥ : SimpleGraph V)).edgeFinset.card = A.edgeFinset.card := by
  have h := Fintype.card_congr (SimpleGraph.edgeSetSumEquiv (G := A) (H := (⊥ : SimpleGraph V)))
  simpa only [Fintype.card_sum, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.edgeFinset_bot, card_empty, add_zero] using h


/-- Every source-free host gives a source-free actual blow-up, by ordinary
injective copies through the proved isomorphism and spanning subgraph. -/
theorem SpanningThreeModel.free_blowup {S : Type*} (F : SimpleGraph S)
    {G : SimpleGraph V} {B : SimpleGraph U} (M : SpanningThreeModel G B)
    (hfree : F.Free G) : F.Free (blowup B 3) := by
  rintro ⟨e⟩
  exact hfree ⟨(SimpleGraph.Copy.ofLE M.graph G M.le_host).comp (M.iso.toCopy.comp e)⟩

end Finite713

namespace TripleCore.GraphRepair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J : SimpleGraph V)

/-- Exactly nine edges per quotient edge, even at nondivisible orders.
The residual original isolates have no contribution. -/
theorem repair_edgecard {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3) :
    (repair J P hdis).edgeFinset.card = 9 * (quotient J P).edgeFinset.card := by
  rw [← (repairIsoWithRemainder J hdis hthree).card_edgeFinset_eq,
    Finite713.edgecard_sum_bot, Finite713.blowup_edgecard]
  simp only [show (3 : ℕ)^2 = 9 by decide, SimpleGraph.edgeFinset_card,
    ← Nat.card_eq_fintype_card]


/-- Same-output padding for every order, with exact remainder and preserved Xi. -/
theorem exists_padded_quotient {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3) :
    ∃ P' : Finset (Finset V), ∃ hdis' : (P' : Set (Finset V)).PairwiseDisjoint id,
      P ⊆ P' ∧ (∀ T ∈ P', T.card = 3) ∧
      P'.card = Fintype.card V / 3 ∧ (uncovered P').card = Fintype.card V % 3 ∧
      repair (repair J P hdis) P' hdis' = repair J P hdis ∧
      Xi (quotient (repair J P hdis) P') = Xi (quotient (repair J P hdis) P) ∧
      Nonempty ((Finite713.blowup (quotient (repair J P hdis) P') 3 ⊕g
        (⊥ : SimpleGraph {x // x ∈ uncovered P'})) ≃g repair J P hdis) ∧
      (repair J P hdis).edgeFinset.card = 9 * (quotient (repair J P hdis) P').edgeFinset.card := by
  obtain ⟨P', hs, hd, ht, hr⟩ := pad_packets hdis hthree
  have he : repair (repair J P hdis) P' hd = repair J P hdis :=
    padded_repair_eq J hdis hd hs
  have hn := original_vertex_count hd ht
  refine ⟨P',hd,hs,ht,by omega,padding_remainder hd ht hr,he,
    Xi_padded_quotient J hdis hd hs ht,?_,?_⟩
  · have hi := repairIsoWithRemainder (repair J P hdis) hd ht
    rw [he] at hi
    exact ⟨hi⟩
  · have hi := repairIsoWithRemainder (repair J P hdis) hd ht
    rw [he] at hi
    have hh := hi.card_edgeFinset_eq
    rw [Finite713.edgecard_sum_bot, Finite713.blowup_edgecard] at hh
    simp only [show (3 : ℕ)^2 = 9 by decide, SimpleGraph.edgeFinset_card,
      ← Nat.card_eq_fintype_card] at hh ⊢
    convert! hh.symm using 1



/-- Traceable finite conversion: the model graph is literally the selected-core
repair; its Fin base is isomorphic to the quotient on ALL padded triples. -/
structure PaddedFinModel (P : Finset (Finset V))
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) where
  packets : Finset (Finset V)
  contains_selected : P ⊆ packets
  disjoint : (packets : Set (Finset V)).PairwiseDisjoint id
  three : ∀ T ∈ packets, T.card = 3
  cover : uncovered packets = ∅
  packet_card : packets.card = Fintype.card V / 3
  base : SimpleGraph (Fin (Fintype.card V / 3))
  model : Finite713.SpanningThreeModel J base
  graph_eq : model.graph = repair J P hdis
  quotientIso : base ≃g quotient model.graph packets
  xi_eq : BoundaryCriterionDepFanoWeakPair.Xi base = Xi (quotient model.graph P)


/-- The conversion is proved, not postulated. Divisibility is the sole reason
that the Fin model has no extra remainder type. The empty order is valid. -/
theorem exists_padded_fin_model {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3)
    (hdiv : 3 ∣ Fintype.card V) : Nonempty (PaddedFinModel J P hdis) := by
  obtain ⟨P',hs,hd,ht,hr⟩ := pad_packets hdis hthree
  obtain ⟨hc,hn⟩ := padded_card_exact hd ht hr hdiv
  let Y := repair J P hdis
  have he : repair Y P' hd = Y := padded_repair_eq J hdis hd hs
  let e : Fin (Fintype.card V / 3) ≃ {T // T ∈ P'} :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hn)).symm
  let B := (quotient Y P').comap e
  let iB : B ≃g quotient Y P' := SimpleGraph.Iso.comap e (quotient Y P')
  let iY : Finite713.blowup (quotient Y P') 3 ≃g Y := by
    simpa only [he] using repairIso Y hd ht hc
  let M : Finite713.SpanningThreeModel J B :=
    ⟨Y, repair_le P hdis, (Finite713.blowupIso iB 3).trans iY⟩
  refine ⟨⟨P',hs,hd,ht,hc,hn,B,M,rfl,iB,?_⟩⟩
  rw [← Xi_eq_original B, Xi_iso iB]
  have hx := Xi_padded_quotient J hdis hd hs ht
  simp only [Xi_eq_original] at hx ⊢
  dsimp only [M, Y]
  convert! hx using 1

end TripleCore.GraphRepair

namespace TripleCore.Actual
open ActualContext GraphRepair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V)

/-- Strengthened R109 endpoint: the bound is now on the exact Fin(n/3) base,
and the complete trace back to the SAME actual core repair is retained. -/
theorem full_repair_padded_fin (h : LocallyClustered J H) {R : ℕ} (hR : 3 ≤ R)
    (hr : RankBound J H R) {μ : ℝ} (hμ : 0 < μ) (hdiv : 3 ∣ Fintype.card V) :
    ∃ P : Finset (Finset V), ∃ hdis : (P : Set (Finset V)).PairwiseDisjoint id,
      (∀ T ∈ P, T.card = 3 ∧ (∃ C ∈ contexts J H, T ⊆ C) ∧ H.IsClique (T : Set V)) ∧
      covered P ⊆ goodVertices (contexts J H) (weights J H) R μ ∧
      ∃ M : PaddedFinModel J P hdis,
        M.model.graph.edgeFinset.card = 9 * M.base.edgeFinset.card ∧
        (J.edgeFinset.card : ℝ) - M.model.graph.edgeFinset.card ≤
          repairModulus R * (degreeVariance J μ + (N3 J H : ℝ) + (P3 J H : ℝ)) / μ ∧
        (BoundaryCriterionDepFanoWeakPair.Xi M.base : ℝ) ≤
          (4 * (lightCount J H : ℝ) + R * (P3 J H : ℝ)) / 81 := by
  obtain ⟨P,hd,hp,hg,_,_,_,_,hl,hx⟩ := full_repair_and_quotient J H h hR hr hμ
  obtain ⟨M⟩ := exists_padded_fin_model J hd (fun T hT => (hp T hT).1) hdiv
  refine ⟨P,hd,hp,hg,M,M.model.edgecard,?_,?_⟩
  · simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hl ⊢
    simpa only [M.graph_eq] using hl
  · rw [M.xi_eq]
    simp only [Xi_eq_original] at hx ⊢
    simpa only [M.graph_eq] using hx

/-- Convenient actual-model projection of the traceable theorem. -/
theorem exists_fin_model (h : LocallyClustered J H) {R : ℕ} (hR : 3 ≤ R)
    (hr : RankBound J H R) {μ : ℝ} (hμ : 0 < μ) (hdiv : 3 ∣ Fintype.card V) :
    ∃ (B : SimpleGraph (Fin (Fintype.card V / 3))) (M : Finite713.SpanningThreeModel J B),
      (J.edgeFinset.card : ℝ) - M.graph.edgeFinset.card ≤
        repairModulus R * (degreeVariance J μ + (N3 J H : ℝ) + (P3 J H : ℝ)) / μ ∧
      (BoundaryCriterionDepFanoWeakPair.Xi B : ℝ) ≤
        (4 * (lightCount J H : ℝ) + R * (P3 J H : ℝ)) / 81 := by
  obtain ⟨_,_,_,_,M,_,hl,hx⟩ := full_repair_padded_fin J H h hR hr hμ hdiv
  exact ⟨M.base,M.model,hl,hx⟩

end TripleCore.Actual
