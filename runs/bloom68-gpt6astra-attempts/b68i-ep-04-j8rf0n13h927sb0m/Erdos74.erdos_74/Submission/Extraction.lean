import Submission.Basic
import Submission.Branching
import Submission.Interface

/-!
# Extracting finite obstructions from the odd-cycle extension property

The argument in this file is independent of the proof of the extension theorem.
It minimizes the number of edges of a spanning graph which fails to map to the
odd cycle associated with its odd-walk scale. Such an edge-minimal graph has
short odd walks after every sufficiently small edge deletion. The branching
construction then supplies the bounded finite obstruction.
-/

namespace Erdos74Proof

open SimpleGraph

universe u

/-- The extension property needed for finite obstruction extraction. Only finite
vertex types in the universe of the desired obstruction theorem are required. -/
def ExtensionProperty : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V)
    (F : Finset (Sym2 V)), (F : Set (Sym2 V)) ⊆ G.edgeSet →
    ∀ (d q : ℕ), 0 < F.card → 2 ≤ d → Even d → Odd q →
      4 * F.card * d < q →
      ¬ ShortOdd G (100 * (F.card + 1) ^ 3 * d) →
      Nonempty ((G.deleteEdges (F : Set (Sym2 V))) →g cycleGraph q) →
      Nonempty (G →g cycleGraph (d + 1))

variable {V : Type u}

private theorem extraction_shortOdd_mono_bound {G : SimpleGraph V} {L K : ℕ}
    (hLK : L ≤ K) (h : ShortOdd G L) : ShortOdd G K := by
  obtain ⟨v, w, ho, hL⟩ := h
  exact ⟨v, w, ho, hL.trans hLK⟩

private theorem extraction_scale_mono {s t : ℕ} (h : s ≤ t) :
    scale s ≤ scale t :=
  Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left h 4)

private theorem extraction_le_scale (t : ℕ) : t ≤ scale t := by
  have hpow : t ≤ t ^ 4 := Nat.le_self_pow (by decide) t
  unfold scale
  omega

private theorem extraction_next_scale_le_shortBound {t : ℕ} (ht : 1 ≤ t) :
    scale (t + 1) ≤ shortBound t := by
  have hpow : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
  exact extraction_scale_mono (by omega)

private theorem extraction_shortBound_pos {t : ℕ} (ht : 1 ≤ t) :
    1 ≤ shortBound t := by
  have ht0 : 0 < t := by omega
  change 0 < 256 * (4 * t ^ 2) ^ 4
  positivity

private theorem extraction_extension_bound {k t : ℕ} (hk : k < t) :
    100 * (k + 1) ^ 3 * (2 * t) ≤ scale t := by
  have hkt : k + 1 ≤ t := by omega
  calc
    100 * (k + 1) ^ 3 * (2 * t) ≤ 100 * t ^ 3 * (2 * t) :=
      Nat.mul_le_mul_right (2 * t)
        (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hkt 3))
    _ = 200 * t ^ 4 := by ring
    _ ≤ scale t := by unfold scale; omega

/-- A level brackets the first short odd closed walk between consecutive scales. -/
private def ExtractionLevel (G : SimpleGraph V) (t : ℕ) : Prop :=
  1 ≤ t ∧ ¬ ShortOdd G (scale t) ∧ ShortOdd G (scale (t + 1))

private theorem extraction_exists_level (G : SimpleGraph V)
    (hnb : ¬ G.IsBipartite) (a : ℕ) (ha : 1 ≤ a)
    (hna : ¬ ShortOdd G (scale a)) :
    ∃ t, a ≤ t ∧ ExtractionLevel G t := by
  classical
  have hwalk : ∃ v, ∃ w : G.Walk v v, Odd w.length := by
    by_contra hn
    apply hnb
    apply two_colorable_iff_forall_loop_even.mpr
    intro v w
    exact Nat.not_odd_iff_even.mp (fun ho => hn ⟨v, w, ho⟩)
  obtain ⟨v, w, ho⟩ := hwalk
  have hex : ∃ n, ShortOdd G (scale (n + 1)) :=
    ⟨w.length, v, w, ho,
      (Nat.le_succ w.length).trans (extraction_le_scale (w.length + 1))⟩
  have hupper := Nat.find_spec hex
  have hat : a ≤ Nat.find hex := by
    by_contra h
    exact hna (extraction_shortOdd_mono_bound
      (extraction_scale_mono (by omega)) hupper)
  have ht : 1 ≤ Nat.find hex := ha.trans hat
  refine ⟨Nat.find hex, hat, ht, ?_, hupper⟩
  intro hshort
  apply Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  simpa only [Nat.sub_add_cancel ht] using hshort

private theorem extraction_bipartite_cycle_hom {G : SimpleGraph V}
    (hb : G.IsBipartite) {q : ℕ} (hq : 2 ≤ q) :
    Nonempty (G →g cycleGraph q) := by
  obtain ⟨c⟩ := hb
  let e : completeGraph (Fin 2) →g cycleGraph q :=
    { toFun := fun x => ⟨x.val, lt_of_lt_of_le x.isLt hq⟩
      map_rel' := by
        intro a b hab
        have hne : a ≠ b := hab
        fin_cases a <;> fin_cases b <;>
          simp_all [cycleGraph_adj', Fin.sub_val_of_le] }
  exact ⟨e.comp c⟩

/-- Badness is measured on spanning graphs, so edge deletion keeps the vertex type. -/
private def ExtractionBad (G : SimpleGraph V) (t : ℕ) : Prop :=
  ExtractionLevel G t ∧ ¬ Nonempty (G →g cycleGraph (2 * t + 1))

private theorem extraction_exists_minimal_bad (G : SimpleGraph V)
    (hbad : ∃ t, ExtractionBad G t) :
    ∃ J : SimpleGraph V, J ≤ G ∧ ∃ t, ExtractionBad J t ∧
      ∀ (B : SimpleGraph V) (s : ℕ), B ≤ J →
        B.edgeSet.ncard < J.edgeSet.ncard → ExtractionLevel B s →
        Nonempty (B →g cycleGraph (2 * s + 1)) := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ J : SimpleGraph V, J ≤ G ∧ J.edgeSet.ncard = n ∧ ∃ t, ExtractionBad J t
  have hex : ∃ n, P n := ⟨G.edgeSet.ncard, G, le_rfl, rfl, hbad⟩
  obtain ⟨J, hJG, hcard, t, hJ⟩ := Nat.find_spec hex
  refine ⟨J, hJG, t, hJ, ?_⟩
  intro B s hBJ hcardB hlevelB
  by_contra hnomap
  have hle := Nat.find_min' hex
    (show P B.edgeSet.ncard from
      ⟨B, hBJ.trans hJG, rfl, s, hlevelB, hnomap⟩)
  omega

/-- An edge-minimal bad graph has a short odd closed walk after every deletion
of fewer than its level number of edges. -/
private theorem extraction_minimal_bad_resilient [Fintype V]
    (hExt : ExtensionProperty.{u}) (J : SimpleGraph V) (t : ℕ)
    (hbad : ExtractionBad J t)
    (hmin : ∀ (B : SimpleGraph V) (s : ℕ), B ≤ J →
      B.edgeSet.ncard < J.edgeSet.ncard → ExtractionLevel B s →
      Nonempty (B →g cycleGraph (2 * s + 1))) :
    ∀ E : Finset (Sym2 V), E.card < t →
      ShortOdd (J.deleteEdges (E : Set (Sym2 V))) (shortBound t) := by
  classical
  obtain ⟨⟨ht, hshortJ, hupperJ⟩, hnomapJ⟩ := hbad
  intro E hE
  let F : Finset (Sym2 V) := E ∩ J.edgeFinset
  have hFfin : F ⊆ J.edgeFinset := Finset.inter_subset_right
  have hFsub : (F : Set (Sym2 V)) ⊆ J.edgeSet := by
    intro e he
    exact mem_edgeFinset.mp (hFfin he)
  have hFt : F.card < t :=
    (Finset.card_le_card (show F ⊆ E from Finset.inter_subset_left)).trans_lt hE
  have hdel : J.deleteEdges (E : Set (Sym2 V)) =
      J.deleteEdges (F : Set (Sym2 V)) := by
    rw [J.deleteEdges_eq_inter_edgeSet (E : Set (Sym2 V))]
    simp only [F, Finset.coe_inter, coe_edgeFinset]
  rw [hdel]
  by_contra hno
  have hk : 0 < F.card := by
    by_contra h
    have hFempty : F = ∅ := Finset.card_eq_zero.mp (by omega)
    have hu := extraction_shortOdd_mono_bound
      (extraction_next_scale_le_shortBound ht) hupperJ
    apply hno
    simpa only [hFempty, Finset.coe_empty, deleteEdges_empty] using hu
  let B : SimpleGraph V := J.deleteEdges (F : Set (Sym2 V))
  have hBJ : B ≤ J := J.deleteEdges_le _
  have hcardB : B.edgeSet.ncard < J.edgeSet.ncard := by
    have hc : B.edgeFinset.card < J.edgeFinset.card := by
      dsimp only [B]
      rw [edgeFinset_deleteEdges]
      exact Finset.card_lt_card (Finset.sdiff_ssubset hFfin (Finset.card_pos.mp hk))
    simpa only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using hc
  have hbase : 1 ≤ 4 * t ^ 2 := by
    have hpow : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
    omega
  have hlarge : ∃ s, 4 * t ^ 2 ≤ s ∧
      Nonempty (B →g cycleGraph (2 * s + 1)) := by
    by_cases hb : B.IsBipartite
    · exact ⟨4 * t ^ 2, le_rfl, extraction_bipartite_cycle_hom hb (by omega)⟩
    · obtain ⟨s, hs, hlevelB⟩ :=
        extraction_exists_level B hb (4 * t ^ 2) hbase hno
      exact ⟨s, hs, hmin B s hBJ hcardB hlevelB⟩
  obtain ⟨s, hs, hmapB⟩ := hlarge
  have hq : 4 * F.card * (2 * t) < 2 * s + 1 := by
    have hprod := Nat.mul_le_mul_right t hFt.le
    nlinarith
  have hshort : ¬ ShortOdd J (100 * (F.card + 1) ^ 3 * (2 * t)) := by
    intro h
    exact hshortJ (extraction_shortOdd_mono_bound (extraction_extension_bound hFt) h)
  exact hnomapJ (hExt V J F hFsub (2 * t) (2 * s + 1) hk (by omega)
    (even_two_mul t) (odd_two_mul_add_one s) hq hshort hmapB)

private theorem extraction_obstruction_of_resilience (G : SimpleGraph V)
    {t : ℕ} (ht : 1 ≤ t)
    (hres : ∀ E : Finset (Sym2 V), E.card < t →
      ShortOdd (G.deleteEdges (E : Set (Sym2 V))) (shortBound t)) :
    ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard ≤ obstructionBound t ∧
      ∀ E : Finset (Sym2 V), E.card < t →
        ¬ (A.deleteEdges (E : Set (Sym2 V))).coe.IsBipartite := by
  simpa only [obstructionBound] using
    finite_subgraph_of_shortOdd_resilience G (shortBound t) t
      (extraction_shortBound_pos ht) ht hres

/-- The odd-cycle extension property implies bounded finite obstructions to
3-colorability, with the concrete bound from `Submission.Basic`. -/
theorem finite_obstructions (hExt : ExtensionProperty.{u}) :
    HasFiniteObstructions.{u} obstructionBound := by
  classical
  intro V _ G hG
  by_cases hsmall : ShortOdd G (scale 1)
  · have hres : ∀ E : Finset (Sym2 V), E.card < 1 →
        ShortOdd (G.deleteEdges (E : Set (Sym2 V))) (shortBound 1) := by
      intro E hE
      have hEempty : E = ∅ := Finset.card_eq_zero.mp (by omega)
      simpa only [hEempty, Finset.coe_empty, deleteEdges_empty] using
        extraction_shortOdd_mono_bound
          (show scale 1 ≤ shortBound 1 by norm_num [scale, shortBound]) hsmall
    obtain ⟨A, hA, hbound, hdel⟩ :=
      extraction_obstruction_of_resilience G (by decide : 1 ≤ 1) hres
    exact ⟨1, le_rfl, A, hA, hbound, hdel⟩
  · have hnb : ¬ G.IsBipartite :=
      fun hb => hG (Colorable.mono (by decide : 2 ≤ 3) hb)
    obtain ⟨t, ht, hlevel⟩ := extraction_exists_level G hnb 1 le_rfl hsmall
    have hnomap : ¬ Nonempty (G →g cycleGraph (2 * t + 1)) := by
      rintro ⟨f⟩
      exact hG ⟨(cycleGraph.tricoloring (2 * t + 1) (by omega)).comp f⟩
    obtain ⟨J, hJG, s, hbad, hmin⟩ :=
      extraction_exists_minimal_bad G ⟨t, hlevel, hnomap⟩
    have hs : 1 ≤ s := hbad.1.1
    obtain ⟨A, hA, hbound, hdel⟩ := extraction_obstruction_of_resilience J hs
      (extraction_minimal_bad_resilient hExt J s hbad hmin)
    let A' : G.Subgraph :=
      { verts := A.verts
        Adj := A.Adj
        adj_sub := fun h => hJG (A.adj_sub h)
        edge_vert := A.edge_vert
        symm := A.symm }
    exact ⟨s, hs, A', hA, hbound, hdel⟩

end Erdos74Proof
