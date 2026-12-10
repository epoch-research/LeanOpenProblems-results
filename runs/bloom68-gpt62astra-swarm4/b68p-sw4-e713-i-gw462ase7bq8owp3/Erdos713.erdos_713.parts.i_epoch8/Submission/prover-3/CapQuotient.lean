import Submission.CapQuotientLift

/-!
# Spanning peeling of the quotient

`quotient_peeling` is the finite transfer: if the exact independent blowup is
`H`-free, deleting at most `(3 * |V(H)| + 99) * m` edges from the quotient on
`Fin m` makes it free of ordinary copies of both `cycleGraph 4` and `N`.
-/

namespace Cap713
open SimpleGraph Finset

/-- No edges between surviving, nonisolated vertices have been thrown away. -/
def RetainsOnSupport {V : Type*} (Y X : SimpleGraph V) : Prop :=
  ∀ ⦃a b⦄, a ∈ Y.support → b ∈ Y.support → X.Adj a b → Y.Adj a b

open scoped Classical in
/-- Peel by isolating a vertex of positive degree `< d`, never changing the vertex
type. Each step costs at most `d-1` edges and strictly shrinks the support. -/
theorem exists_spanning_active_core {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    ∃ Y : SimpleGraph V, Y ≤ G ∧ RetainsOnSupport Y G ∧ ActiveDegree Y d ∧
      G.edgeFinset.card ≤ Y.edgeFinset.card + (d-1) * Nat.card G.support := by
  classical
  simp only [edgeFinset_card, ← Nat.card_eq_fintype_card]
  generalize hn : Nat.card G.support = n
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases done : ActiveDegree G d
    · exact ⟨G, le_rfl, fun _ _ _ _ ha ↦ ha, done, Nat.le_add_right ..⟩
    have bad : ∃ v, 0 < G.degree v ∧ G.degree v < d := by
      simpa only [ActiveDegree, Classical.not_imp, not_forall, not_le, exists_prop] using done
    obtain ⟨v, hv, hlow⟩ := bad
    have hv' := (G.degree_pos_iff_mem_support v).mp hv
    let Z := G.deleteIncidenceSet v
    have smaller : Nat.card Z.support < n := by
      have hpos : 0 < Fintype.card G.support := Fintype.card_pos_iff.mpr ⟨⟨v, hv'⟩⟩
      have hdel := G.card_support_deleteIncidenceSet hv'
      rw [← Nat.card_eq_fintype_card, hn] at hpos
      simp only [← Nat.card_eq_fintype_card, hn] at hdel
      exact Nat.lt_of_le_pred hpos hdel
    obtain ⟨Y, hYZ, hret, hdeg, hedge⟩ := ih _ smaller Z rfl
    have avoid {a : V} (ha : a ∈ Y.support) : a ≠ v :=
      ((G.support_deleteIncidenceSet_subset v) (support_mono hYZ ha)).2
    refine ⟨Y, hYZ.trans (G.deleteIncidenceSet_le v), ?_, hdeg, ?_⟩
    · intro a b ha hb hab
      exact hret ha hb (deleteIncidenceSet_adj.mpr ⟨hab, avoid ha, avoid hb⟩)
    · have hstep : Nat.card Z.edgeSet = Nat.card G.edgeSet - G.degree v := by
        simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using
          G.card_edgeFinset_deleteIncidenceSet v
      calc
        Nat.card G.edgeSet ≤ Nat.card Z.edgeSet + (d-1) := by omega
        _ ≤ (Nat.card Y.edgeSet + (d-1) * Nat.card Z.support) + (d-1) :=
          Nat.add_le_add_right hedge _
        _ = Nat.card Y.edgeSet + (d-1) * (Nat.card Z.support + 1) := by
          rw [Nat.mul_succ, Nat.add_assoc]
        _ ≤ Nat.card Y.edgeSet + (d-1) * n :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ smaller) _

/-- On the active core the two ordinary obstructions are forbidden simultaneously. -/
theorem active_core_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hd : ActiveDegree G peelThreshold) (hf : H.Free (blow G)) :
    (cycleGraph 4).Free G ∧ N.Free G :=
  ⟨fun h ↦ hf (Lift.of_square G hd h), fun h ↦ hf (Lift.of_nonFano G hd h)⟩

open scoped Classical in
/-- Strong spanning version, retaining all edges between the surviving sites.
The estimate counts the actual deleted edges, not ordered incidences. -/
theorem quotient_peeling_core {m : ℕ} (X : SimpleGraph (Fin m)) (hf : H.Free (blow X)) :
    ∃ Y : SimpleGraph (Fin m), Y ≤ X ∧ RetainsOnSupport Y X ∧ ActiveDegree Y peelThreshold ∧
      (cycleGraph 4).Free Y ∧ N.Free Y ∧
      (X.edgeFinset \ Y.edgeFinset).card ≤ (peelThreshold - 1) * m := by
  classical
  obtain ⟨Y, hYX, hret, hd, he⟩ := exists_spanning_active_core X peelThreshold
  have hblow : blow Y ≤ blow X := fun _ _ h ↦ hYX h
  obtain ⟨hC, hN⟩ := active_core_free Y hd (fun h ↦ hf (h.mono_right hblow))
  refine ⟨Y, hYX, hret, hd, hC, hN, ?_⟩
  have hs : Nat.card X.support ≤ m := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective
      (Subtype.val : X.support → Fin m) Subtype.val_injective
  rw [card_sdiff_of_subset (edgeFinset_mono hYX)]
  exact (Nat.sub_le_iff_le_add'.mpr he).trans
    (Nat.mul_le_mul_left _ hs)

open scoped Classical in
/-- Any `m`-site quotient with `H`-free `t`-blowup has a spanning ordinary
`{C₄,N}`-free subgraph with linear edge loss, with an explicit constant. -/
theorem quotient_peeling {m : ℕ} (X : SimpleGraph (Fin m)) (hf : H.Free (blow X)) :
    ∃ Y : SimpleGraph (Fin m), Y ≤ X ∧ (cycleGraph 4).Free Y ∧ N.Free Y ∧
      X.edgeFinset.card ≤ Y.edgeFinset.card + (3 * Nat.card (Row ⊕ Col) + 99) * m := by
  classical
  obtain ⟨Y, hYX, _, _, hC, hN, he⟩ := quotient_peeling_core X hf
  refine ⟨Y, hYX, hC, hN, ?_⟩
  have hc : peelThreshold - 1 = 3 * Nat.card (Row ⊕ Col) + 99 := by
    unfold peelThreshold templateOrder
    omega
  rw [card_sdiff_of_subset (edgeFinset_mono hYX), hc] at he
  omega

end Cap713
