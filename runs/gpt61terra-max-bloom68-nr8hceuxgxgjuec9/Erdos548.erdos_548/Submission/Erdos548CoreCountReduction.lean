import Submission.Erdos548CoreEquivalence
import Submission.Erdos548StationaryReduction

/-!
A conditional reduction from the unrestricted Erdős--Sós statement to a
core-restricted, unweighted leaf-count inequality.  The principle is explicitly
an unproved proposition, not an axiom.  The analogous unrestricted statement
is false even for connected K_k-free hosts at the source threshold (see
Erdos548AllLeafCountStep.md); the sparse-core hypothesis is essential here.
-/

open SimpleGraph Erdos548Analysis Erdos548CriticalCore Erdos548SparseCore
open Erdos548CoreEquivalence Erdos548LeafExtension
open scoped Classical

namespace Erdos548CoreCountReduction

/-- A speculative core-only count step.  On a trimmed critical core of
    surplus σ=2|F|-j|W|, some leaf should satisfy
       |W| · #T-copies ≥ σ · #(T-leaf)-copies.
    This definition does not assert the principle. -/
noncomputable def CoreLeafCountPrinciple : Prop := by
  classical
  exact ∀ (n j : ℕ), 1 ≤ j → ∀ {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Fintype.card V = j + 2 → T.IsTree →
    ∀ (W : Finset (Fin n)) (F : Finset (Sym2 (Fin n))),
      F ⊆ induced G.edgeFinset Sym2.toFinset W →
      j * W.card < 2 * F.card → 2 * F.card ≤ j * W.card + 2 →
      (∀ S : Finset (Fin n), S ⊆ W → S ≠ W →
        2 * (induced F Sym2.toFinset S).card ≤ j * S.card) →
      ∃ leaf : V, T.degree leaf = 1 ∧
        let H := (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).induce
          (W : Set (Fin n))
        (2 * F.card - j * W.card) * Fintype.card ((withoutVertex T leaf).Copy H) ≤
          W.card * Fintype.card (T.Copy H)

/-- Induction on the tree size: pass to a selected minimal positive core,
    embed the leaf-deleted tree by the induction hypothesis, and use the
    hypothesized positive-surplus count step. -/
theorem core_count_principle_implies_tree_containment
    (hp : CoreLeafCountPrinciple) (k : ℕ) :
    ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (T : SimpleGraph V) [DecidableRel T.Adj]
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Fintype.card V = k + 1 → k + 1 ≤ n → T.IsTree →
      (k - 1) * n < 2 * G.edgeFinset.card → T.IsContained G := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n V instV instEq T instT G instG hcard hkn htree hdense
    classical
    by_cases hk0 : k = 0
    · subst k
      let e : V ≃ Fin 1 := (Fintype.equivFin V).trans (finCongr (by simpa using hcard))
      let Tfin : SimpleGraph (Fin 1) := T.comap e.symm
      have hi : T ≃g Tfin := (SimpleGraph.Iso.comap e.symm T).symm
      exact hi.isContained.trans (singleton_always_contained n (by omega) G Tfin)
    by_cases hk1 : k = 1
    · subst k
      let e : V ≃ Fin 2 := (Fintype.equivFin V).trans (finCongr (by simpa using hcard))
      let Tfin : SimpleGraph (Fin 2) := T.comap e.symm
      have hi : T ≃g Tfin := (SimpleGraph.Iso.comap e.symm T).symm
      have hpos : 0 < G.edgeSet.ncard := by
        rw [← Set.fintypeCard_eq_ncard, ← edgeFinset_card]
        omega
      exact hi.isContained.trans (edge_contains_any_two_vertex_graph n G hpos Tfin)
    have hk2 : 2 ≤ k := by omega
    by_contra hfree
    obtain ⟨W, F, hne, hF, hpos, htop, hsmall, hinc, hfreeCore⟩ :=
      trimmed_counterexample_core G T (k - 1) (by simpa using hdense) hfree
    have hWsize : k + 1 ≤ W.card := by
      have hh := trimmed_core_order_large G W F (k - 1) hF hpos
      omega
    obtain ⟨leaf, hleaf, hstep⟩ := hp n (k - 1) (by omega) T G (by omega) htree
      W F hF hpos htop hsmall
    let V' := {v : V // v ≠ leaf}
    let T' : SimpleGraph V' := withoutVertex T leaf
    have hT' : T'.IsTree := by
      change (T.induce {leaf}ᶜ).IsTree
      exact ⟨htree.connected.induce_compl_singleton_of_degree_eq_one hleaf,
        htree.isAcyclic.induce _⟩
    have hcard' : Fintype.card V' = (k - 1) + 1 := by
      dsimp [V']
      rw [Fintype.card_subtype_compl (fun x : V => x = leaf), Fintype.card_subtype_eq]
      omega
    let H := (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).induce (W : Set (Fin n))
    have hedge : H.edgeSet.ncard = F.card := selected_core_edge_count G W F hF
    let e : ↥(W : Set (Fin n)) ≃ Fin W.card :=
      Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset])
    let Hfin : SimpleGraph (Fin W.card) := H.map e
    have hiso : H ≃g Hfin := Iso.map e H
    have hedgeFin : Hfin.edgeSet.ncard = F.card := by
      have h := Fintype.card_congr hiso.mapEdgeSet
      simp only [Set.fintypeCard_eq_ncard] at h
      exact h.symm.trans hedge
    have hedgeFin' : Hfin.edgeFinset.card = F.card := by
      rw [edgeFinset_card, Set.fintypeCard_eq_ncard, hedgeFin]
    have hsmallDense : ((k - 1) - 1) * W.card < 2 * Hfin.edgeFinset.card := by
      rw [hedgeFin']
      exact (Nat.mul_le_mul_right W.card (Nat.sub_le (k - 1) 1)).trans_lt hpos
    have hsmallFin : T'.IsContained Hfin :=
      ih (k - 1) (by omega) W.card T' Hfin hcard' (by omega) hT' hsmallDense
    have hsmallH : T'.IsContained H := (isContained_congr_right hiso).mpr hsmallFin
    have hcount : 0 < Fintype.card (T'.Copy H) := Fintype.card_pos_iff.mpr hsmallH
    have hsurplus : 0 < 2 * F.card - (k - 1) * W.card := by omega
    have hpositive : 0 < W.card * Fintype.card (T.Copy H) := by
      exact (Nat.mul_pos hsurplus hcount).trans_le hstep
    have hfull : 0 < Fintype.card (T.Copy H) := Nat.pos_of_mul_pos_left hpositive
    exact hfreeCore (Fintype.card_pos_iff.mp hfull)

/-- This is conditional: the core leaf-count principle remains unproved. -/
theorem core_count_principle_implies_original (hp : CoreLeafCountPrinciple) :
    FormalStatement := by
  apply (formal_iff_strict).mpr
  intro n k hkn G hG T hT
  classical
  by_cases hk0 : k = 0
  · subst k
    exact singleton_always_contained n (by omega) G T
  have hk : 1 ≤ k := by omega
  have hcoef : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  have hdenseQ : (((k - 1) * n : ℕ) : ℚ) < 2 * G.edgeFinset.card := by
    simp only [Nat.cast_mul, hcoef]
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
    linarith
  have hdense : (k - 1) * n < 2 * G.edgeFinset.card := by exact_mod_cast hdenseQ
  exact core_count_principle_implies_tree_containment hp k n T G (by simp) hkn hT hdense

#print axioms core_count_principle_implies_tree_containment
#print axioms core_count_principle_implies_original

end Erdos548CoreCountReduction
