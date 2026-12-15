import Submission.Erdos548Analysis
import Submission.Erdos548LeafExtension

/-!
A weighted-copy induction reducing the unrestricted conjecture to a concrete,
stronger stationary collision inequality.  The `StationaryCollisionPrinciple`
below is an explicitly defined proposition, NOT an axiom, and has since been
DISPROVED in `Erdos548StationaryCounterexample.lean`.  The conditional
implication to the original specification remains logically valid but cannot
prove it, because its hypothesis is false.

For a nontrivial tree T and an injective homomorphism f into G, the weight is
∏_v deg(f(v))^(1-deg_T(v)).  Dividing its total by 2|E(G)| gives the
probability that the stationary tree-indexed random walk is injective.  The
safe degree max(1,deg) only avoids division by zero on isolated vertices; a
copy of a nontrivial tree never maps to an isolated vertex.
-/

open SimpleGraph Erdos548Analysis Erdos548LeafExtension
open scoped Classical

namespace Erdos548StationaryReduction

noncomputable def stationaryCopyWeight {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (f : T.Copy G) : ℚ :=
  ∏ v : V, (1 : ℚ) / ((max 1 (G.degree (f v)) : ℕ) : ℚ) ^ (T.degree v - 1)

noncomputable def stationaryMass {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] : ℚ :=
  ∑ f : T.Copy G, stationaryCopyWeight T G f

theorem stationaryCopyWeight_pos {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (f : T.Copy G) :
    0 < stationaryCopyWeight T G f := by
  unfold stationaryCopyWeight
  apply Finset.prod_pos
  intro v hv
  have hh : 0 < max 1 (G.degree (f v)) := lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)
  have hhQ : (0 : ℚ) < ((max 1 (G.degree (f v)) : ℕ) : ℚ) := by exact_mod_cast hh
  positivity

theorem stationaryMass_pos_of_contained {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (h : T.IsContained G) :
    0 < stationaryMass T G := by
  classical
  obtain ⟨f⟩ := h
  unfold stationaryMass
  apply Finset.sum_pos
  · intro x hx
    exact stationaryCopyWeight_pos T G x
  · exact ⟨f, Finset.mem_univ _⟩

theorem contained_of_stationaryMass_pos {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] (h : 0 < stationaryMass T G) :
    T.IsContained G := by
  classical
  by_contra hn
  haveI : IsEmpty (T.Copy G) := not_nonempty_iff.mp hn
  simp [stationaryMass] at h

theorem stationaryMass_pos_iff_contained {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj] :
    0 < stationaryMass T G ↔ T.IsContained G :=
  ⟨contained_of_stationaryMass_pos T G, stationaryMass_pos_of_contained T G⟩

/-- A speculative stepwise inequality.  If T is formed by attaching a leaf to
    a j-edge tree, then its stationary mass should be at least
    (1-j/average_degree(G)) times the partial tree's mass.  This is currently
    FALSE: `Erdos548StationaryCounterexample.stationary_collision_principle_false`
    gives a kernel-checked counterexample. Defining it does not assert it. -/
noncomputable def StationaryCollisionPrinciple : Prop := by
  classical
  exact ∀ (n j : ℕ), 1 ≤ j → ∀ {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Fintype.card V = j + 2 → T.IsTree →
    ∀ leaf : V, T.degree leaf = 1 →
    j * n < 2 * G.edgeFinset.card →
    (1 - (((j * n : ℕ) : ℚ) / (2 * G.edgeFinset.card))) *
      stationaryMass (withoutVertex T leaf) G ≤ stationaryMass T G

/-- If the false inequality held, repeated leaf deletion would prove every
    strict Erdős--Sós instance.  The proof works with arbitrary finite target
    vertex types so that the deleted-leaf subtype requires no relabeling. -/
theorem collision_principle_implies_tree_containment
    (hp : StationaryCollisionPrinciple) (k : ℕ) :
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
    haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨leaf, leaf2, hne, hleaf, hleaf2⟩ := htree.exists_ne_and_degree_eq_one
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
    have hsmallDense : ((k - 1) - 1) * n < 2 * G.edgeFinset.card :=
      (Nat.mul_le_mul_right n (Nat.sub_le (k - 1) 1)).trans_lt hdense
    have hsmallContained : T'.IsContained G :=
      ih (k - 1) (by omega) n T' G hcard' (by omega) hT' hsmallDense
    have hsmallMass : 0 < stationaryMass T' G :=
      stationaryMass_pos_of_contained T' G hsmallContained
    have hden : (0 : ℚ) < 2 * G.edgeFinset.card := by
      have hnat : 0 < 2 * G.edgeFinset.card := by omega
      exact_mod_cast hnat
    have hdenseQ : (((k - 1) * n : ℕ) : ℚ) < 2 * G.edgeFinset.card := by
      exact_mod_cast hdense
    have hfactor : (0 : ℚ) < 1 - (((k - 1) * n : ℕ) : ℚ) / (2 * G.edgeFinset.card) := by
      have h := (div_lt_one hden).2 hdenseQ
      linarith
    have hstep := hp n (k - 1) (by omega) T G (by omega) htree leaf hleaf hdense
    have hmass : 0 < stationaryMass T G :=
      (mul_pos hfactor hsmallMass).trans_le hstep
    exact contained_of_stationaryMass_pos T G hmass

/-- The speculative stepwise inequality would settle the universal original
    proposition, but it is false (see the separate counterexample file). -/
theorem collision_principle_implies_original (hp : StationaryCollisionPrinciple) :
    FormalStatement := by
  apply (formal_iff_strict).mpr
  intro n k hkn G hG T hT
  classical
  by_cases hk0 : k = 0
  · subst k
    exact singleton_always_contained n (by omega) G T
  have hcoef : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  have hdenseQ : (((k - 1) * n : ℕ) : ℚ) < 2 * G.edgeFinset.card := by
    simp only [Nat.cast_mul, hcoef]
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
    linarith
  have hdense : (k - 1) * n < 2 * G.edgeFinset.card := by exact_mod_cast hdenseQ
  exact collision_principle_implies_tree_containment hp k n T G (by simp) hkn hT hdense

#print axioms stationaryCopyWeight_pos
#print axioms stationaryMass_pos_iff_contained
#print axioms collision_principle_implies_tree_containment
#print axioms collision_principle_implies_original

end Erdos548StationaryReduction
