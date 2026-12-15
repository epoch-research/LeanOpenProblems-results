import Submission.Erdos548CoreCountReduction

/-!
A conditional high-root route.  The asserted principle is a definition of an
unproved proposition, not an axiom or theorem.  Its implication to the
unrestricted original statement is proved below without using the supplied
specification or any admitted statement.
-/

open SimpleGraph Erdos548Analysis Erdos548CriticalCore Erdos548SparseCore
open Erdos548LeafExtension
open scoped Classical
namespace Erdos548CoreHighRootReduction

/-- Any partial copy whose deleted leaf's parent has at least k neighbors
    extends, provided the target has k+1 vertices.  The target need not be a
    tree: only the unique-neighbor hypothesis on the deleted vertex is used. -/
theorem high_root_partial_extends {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (leaf parent : V) (hparent : T.Adj leaf parent)
    (hunique : ∀ y, T.Adj leaf y → y = parent)
    (k : ℕ) (hcard : Fintype.card V = k + 1)
    (f : (withoutVertex T leaf).Copy G)
    (hroot : k ≤ G.degree (f ⟨parent, hparent.ne'⟩)) : T.IsContained G := by
  classical
  by_contra hfree
  have hs := saturated_parent_degree_bound T G leaf parent hparent hunique hfree f
  have hdel : Nat.card {v : V // v ≠ leaf} = k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun v : V => v = leaf),
      Fintype.card_subtype_eq, hcard]
    omega
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, hdel] at hs
  omega

/-- Speculative high-root principle for trimmed critical cores.  It asks for
    some leaf deletion whose parent is embedded at a host vertex of degree at
    least k.  The proposition is not asserted to hold. -/
noncomputable def CoreHighRootPrinciple : Prop := by
  classical
  exact ∀ (n k : ℕ), 1 ≤ k → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (k + 1))) [DecidableRel T.Adj], T.IsTree →
    ∀ (W : Finset (Fin n)) (F : Finset (Sym2 (Fin n))),
      F ⊆ induced G.edgeFinset Sym2.toFinset W →
      (k - 1) * W.card < 2 * F.card → 2 * F.card ≤ (k - 1) * W.card + 2 →
      (∀ S : Finset (Fin n), S ⊆ W → S ≠ W →
        2 * (induced F Sym2.toFinset S).card ≤ (k - 1) * S.card) →
      ∃ (leaf parent : Fin (k + 1)) (hparent : T.Adj leaf parent),
        (∀ y, T.Adj leaf y → y = parent) ∧
        let H := (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).induce
          (W : Set (Fin n))
        ∃ f : (withoutVertex T leaf).Copy H,
          k ≤ H.degree (f ⟨parent, hparent.ne'⟩)

/-- The unproved high-root principle would imply the original unrestricted
    conjecture.  This theorem does not establish its hypothesis. -/
theorem core_highroot_principle_implies_original (hp : CoreHighRootPrinciple) :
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
  by_contra hfree
  obtain ⟨W, F, hne, hF, hpos, htop, hsmall, hinc, hfreeCore⟩ :=
    trimmed_counterexample_core G T (k - 1) (by simpa using hdense) hfree
  obtain ⟨leaf, parent, hparent, hunique, f, hroot⟩ :=
    hp n k hk G T hT W F hF hpos htop hsmall
  let H := (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).induce (W : Set (Fin n))
  have hcopy : T.IsContained H :=
    high_root_partial_extends T H leaf parent hparent hunique k (by simp) f hroot
  exact hfreeCore hcopy

#print axioms high_root_partial_extends
#print axioms core_highroot_principle_implies_original

end Erdos548CoreHighRootReduction
