import Submission.TreeCountBasic

/-!
# Labelled copies of an arbitrary finite tree

Iterate the actual degree-one leaf-extension inequality.  The slack parameter
`k` is allowed to be the number of tree edges: during each extension at most
that many vertices have already been used.  In particular the standard, slightly
weaker bound with `d - |V(T)|` follows without any positivity assumption on
`d`; subtraction is natural-number (truncated) subtraction.
-/

open Finset
open scoped Classical

universe u v

namespace E571TreeCount

variable {V : Type v} [Fintype V] [DecidableEq V]

/-- Uniform-slack form of the greedy tree-copy count. -/
theorem card_copies_ge_with_slack (G : SimpleGraph V) (d k : ℕ)
    (hmin : ∀ z, d ≤ G.degree z)
    (W : Type u) [Fintype W] [DecidableEq W] (T : SimpleGraph W)
    (htree : T.IsTree) (hk : Fintype.card W - 1 ≤ k) :
    Fintype.card V * (d-k)^T.edgeFinset.card ≤ (copies T G).card := by
  classical
  have haux : ∀ m : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W]
      (T : SimpleGraph W), Fintype.card W = m → T.IsTree →
      Fintype.card W - 1 ≤ k →
      Fintype.card V * (d-k)^T.edgeFinset.card ≤ (copies T G).card := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro W instW instEq T hcard htree hk
      letI : Nonempty W := htree.connected.nonempty
      have hpos : 0 < Fintype.card W := Fintype.card_pos
      by_cases hone : Fintype.card W = 1
      · haveI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        obtain ⟨w₀⟩ := htree.connected.nonempty
        let c : V → (W → V) := fun x _ => x
        have hc : Function.Injective c := by
          intro x y he
          exact congrFun he w₀
        have hsub : univ.image c ⊆ copies T G := by
          intro f hf
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
          apply (mem_copies T G _).mpr
          constructor
          · intro a b _
            exact Subsingleton.elim a b
          · intro a b hab
            have heq : a = b := Subsingleton.elim a b
            subst b
            exact False.elim (T.irrefl hab)
        have hcount : Fintype.card V ≤ (copies T G).card := by
          have hh := Finset.card_le_card hsub
          simpa [Finset.card_image_of_injective _ hc] using hh
        have hedge : T.edgeFinset.card = 0 := by
          have hh := htree.card_edgeFinset
          omega
        simpa [hedge] using hcount
      · have hgt : 1 < Fintype.card W := by omega
        letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hgt
        obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
        obtain ⟨u, hvu, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hv
        let u' : Rest v := ⟨u, by simpa using hvu.ne.symm⟩
        let T' : SimpleGraph (Rest v) := T.induce ({v}ᶜ : Set W)
        have htree' : T'.IsTree :=
          ⟨htree.connected.induce_compl_singleton_of_degree_eq_one hv,
            htree.isAcyclic.induce _⟩
        have hrest : Fintype.card (Rest v) + 1 = Fintype.card W := by
          have hh := Fintype.card_compl_set ({v} : Set W)
          simp only [Fintype.card_unique] at hh
          change Fintype.card (Rest v) = Fintype.card W - 1 at hh
          omega
        have hlt : Fintype.card (Rest v) < m := by omega
        have hkrest : Fintype.card (Rest v) ≤ k := by omega
        have hrec := ih (Fintype.card (Rest v)) hlt (Rest v) T' rfl htree' (by omega)
        have hstep : (d-k) * (copies T' G).card ≤ (copies T G).card := by
          exact leaf_step T G v u' (by simpa [u'] using huniq) d k hmin hkrest
        have hedge : T'.edgeFinset.card + 1 = T.edgeFinset.card := by
          have h₁ := htree.card_edgeFinset
          have h₂ := htree'.card_edgeFinset
          omega
        calc
          Fintype.card V * (d-k)^T.edgeFinset.card =
              (d-k) * (Fintype.card V * (d-k)^T'.edgeFinset.card) := by
                rw [← hedge, pow_succ]
                ring
          _ ≤ (d-k) * (copies T' G).card := Nat.mul_le_mul_left _ hrec
          _ ≤ (copies T G).card := hstep
  exact haux (Fintype.card W) W T rfl htree hk

/-- A finite tree has at least `|V(G)| * (d - |V(T)|)^|E(T)|`
labelled injective, adjacency-preserving copies in a host of minimum degree
at least `d`.  The statement also covers an empty host and zero `d`. -/
theorem card_copies_ge (W : Type u) [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (htree : T.IsTree) (G : SimpleGraph V) (d : ℕ)
    (hmin : ∀ z, d ≤ G.degree z) :
    Fintype.card V * (d - Fintype.card W)^T.edgeFinset.card ≤ (copies T G).card :=
  card_copies_ge_with_slack G d (Fintype.card W) hmin W T htree (by omega)

/-- A modest strengthening: only the `b` previously occupied vertices need be
subtracted when a tree with `b` edges is exposed. -/
theorem card_copies_ge_edges (W : Type u) [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (htree : T.IsTree) (G : SimpleGraph V) (d : ℕ)
    (hmin : ∀ z, d ≤ G.degree z) :
    Fintype.card V * (d - T.edgeFinset.card)^T.edgeFinset.card ≤ (copies T G).card := by
  apply card_copies_ge_with_slack G d T.edgeFinset.card hmin W T htree
  have hh := htree.card_edgeFinset
  omega

/-- The same lower bound stated directly using mathlib's
`SimpleGraph.labelledCopyCount`. -/
theorem labelledCopyCount_ge (W : Type u) [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (htree : T.IsTree) (G : SimpleGraph V) (d : ℕ)
    (hmin : ∀ z, d ≤ G.degree z) :
    Fintype.card V * (d - Fintype.card W)^T.edgeFinset.card ≤ G.labelledCopyCount T := by
  have h := card_copies_ge W T htree G d hmin
  rw [card_copies_eq_labelledCopyCount] at h
  exact h

end E571TreeCount

#print axioms E571TreeCount.labelledCopyCount_ge
#print axioms E571TreeCount.card_copies_ge_with_slack
#print axioms E571TreeCount.card_copies_ge
#print axioms E571TreeCount.card_copies_ge_edges
