import Submission.ConflictTreeLeaf
import Submission.TreeCountPeel

/-!
# Simultaneously conflict-robust extremal bound for finite trees

A bounded number of vertices and edges have been used during a greedy
leaf-by-leaf embedding.  Local conflict control rules out only a bounded
number of choices at the next host vertex.  Peeling then gives a linear
edge bound for avoiding a jointly clean copy of any fixed finite tree.
-/

open Finset SimpleGraph
open scoped Classical

universe u v

namespace E571ConflictTree

open E571EdgeConflict E571VertexEdgeConflict E571LocalConflictExtension E571TreeCount

variable {V : Type v} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)

set_option maxHeartbeats 2000000 in
/-- A finite tree of at most `L` vertices has a jointly clean supported
copy whenever each support vertex has degree above the local-exclusion
budget.  The host need only have nonempty support, not a globally positive
minimum degree on isolated vertices. -/
theorem supported_tree_of_min_degree (qV qE L : ℕ)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hs : G.support.Nonempty)
    (hmin : ∀ z ∈ G.support, L*(1+qV+qE)+1 ≤ G.degree z)
    (W : Type u) [Fintype W] [DecidableEq W] (T : SimpleGraph W)
    (htree : T.IsTree) (hsize : Fintype.card W ≤ L) :
    SupportedJointCopy G RV RE T := by
  classical
  obtain ⟨z₀, hz₀⟩ := hs
  have haux : ∀ m : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W]
      (T : SimpleGraph W), Fintype.card W = m → T.IsTree →
      Fintype.card W ≤ L → SupportedJointCopy G RV RE T := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro W instW instEq T hcard htree hsize
      letI : Nonempty W := htree.connected.nonempty
      have hpos : 0 < Fintype.card W := Fintype.card_pos
      by_cases hone : Fintype.card W = 1
      · haveI : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hnoadj (a b : W) (hab : T.Adj a b) : False := by
          have h : a = b := Subsingleton.elim _ _
          subst b
          exact T.irrefl hab
        let f : T.Copy G := ⟨⟨fun _ => z₀, by
          intro a b hab
          exact (hnoadj a b hab).elim⟩, fun a b _ => Subsingleton.elim a b⟩
        refine ⟨f, (fun _ => hz₀), ?_, ?_⟩
        · intro a b hab
          exact (hab (Subsingleton.elim a b)).elim
        · intro a b c d hab
          exact (hnoadj a b hab).elim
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
        have hsize' : Fintype.card (Rest v) ≤ L := by omega
        obtain ⟨f, hsupp, hvclean, heclean⟩ :=
          ih (Fintype.card (Rest v)) hlt (Rest v) T' rfl htree' hsize'
        let S : Finset V := (univ : Finset (Rest v)).image f
        let A : Finset (Sym2 V) := usedEdges T' f
        have hScard : S.card ≤ L := by
          have h := Finset.card_image_le (s := (univ : Finset (Rest v))) (f := f)
          simp only [Finset.card_univ] at h
          exact h.trans hsize'
        have hAcard : A.card ≤ L := by
          have h : A.card ≤ T'.edgeFinset.card := by
            change (usedEdges T' f).card ≤ T'.edgeFinset.card
            exact card_usedEdges_le T' f
          have ht : T'.edgeFinset.card + 1 = Fintype.card (Rest v) := by
            convert! htree'.card_edgeFinset
          omega
        have hbudget : S.card + S.card*qV + A.card*qE < G.degree (f u') := by
          have h1 := Nat.mul_le_mul_right qV hScard
          have h2 := Nat.mul_le_mul_right qE hAcard
          have hd := hmin (f u') (hsupp u')
          nlinarith
        have hAhost : ∀ e ∈ A, e ∈ G.edgeSet := usedEdges_mem_host G T' f
        obtain ⟨x, hnear, hunused, hvnew, henew⟩ :=
          exists_safe_neighbor G RV RE qV qE hV hE (f u') S A hAhost hbudget
        exact extendLeaf_supported G RV RE T v u' (by simpa [u'] using huniq)
          hsymV hsymE f hsupp hvclean heclean x hnear hunused hvnew henew
  exact haux (Fintype.card W) W T rfl htree hsize

/-- A jointly tree-free graph has at most a constant times its number of
vertices, uniformly over arbitrary symmetric locally bounded relations. -/
theorem edges_le_of_joint_tree_free (qV qE : ℕ)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (W : Type u) [Fintype W] [DecidableEq W] (T : SimpleGraph W) (htree : T.IsTree)
    (hfree : ¬ JointCleanCopy G RV RE T) :
    G.edgeFinset.card ≤ (Fintype.card W * (1+qV+qE)) * Fintype.card V := by
  classical
  let L := Fintype.card W
  have hlow : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G → H.support.Nonempty →
      ∃ z ∈ H.support, H.degree z ≤ L*(1+qV+qE) := by
    intro H _ hle hs
    by_contra hnone
    have hmin : ∀ z ∈ H.support, L*(1+qV+qE)+1 ≤ H.degree z := by
      intro z hz
      have hn : ¬ H.degree z ≤ L*(1+qV+qE) := fun hd => hnone ⟨z,hz,hd⟩
      omega
    have hVH : LocallyVertexBounded H RV qV := locallyVertexBounded_of_le G RV H hle qV hV
    have hEH : LocallyBounded H RE qE := locally_bounded_of_le G RE H hle qE hE
    have hcopy := supported_tree_of_min_degree H RV RE qV qE L hsymV hsymE hVH hEH hs
      hmin W T htree (by simp [L])
    have hjoint : JointCleanCopy H RV RE T := joint_of_supported H RV RE hcopy
    exact hfree (jointCleanCopy_of_le G RV RE T H hle hjoint)
  have hbound : G.edgeFinset.card ≤ (L*(1+qV+qE)) * Fintype.card V := by
    convert! E571TreeCount.edges_le_of_hereditary_low_degree G (L*(1+qV+qE)) hlow
  simpa only [L] using hbound

/-- Density form of the robust tree theorem. -/
theorem joint_tree_of_edges_gt (qV qE : ℕ)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (W : Type u) [Fintype W] [DecidableEq W] (T : SimpleGraph W) (htree : T.IsTree)
    (hdense : (Fintype.card W * (1+qV+qE)) * Fintype.card V < G.edgeFinset.card) :
    JointCleanCopy G RV RE T := by
  by_contra hfree
  exact (not_lt_of_ge (edges_le_of_joint_tree_free G RV RE qV qE hsymV hsymE hV hE
    W T htree hfree)) hdense

end E571ConflictTree
