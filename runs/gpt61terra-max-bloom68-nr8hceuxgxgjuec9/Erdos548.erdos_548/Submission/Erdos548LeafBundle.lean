import Submission.Erdos548RootedGreedy

/-!
A general rooted greedy criterion for trees with a bundle of leaf neighbors.
This is a special-case theorem and does not prove the unrestricted
Erdős--Sós conjecture.
-/

open SimpleGraph Erdos548LeafExtension Erdos548RootedGreedy
open scoped Classical

namespace Erdos548LeafBundle

universe u v

/-- If a deleted leaf's parent has at least as many host neighbors as the
partial target has vertices, a given partial copy extends without changing any
of its images.  No tree assumption is needed. -/
theorem extend_copy_preserving_partial {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (leaf parent : V) (hparent : T.Adj leaf parent)
    (hunique : ∀ y, T.Adj leaf y → y = parent)
    (f : (withoutVertex T leaf).Copy G)
    (hhigh : Fintype.card {x : V // x ≠ leaf} ≤
      G.degree (f ⟨parent, hparent.ne'⟩)) :
    ∃ g : T.Copy G, ∀ x : V, ∀ hx : x ≠ leaf, g x = f ⟨x, hx⟩ := by
  classical
  let V' := {x : V // x ≠ leaf}
  let p : V' := ⟨parent, hparent.ne'⟩
  let N : Finset W := G.neighborFinset (f p)
  let used : Finset W := N.filter fun x => ∃ z : V', f z = x
  let allImages : Finset W := Finset.univ.image f
  have hmem : f p ∈ allImages :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have husedsub : used ⊆ allImages.erase (f p) := by
    intro x hx
    obtain ⟨hxN, z, hz⟩ := Finset.mem_filter.mp hx
    have hadj : G.Adj (f p) x := (G.mem_neighborFinset (f p) x).mp hxN
    exact Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩⟩
  have himages : allImages.card = Fintype.card V' := by
    dsimp [allImages]
    have hi : Function.Injective (fun z => f z) := f.injective
    simpa only [Finset.card_univ] using Finset.card_image_of_injective Finset.univ hi
  have hused : used.card ≤ Fintype.card V' - 1 := by
    have hh := Finset.card_le_card husedsub
    rw [Finset.card_erase_of_mem hmem, himages] at hh
    exact hh
  have hN : N.card = G.degree (f p) := G.card_neighborFinset_eq_degree _
  have hlt : used.card < N.card := by
    change Fintype.card V' ≤ G.degree (f p) at hhigh
    have hp : 0 < Fintype.card V' := Fintype.card_pos_iff.mpr ⟨p⟩
    rw [hN]
    omega
  obtain ⟨w, hwN, hwUsed⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hwAdj : G.Adj (f p) w := (G.mem_neighborFinset (f p) w).mp hwN
  have hwFree : ∀ z : V', f z ≠ w := by
    intro z hz
    apply hwUsed
    exact Finset.mem_filter.mpr ⟨hwN, ⟨z, hz⟩⟩
  refine ⟨extendCopy T G leaf parent hparent hunique f w hwAdj hwFree, ?_⟩
  intro x hx
  exact extendCopy_other T G leaf parent hparent hunique f w hwAdj hwFree x hx

/-- Let `A` be a set of `r` leaves all adjacent to the prescribed target root.
If the host minimum degree is at least `k-r` and the prescribed host root has
degree at least `k`, every `k`-edge tree embeds with the roots matched. -/
theorem leaf_bundle_rooted_embedding (r : ℕ) :
    ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
      [DecidableEq V] [DecidableEq W]
      (T : SimpleGraph V) (G : SimpleGraph W)
      [DecidableRel T.Adj] [DecidableRel G.Adj]
      (k : ℕ) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
      (root : V) (A : Finset V) (hA : A.card = r)
      (hleaves : ∀ x ∈ A, T.Adj x root ∧ ∀ y, T.Adj x y → y = root)
      (image : W) (hmin : ∀ w : W, k-r ≤ G.degree w)
      (hhigh : k ≤ G.degree image), ∃ f : T.Copy G, f root = image := by
  induction r with
  | zero =>
    intro V W instV instW instDV instDW T G instT instG k hcard hT root A hA hleaves image hmin hhigh
    apply rooted_tree_embedding (Fintype.card V) T G rfl hT _ root image
    intro w
    rw [hcard]
    simpa using hmin w
  | succ r ih =>
    intro V W instV instW instDV instDW T G instT instG k hcard hT root A hA hleaves image hmin hhigh
    classical
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨leaf, hleafA⟩ := hAne
    obtain ⟨hparent, hunique⟩ := hleaves leaf hleafA
    have hleafroot : leaf ≠ root := hparent.ne
    have hrootleaf : root ≠ leaf := hparent.ne'
    have htwo : 2 ≤ Fintype.card V := by
      have hh := Finset.card_le_univ ({leaf,root} : Finset V)
      simpa [hleafroot] using hh
    have hk : 1 ≤ k := by omega
    have hdegree : T.degree leaf = 1 :=
      degree_eq_one_iff_existsUnique_adj.mpr ⟨root, hparent, hunique⟩
    let V' := {x : V // x ≠ leaf}
    let T' : SimpleGraph V' := withoutVertex T leaf
    let root' : V' := ⟨root, hrootleaf⟩
    let A' : Finset V' := A.subtype (fun x => x ≠ leaf)
    have hT' : T'.IsTree := by
      change (T.induce {leaf}ᶜ).IsTree
      exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdegree,
        hT.isAcyclic.induce _⟩
    have hV' : Fintype.card V' = (k-1)+1 := by
      dsimp [V']
      rw [Fintype.card_subtype_compl (fun x : V => x = leaf), Fintype.card_subtype_eq, hcard]
      omega
    have hA' : A'.card = r := by
      have heq : A.filter (fun x => x ≠ leaf) = A.erase leaf := by
        ext x
        simp [ne_comm, and_comm]
      rw [show A'.card = (A.filter (fun x => x ≠ leaf)).card from Finset.card_subtype _ _,
        heq, Finset.card_erase_of_mem hleafA, hA]
      omega
    have hleaves' : ∀ x ∈ A', T'.Adj x root' ∧ ∀ y, T'.Adj x y → y = root' := by
      intro x hx
      have hxA : x.val ∈ A := Finset.mem_subtype.mp hx
      obtain ⟨hxp, hxunique⟩ := hleaves x.val hxA
      refine ⟨hxp, ?_⟩
      intro y hy
      apply Subtype.ext
      exact hxunique y.val hy
    have hmin' : ∀ w : W, (k-1)-r ≤ G.degree w := by
      intro w
      have hh := hmin w
      omega
    have hhigh' : k-1 ≤ G.degree image := by omega
    obtain ⟨f, hf⟩ := ih T' G (k-1) hV' hT' root' A' hA' hleaves' image hmin' hhigh'
    have hrootdeg : Fintype.card V' ≤ G.degree (f root') := by
      rw [hV', hf]
      omega
    obtain ⟨g, hg⟩ := extend_copy_preserving_partial T G leaf root hparent hunique f hrootdeg
    refine ⟨g, ?_⟩
    rw [hg root hrootleaf]
    exact hf


/-- Degree is independent of the choice of a finite neighbor-set instance. -/
theorem degree_eq_natcard {X : Type} (H : SimpleGraph X) (v : X)
    [Fintype (H.neighborSet v)] : H.degree v = Nat.card (H.neighborSet v) := by
  rw [Nat.card_eq_fintype_card, H.card_neighborSet_eq_degree]

/-- The degree in an induced graph is the number of original neighbors in
the inducing vertex set. -/
theorem induced_degree_eq_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : ↥(S : Set V)) :
    (G.induce (S : Set V)).degree v = (S.filter (G.Adj v.val)).card := by
  classical
  let H := G.induce (S : Set V)
  let e : H.neighborSet v ≃ ↥(S.filter (G.Adj v.val)) := {
    toFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩
    invFun := fun x => ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩,
      (Finset.mem_filter.mp x.property).2⟩
    left_inv := by intro x; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl
  }
  change H.degree v = _
  calc
    H.degree v = Nat.card (H.neighborSet v) := degree_eq_natcard H v
    _ = Nat.card ↥(S.filter (G.Adj v.val)) := Nat.card_congr e
    _ = (S.filter (G.Adj v.val)).card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A quantitative edge-threshold criterion for any leaf bundle.  A graph
with average degree above `q` contains the target whenever `q ≥ k-1` and
`q ≥ 2(k-r-1)`, where `r` is the number of leaf neighbors in the bundle. -/
theorem tree_with_leaf_bundle_of_density_level {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (root : V) (A : Finset V)
    (hleaves : ∀ x ∈ A, T.Adj x root ∧ ∀ y, T.Adj x y → y = root)
    (q : ℕ) (hqhigh : k-1 ≤ q) (hqmin : 2*(k-A.card-1) ≤ q)
    (hdense : q * Fintype.card W < 2 * G.edgeFinset.card) : T.IsContained G := by
  classical
  obtain ⟨S, hSne, hpos, hinc⟩ := Erdos548CriticalCore.graph_has_critical_core G q hdense
  let H : SimpleGraph ↥(S : Set W) := G.induce (S : Set W)
  have hHpos : q * Fintype.card ↥(S : Set W) < 2 * H.edgeFinset.card := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset]
    change q * S.card < 2 * (G.induce (S : Set W)).edgeFinset.card
    rw [← card_filter_edgeFinset_toFinset_subset S]
    exact hpos
  have hHmin : ∀ w : ↥(S : Set W), k-A.card ≤ H.degree w := by
    intro w
    have hinc' : ∀ B : Finset W, B ⊆ S → B.Nonempty →
        ((q+1)-1) * B.card < 2 * (Erdos548CriticalCore.incident G.edgeFinset
          Sym2.toFinset S B).card := by simpa using hinc
    have hlo := Erdos548CriticalCore.critical_implies_min_degree G S (q+1)
      (by omega) hinc' w.val w.property
    have heq := induced_degree_eq_filter G S w
    change H.degree w = _ at heq
    rw [← heq] at hlo
    have harith : k-A.card ≤ ((q+1)+1)/2 := by omega
    exact harith.trans hlo
  have hHposK : (k-1) * Fintype.card ↥(S : Set W) < 2 * H.edgeFinset.card :=
    (Nat.mul_le_mul_right _ hqhigh).trans_lt hHpos
  obtain ⟨image, hhigh⟩ := exists_high_degree_of_dense H k hk hHposK
  obtain ⟨f, hf⟩ := leaf_bundle_rooted_embedding A.card T H k hcard hT root A rfl
    hleaves image hHmin hhigh
  exact (show T.IsContained H from ⟨f⟩).trans ⟨SimpleGraph.Copy.induce G (S : Set W)⟩

/-- Contrapositive edge bound for a fixed leaf bundle. -/
theorem tree_free_leaf_bundle_edge_bound {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (root : V) (A : Finset V)
    (hleaves : ∀ x ∈ A, T.Adj x root ∧ ∀ y, T.Adj x y → y = root)
    (hfree : ¬ T.IsContained G) :
    2 * G.edgeFinset.card ≤
      max (k-1) (2*(k-A.card-1)) * Fintype.card W := by
  by_contra hn
  have hdense : max (k-1) (2*(k-A.card-1)) * Fintype.card W <
      2 * G.edgeFinset.card := Nat.lt_of_not_ge hn
  exact hfree (tree_with_leaf_bundle_of_density_level T G k hk hcard hT root A hleaves
    (max (k-1) (2*(k-A.card-1))) (le_max_left _ _) (le_max_right _ _) hdense)

/-- The strict Erdős--Sós conclusion for a tree with at least `floor(k/2)`
leaf neighbors of one vertex, with no host restriction beyond density. -/
theorem dense_tree_with_large_leaf_bundle {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (root : V) (A : Finset V)
    (hleaves : ∀ x ∈ A, T.Adj x root ∧ ∀ y, T.Adj x y → y = root)
    (hlarge : k/2 ≤ A.card)
    (hdense : (k-1) * Fintype.card W < 2 * G.edgeFinset.card) : T.IsContained G := by
  apply tree_with_leaf_bundle_of_density_level T G k hk hcard hT root A hleaves (k-1)
    (by omega) (by omega) hdense

/-- The source's rational `+1` hypothesis also implies the leaf-bundle
special case.  This is not the unrestricted source theorem. -/
theorem source_tree_with_large_leaf_bundle (n k : ℕ) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ((k : ℚ)-1)/2*n+1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj] (hT : T.IsTree)
    (root : Fin (k+1)) (A : Finset (Fin (k+1)))
    (hleaves : ∀ x ∈ A, T.Adj x root ∧ ∀ y, T.Adj x y → y = root)
    (hlarge : k/2 ≤ A.card) : T.IsContained G := by
  classical
  have hsub : ((k-1 : ℕ) : ℚ) = (k : ℚ)-1 := by
    rw [Nat.cast_sub hk]
    norm_num
  have hq : ((k-1 : ℕ) : ℚ)*n < 2*(G.edgeSet.ncard : ℚ) := by
    rw [hsub]
    linarith
  have hnat : (k-1)*n < 2*G.edgeSet.ncard := by exact_mod_cast hq
  have heq : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
  have hdense : (k-1)*Fintype.card (Fin n) < 2*G.edgeFinset.card := by
    simpa [heq] using hnat
  exact dense_tree_with_large_leaf_bundle T G k hk (by simp) hT root A hleaves hlarge hdense

#print axioms extend_copy_preserving_partial
#print axioms leaf_bundle_rooted_embedding
#print axioms induced_degree_eq_filter
#print axioms tree_with_leaf_bundle_of_density_level
#print axioms tree_free_leaf_bundle_edge_bound
#print axioms dense_tree_with_large_leaf_bundle
#print axioms source_tree_with_large_leaf_bundle

end Erdos548LeafBundle
