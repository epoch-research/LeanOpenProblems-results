import Submission.Upper.Paths.Layers

/-!
# Injective rooted-tree extraction from many paths

A complete `Q`-ary tree of height `ell` is represented by words in `Fin Q` of
length at most `ell`. Edges append one letter. The extracted map is injective on
**all** words, not merely on each level, and its last level lies in `Y`.
-/

open Finset
open Classical

set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Paths

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Greedy embedding of any finite ranked rooted tree into high-neighbour layers.
The strict size bound ensures a fresh candidate at every step, including across
levels and across different branches. -/
theorem exists_ranked_tree_embedding {A : Type*} [Fintype A]
    (root : A) (parent : A → A) (depth : A → ℕ) (ell D : ℕ)
    (hroot : depth root = 0) (hzero : ∀ a, depth a = 0 → a = root)
    (hparent : ∀ a, a ≠ root → depth (parent a) + 1 = depth a)
    (hheight : ∀ a, depth a ≤ ell) (hsize : Fintype.card A < D)
    (Y : Set V) (z : V) (hz : z ∈ layer G Y D ell) :
    ∃ f : A → V, Function.Injective f ∧ f root = z ∧
      (∀ a, f a ∈ layer G Y D (ell - depth a)) ∧
      (∀ a, a ≠ root → G.Adj (f (parent a)) (f a)) := by
  let Good : Finset A → Prop := fun U => ∃ f : A → V,
    root ∈ U ∧ f root = z ∧ Set.InjOn f (U : Set A) ∧
    (∀ a ∈ U, f a ∈ layer G Y D (ell - depth a)) ∧
    (∀ a ∈ U, a ≠ root → parent a ∈ U ∧ G.Adj (f (parent a)) (f a))
  let candidates : Finset (Finset A) := Finset.univ.powerset.filter Good
  have hsingle : Good {root} := by
    refine ⟨fun _ => z, by simp, rfl, ?_, ?_, ?_⟩
    · intro a ha b hb _
      simpa using (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
    · intro a ha
      have ha' := Finset.mem_singleton.mp ha
      simpa [ha', hroot] using hz
    · intro a ha hne
      exact False.elim (hne (Finset.mem_singleton.mp ha))
  have hnonempty : candidates.Nonempty :=
    ⟨{root}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hsingle⟩⟩
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image candidates Finset.card hnonempty
  obtain ⟨f, hrootU, hfroot, hfinj, hflayer, hfparent⟩ := (Finset.mem_filter.mp hU).2
  have hfull : U = Finset.univ := by
    by_contra hnotfull
    have hmissing : ∃ a : A, a ∉ U := by
      simpa only [Finset.eq_univ_iff_forall, not_forall] using hnotfull
    obtain ⟨a, ha⟩ := hmissing
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.univ \ U) depth
      ⟨a, by simp [ha]⟩
    have hmU : m ∉ U := (Finset.mem_sdiff.mp hm).2
    have hmroot : m ≠ root := fun h => hmU (h ▸ hrootU)
    have hmpos : 0 < depth m := by
      by_contra hh
      exact hmroot (hzero m (by omega))
    have hpdepth := hparent m hmroot
    have hpmem : parent m ∈ U := by
      by_contra hp
      have hle := hmin (parent m) (by simp [hp])
      omega
    let available := G.neighborFinset (f (parent m)) ∩ layer G Y D (ell - depth m)
    have havail : D ≤ available.card := by
      have hh := hflayer (parent m) hpmem
      have hlevel : ell - depth (parent m) = (ell - depth m) + 1 := by
        have := hheight m
        omega
      rw [hlevel, mem_layer_succ] at hh
      exact hh
    have hused : (U.image f).card < available.card :=
      (Finset.card_image_le.trans (Finset.card_le_univ U)).trans_lt (hsize.trans_le havail)
    obtain ⟨v, hv, hvfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
    obtain ⟨hvadj, hvlayer⟩ := Finset.mem_inter.mp hv
    have hvadj' : G.Adj (f (parent m)) v := by simpa using hvadj
    let g := Function.update f m v
    have hgself : g m = v := Function.update_self m v f
    have hgU (b : A) (hb : b ∈ U) : g b = f b := by
      apply Function.update_of_ne
      exact fun h => hmU (h ▸ hb)
    have hg : Good (insert m U) := by
      refine ⟨g, Finset.mem_insert_of_mem hrootU, (hgU root hrootU).trans hfroot, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxEq | hxU
        · subst x
          rcases Finset.mem_insert.mp hy with hyEq | hyU
          · exact hyEq.symm
          · rw [hgself, hgU y hyU] at hxy
            exact False.elim (hvfresh (Finset.mem_image.mpr ⟨y, hyU, hxy.symm⟩))
        · rcases Finset.mem_insert.mp hy with hyEq | hyU
          · subst y
            rw [hgU x hxU, hgself] at hxy
            exact False.elim (hvfresh (Finset.mem_image.mpr ⟨x, hxU, hxy⟩))
          · exact hfinj hxU hyU ((hgU x hxU).symm.trans (hxy.trans (hgU y hyU)))
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · simpa only [hgself] using hvlayer
        · rw [hgU b hb]
          exact hflayer b hb
      · intro b hb hbroot
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ⟨Finset.mem_insert_of_mem hpmem, by simpa only [hgU _ hpmem, hgself] using hvadj'⟩
        · obtain ⟨hpb, hadj⟩ := hfparent b hb hbroot
          exact ⟨Finset.mem_insert_of_mem hpb, by simpa only [hgU _ hpb, hgU _ hb] using hadj⟩
    have hcard := hmax (insert m U) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hg⟩)
    rw [Finset.card_insert_of_notMem hmU] at hcard
    omega
  refine ⟨f, ?_, hfroot, ?_, ?_⟩
  · intro a b hab
    exact hfinj (by simp [hfull]) (by simp [hfull]) hab
  · intro a
    exact hflayer a (by simp [hfull])
  · intro a ha
    exact (hfparent a (by simp [hfull]) ha).2


/-- Vertices of the complete `Q`-ary rooted tree of height `ell`. -/
abbrev TreeNode (Q ell : ℕ) := {w : List (Fin Q) // w.length ≤ ell}

namespace TreeNode

variable {Q ell : ℕ}

/-- The empty word is the root. -/
def root (Q ell : ℕ) : TreeNode Q ell := ⟨[], Nat.zero_le _⟩
def depth (w : TreeNode Q ell) : ℕ := w.val.length
/-- Removing the last letter gives the parent (the root is its own parent). -/
def parent (w : TreeNode Q ell) : TreeNode Q ell :=
  ⟨w.val.dropLast, by have := w.property; simp only [List.length_dropLast]; omega⟩
/-- Append a letter, at any nonterminal level. -/
def child (w : TreeNode Q ell) (a : Fin Q) (h : w.depth < ell) : TreeNode Q ell :=
  ⟨w.val ++ [a], by
    change w.val.length < ell at h
    simp only [List.length_append, List.length_singleton]
    omega⟩

@[simp] theorem depth_root : (root Q ell).depth = 0 := rfl
@[simp] theorem depth_child (w : TreeNode Q ell) (a : Fin Q) (h : w.depth < ell) :
    (w.child a h).depth = w.depth + 1 := by simp [depth, child]
@[simp] theorem parent_child (w : TreeNode Q ell) (a : Fin Q) (h : w.depth < ell) :
    (w.child a h).parent = w := by apply Subtype.ext; simp [parent, child]

theorem eq_root_of_depth_zero (w : TreeNode Q ell) (h : w.depth = 0) : w = root Q ell :=
  Subtype.ext (List.length_eq_zero_iff.mp h)

theorem depth_parent_add_one (w : TreeNode Q ell) (h : w ≠ root Q ell) :
    w.parent.depth + 1 = w.depth := by
  have hp : 0 < w.depth := Nat.pos_of_ne_zero (fun hh => h (eq_root_of_depth_zero w hh))
  simp only [depth, parent, List.length_dropLast]
  change 0 < w.val.length at hp
  omega

theorem child_ne_root (w : TreeNode Q ell) (a : Fin Q) (h : w.depth < ell) :
    w.child a h ≠ root Q ell := by
  intro heq
  have hh := congrArg depth heq
  simp at hh

/-- Bounded words are the disjoint union of their finite levels. -/
def levelEquiv (Q ell : ℕ) : TreeNode Q ell ≃
    Σ i : Fin (ell + 1), List.Vector (Fin Q) i.val where
  toFun w := ⟨⟨w.val.length, by have := w.property; omega⟩, ⟨w.val, rfl⟩⟩
  invFun w := ⟨w.2.val, by rw [w.2.property]; have := w.1.isLt; omega⟩
  left_inv w := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨w, hw⟩⟩
    dsimp at hw
    subst i
    rfl

noncomputable instance (Q ell : ℕ) : Fintype (TreeNode Q ell) :=
  Fintype.ofEquiv _ (levelEquiv Q ell).symm

/-- Exactly `1 + Q + ⋯ + Q^ell` nodes, with no positivity restrictions. -/
theorem card (Q ell : ℕ) : Fintype.card (TreeNode Q ell) = ∑ i ∈ Finset.range (ell + 1), Q ^ i := by
  rw [Fintype.card_congr (levelEquiv Q ell), Fintype.card_sigma]
  simp only [card_vector, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range _ _

end TreeNode

/-- The number of vertices in the complete rooted tree. -/
def treeSize (Q ell : ℕ) : ℕ := ∑ i ∈ Finset.range (ell + 1), Q ^ i

/-- An injective, non-induced rooted-tree embedding with prescribed last level. -/
structure RootedTreeEmbedding (G : SimpleGraph V) (Q ell : ℕ) (z : V) (Y : Set V) where
  vertex : TreeNode Q ell → V
  injective : Function.Injective vertex
  root_eq : vertex (TreeNode.root Q ell) = z
  child_adj : ∀ (w : TreeNode Q ell) (a : Fin Q) (h : w.depth < ell),
    G.Adj (vertex w) (vertex (w.child a h))
  leaves_mem : ∀ w : TreeNode Q ell, w.depth = ell → vertex w ∈ Y

/-- A large-neighbour layer contains a globally injective complete rooted tree. -/
theorem rootedTreeEmbedding_of_mem_layer (Y : Set V) (Q ell D : ℕ) (z : V)
    (hD : treeSize Q ell < D) (hz : z ∈ layer G Y D ell) :
    Nonempty (RootedTreeEmbedding G Q ell z Y) := by
  obtain ⟨f, hfinj, hfroot, hflayer, hfparent⟩ := exists_ranked_tree_embedding
    (G := G) (TreeNode.root Q ell) TreeNode.parent TreeNode.depth ell D rfl
    TreeNode.eq_root_of_depth_zero TreeNode.depth_parent_add_one
    (fun w => w.property) (by simpa only [TreeNode.card, treeSize] using hD) Y z hz
  refine ⟨⟨f, hfinj, hfroot, ?_, ?_⟩⟩
  · intro w a hw
    simpa only [TreeNode.parent_child] using hfparent (w.child a hw) (TreeNode.child_ne_root w a hw)
  · intro w hw
    simpa [hw] using hflayer w

/-- **Manuscript Lemma 2.** If more than `ell (S+1) Δ^(ell-1)` simple ordered
`ell`-paths go from `z` to `Y`, where `S = 1+Q+⋯+Q^ell`, there is a globally
injective complete `Q`-ary tree rooted at `z` whose depth-`ell` leaves lie in `Y`.
The theorem also covers the harmless degenerate parameters `Q=0` or `ell=0`. -/
theorem rootedTreeEmbedding_of_many_paths {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (Y : Set V) (Q ell : ℕ) (z : V)
    (hpaths : ell * (treeSize Q ell + 1) * Δ ^ (ell - 1) <
      Fintype.card (PathFromTo G ell z Y)) :
    Nonempty (RootedTreeEmbedding G Q ell z Y) := by
  apply rootedTreeEmbedding_of_mem_layer Y Q ell (treeSize Q ell + 1) z (Nat.lt_succ_self _)
  exact mem_layer_of_many_paths hΔ Y (treeSize Q ell + 1) ell z hpaths

end Erdos571Proof.Paths
