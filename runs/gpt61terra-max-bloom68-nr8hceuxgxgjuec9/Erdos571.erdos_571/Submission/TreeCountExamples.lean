import Submission.TreeCountGraphCanonical

/-!
# Kernel-checked sanity checks

These tests exercise an exact copy count in a complete host, a singleton tree,
an empty host, and a concrete canonical fractional exponent.  They use neither
native evaluation nor any added axioms.
-/

open Finset Filter Asymptotics
open scoped Classical
open E571CanonicalGraph E571CanonicalTree

namespace E571TreeCount

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- In a complete host, copies of any pattern are precisely injections. -/
noncomputable def completeCopiesEquiv (T : SimpleGraph W) :
    ↥(copies T (⊤ : SimpleGraph V)) ≃ (W ↪ V) where
  toFun f := ⟨f.1, ((mem_copies T ⊤ f.1).mp f.2).1⟩
  invFun f := ⟨f, (mem_copies T ⊤ f).mpr ⟨f.injective, by
    intro a b hab
    have hne : f a ≠ f b := fun he => hab.ne (f.injective he)
    simpa using hne⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Function.Embedding.ext (fun _ => rfl)

/-- Exact falling-factorial count for a complete host, independently checking
that the copy set counts genuine non-induced labelled embeddings. -/
theorem card_copies_complete (T : SimpleGraph W) :
    (copies T (⊤ : SimpleGraph V)).card =
      (Fintype.card V).descFactorial (Fintype.card W) := by
  classical
  have h := Fintype.card_congr (completeCopiesEquiv (V := V) T)
  simpa only [Fintype.card_coe, Fintype.card_embedding_eq] using h

/-- Every graph on three labelled vertices has exactly 60 labelled copies in
`K₅`; in particular this tests an actual two-edge path. -/
theorem path_three_copies_in_complete_five :
    (copies (SimpleGraph.pathGraph 3) (⊤ : SimpleGraph (Fin 5))).card = 60 := by
  rw [card_copies_complete]
  norm_num [Nat.descFactorial]

/-- The zero-edge case of the main theorem: a one-vertex tree has exactly one
copy per host vertex, even in the empty host. -/
theorem singleton_tree_card_copies (G : SimpleGraph V) :
    (copies (⊥ : SimpleGraph (Fin 1)) G).card = Fintype.card V := by
  classical
  let T : SimpleGraph (Fin 1) := ⊥
  have ht : T.IsTree := SimpleGraph.IsTree.of_subsingleton
  have he (inst : Fintype T.edgeSet) : (@SimpleGraph.edgeFinset _ T inst).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hh : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    simpa [T] using hh
  have hlower := card_copies_ge_edges (Fin 1) T ht G 0 (fun _ => Nat.zero_le _)
  have hlower' : Fintype.card V ≤ (copies T G).card := by
    simpa only [he, pow_zero, Nat.mul_one] using hlower
  let eval : (Fin 1 → V) → V := fun f => f 0
  have heval : Function.Injective eval := by
    intro f g h
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    simpa [eval, hi] using h
  have hupper : (copies T G).card ≤ Fintype.card V := by
    calc
      _ = ((copies T G).image eval).card := (Finset.card_image_of_injective _ heval).symm
      _ ≤ Fintype.card V := by simpa using Finset.card_le_univ ((copies T G).image eval)
  exact Nat.le_antisymm hupper hlower'

/-- A nonempty tree has no labelled copy in the empty host. -/
theorem tree_copies_empty_host (T : SimpleGraph W) (htree : T.IsTree) :
    (copies T (⊥ : SimpleGraph (Fin 0))).card = 0 := by
  classical
  obtain ⟨w⟩ := htree.connected.nonempty
  have h : copies T (⊥ : SimpleGraph (Fin 0)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    exact Fin.elim0 (f w)
  simp [h]

/-- With no fixed roots, the new copy count is exactly the old rooted-copy
API, even when either vertex type is empty. -/
theorem unrooted_api_check (T : SimpleGraph W) (G : SimpleGraph V) (root : W → V) :
    E571Rooted.rootedCopies T G univ root = copies T G :=
  (copies_eq_rootedCopies T G root).symm

/-- Two genuinely different two-edge paths can use the same three host
vertices.  Thus the ordinary family does not require disjoint nonroots or even
different vertex images. -/
theorem triangle_overlapping_path_copies :
    ∃ fs : Fin 2 → (Fin 3 → Fin 3),
      Function.Injective (fun i => graphSignature (SimpleGraph.pathGraph 3) (fs i)) ∧
      vertexImage (fs 0) = vertexImage (fs 1) ∧
      ∀ i, fs i ∈ E571Rooted.rootedCopies (SimpleGraph.pathGraph 3)
        (⊤ : SimpleGraph (Fin 3)) univ id := by
  classical
  let T := SimpleGraph.pathGraph 3
  let sw : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  let fs : Fin 2 → (Fin 3 → Fin 3) := fun i => if i = 0 then id else sw
  have hmap : Sym2.map sw s((0 : Fin 3), (2 : Fin 3)) = s((1 : Fin 3), (2 : Fin 3)) := by
    simp [sw, Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1)]
  have hpath : T.Adj (1 : Fin 3) 2 := by simp [T, SimpleGraph.pathGraph_adj]
  have hnopath : ¬ T.Adj (0 : Fin 3) 2 := by simp [T, SimpleGraph.pathGraph_adj]
  have hmem : s((1 : Fin 3), (2 : Fin 3)) ∈ (graphSignature T id).2 := by
    apply Finset.mem_image.mpr
    refine ⟨s((1 : Fin 3), (2 : Fin 3)), ?_, ?_⟩
    · exact SimpleGraph.mem_edgeFinset.mpr (T.mem_edgeSet.mpr hpath)
    · simp
  have hnot : s((1 : Fin 3), (2 : Fin 3)) ∉ (graphSignature T sw).2 := by
    intro hm
    obtain ⟨edge, hedge, himage⟩ := Finset.mem_image.mp hm
    have hed : edge = s((0 : Fin 3), (2 : Fin 3)) :=
      (Sym2.map.injective sw.injective) (himage.trans hmap.symm)
    subst edge
    exact hnopath (T.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hedge))
  have hneq : graphSignature T id ≠ graphSignature T sw := by
    intro he
    apply hnot
    rw [← he]
    exact hmem
  have hfsinj (i : Fin 2) : Function.Injective (fs i) := by
    fin_cases i
    · simpa [fs] using (Function.injective_id : Function.Injective (id : Fin 3 → Fin 3))
    · simpa [fs] using sw.injective
  refine ⟨fs, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hneq (by simpa [fs] using hij))
    · exact False.elim (hneq (by simpa [fs] using hij.symm))
    · rfl
  · change vertexImage (fs 0) = vertexImage (fs 1)
    simp [fs, vertexImage, Finset.image_univ_equiv]
  · intro i
    apply (E571Rooted.mem_rootedCopies T ⊤ univ id (fs i)).mpr
    refine ⟨hfsinj i, ?_, ?_⟩
    · intro a b hab
      have hne : fs i a ≠ fs i b := fun he => hab.ne (hfsinj i he)
      simpa using hne
    · intro w hw
      exact False.elim (hw (Finset.mem_univ w))

/-- The preceding two overlapping paths actually generate a member of the
finite distinct-subgraph overlap family, contained in the triangle. -/
theorem triangle_contains_two_path_union :
    ∃ K : PackedGraphs (2 * Fintype.card (Fin 3)),
      K ∈ graphDistinctFamily (SimpleGraph.pathGraph 3) ∅ 2 ∧
        K.2.IsContained (⊤ : SimpleGraph (Fin 3)) := by
  obtain ⟨fs, hsig, _, hmem⟩ := triangle_overlapping_path_copies
  have hp : HasGraphDistinctPower (SimpleGraph.pathGraph 3) (⊤ : SimpleGraph (Fin 3))
      (∅ : Finset (Fin 3))ᶜ 2 := by
    refine ⟨id, fs, hsig, ?_⟩
    simpa using hmem
  exact graphDistinctFamily_copy_of_graph_power (SimpleGraph.pathGraph 3)
    (⊤ : SimpleGraph (Fin 3)) ∅ 2 hp

/-- `a=4`, `b=9` instantiates the ordinary distinct-copy family at exponent
`14/9`. -/
theorem canonical_four_nine_example (p : ℕ) :
    (fun n : ℕ => (graphDistinctExtremalNumber
      (tree 4 9 (by decide) (by decide)) (roots 4 5) (p+1) n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^((14 : ℝ)/9)) := by
  have h := canonical_graphDistinctExtremalNumber_isBigO 4 9 (by decide) (by decide) p
  have he : 2 - (4 : ℝ)/9 = (14 : ℝ)/9 := by norm_num
  simpa only [Nat.cast_ofNat, he, show 9-4 = 5 by decide] using h

end E571TreeCount

#print axioms E571TreeCount.card_copies_complete
#print axioms E571TreeCount.path_three_copies_in_complete_five
#print axioms E571TreeCount.singleton_tree_card_copies
#print axioms E571TreeCount.tree_copies_empty_host
#print axioms E571TreeCount.triangle_overlapping_path_copies
#print axioms E571TreeCount.triangle_contains_two_path_union
#print axioms E571TreeCount.canonical_four_nine_example
