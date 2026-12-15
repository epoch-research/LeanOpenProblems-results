import Submission.RootedPowerPadding

/-!
# Sharpness checks and small examples

These examples verify two logically important restrictions: with all
vertices rooted the fibre criterion cannot exclude powers of order at least
2, and a single-power-free host need not be free of the whole overlap
family.  In the second example the pattern is an edge and the host is a
triangle: the two overlapping edges form a family member, but there is no
copy of the disjoint 2-edge matching.
-/

open Finset
open scoped Classical
open E571TreeCount

namespace E571RootedPowerExamples

open E571RootedPower

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- If every pattern vertex is a root, prescribing the tuple determines at
most one labelled copy. -/
theorem allRoots_tupleCopies_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) (G : SimpleGraph V) (root : Root (∅ : Finset W) → V) :
    (tupleCopies T G ∅ root).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro f hf g hg
  apply SimpleGraph.Copy.ext
  intro w
  have hf' := (mem_tupleCopies T G ∅ root f).mp hf ⟨w, by simp⟩
  have hg' := (mem_tupleCopies T G ∅ root g).mp hg ⟨w, by simp⟩
  exact hf'.trans hg'.symm

/-- With no nonroots, the folding map is injective. -/
theorem allRoots_fold_injective (p : ℕ) :
    Function.Injective (fold (∅ : Finset W) p) := by
  intro x y hxy
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      apply congrArg Sum.inl
      apply Subtype.ext
      exact hxy
    | inr y =>
      exact (Finset.notMem_empty y.2.val y.2.property).elim
  | inr x =>
    exact (Finset.notMem_empty x.2.val x.2.property).elim

/-- The nonroot side condition in the strict-fibre theorem is necessary for
`p ≥ 2`: this is a counterexample for *every* finite pattern, with the host
chosen to be the pattern itself. -/
theorem allRoots_bound_does_not_forbid_power (T : SimpleGraph W) (p : ℕ) (hp : 1 < p) :
    (∀ root : Root (∅ : Finset W) → W, (tupleCopies T T ∅ root).card < p) ∧
      ¬ (graph T ∅ p).Free T := by
  constructor
  · intro root
    have hc := allRoots_tupleCopies_card_le_one T T root
    omega
  · intro hfree
    exact hfree ⟨⟨foldHom T ∅ p, allRoots_fold_injective p⟩⟩

/-- A concrete four-vertex power: an edge with one root, raised to the third
power, has one shared root and three distinct nonroots. -/
theorem three_edge_star_vertex_count :
    Fintype.card (Vertex ({1} : Finset (Fin 2)) 3) = 4 := by
  rw [vertex_card]
  simp

/-- `K₃` is free of the disjoint two-edge power of `K₂`, but it contains a
member of the exact overlap family: two overlapping distinct edge copies.
Thus family-freeness cannot be inferred from single-power-freeness. -/
theorem power_free_but_not_graphDistinctFamily_free :
    (graph (⊤ : SimpleGraph (Fin 2)) (univ : Finset (Fin 2)) 2).Free
        (⊤ : SimpleGraph (Fin 3)) ∧
      ∃ K ∈ graphDistinctFamily (⊤ : SimpleGraph (Fin 2)) ∅ 2,
        K.2.IsContained (⊤ : SimpleGraph (Fin 3)) := by
  classical
  constructor
  · rintro ⟨g⟩
    have hsize : Fintype.card (Vertex (univ : Finset (Fin 2)) 2) = 4 := by
      rw [vertex_card]
      simp
    have hc := Fintype.card_le_of_injective
      (g : Vertex (univ : Finset (Fin 2)) 2 → Fin 3) g.injective
    rw [hsize, Fintype.card_fin] at hc
    omega
  · let fs (i : Fin 2) : Fin 2 → Fin 3 :=
      if i = 0 then Fin.castSucc else Fin.succ
    have hfinj (i : Fin 2) : Function.Injective (fs i) := by
      fin_cases i
      · simpa [fs] using (Fin.castSucc_injective 2)
      · simpa [fs] using (Fin.succ_injective 2)
    have hdiff : vertexImage (fs 0) ≠ vertexImage (fs 1) := by
      intro heq
      have hm : (0 : Fin 3) ∈ vertexImage (fs 0) := by
        apply Finset.mem_image.mpr
        exact ⟨0, Finset.mem_univ _, by simp [fs]⟩
      rw [heq] at hm
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
      have hx' : (Fin.succ x : Fin 3) = 0 := by simpa [fs] using hx
      exact Fin.succ_ne_zero x hx'
    have himages : Function.Injective (fun i => vertexImage (fs i)) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hdiff hij).elim
      · exact (hdiff hij.symm).elim
      · rfl
    have hcopy (i : Fin 2) : fs i ∈ E571Rooted.rootedCopies
        (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) univ (fun _ => 0) := by
      apply (E571Rooted.mem_rootedCopies _ _ _ _ _).mpr
      refine ⟨hfinj i, ?_, ?_⟩
      · intro a b hab
        exact (SimpleGraph.top_adj _ _).mpr ((hfinj i).ne hab.ne)
      · intro w hw
        exact (hw (Finset.mem_univ w)).elim
    have hpower : HasVertexDistinctPower (⊤ : SimpleGraph (Fin 2))
        (⊤ : SimpleGraph (Fin 3)) (univ : Finset (Fin 2)) 2 :=
      ⟨fun _ => 0, fs, himages, hcopy⟩
    apply graphDistinctFamily_copy_of_vertex_power
      (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) ∅ 2
    simpa using hpower

end E571RootedPowerExamples
