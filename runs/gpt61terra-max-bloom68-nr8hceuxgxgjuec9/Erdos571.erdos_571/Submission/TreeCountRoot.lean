import Submission.TreeCountTree

/-!
# Root-fibre pigeonholing

Restrict a labelled copy to the actual root subtype.  Each restriction fibre
is a set of `rootedCopies` as defined in `Submission.RootedEmbedding`; no
assumption of disjoint nonroots is needed, and no root extension is needed when
the host is empty.
-/

open Finset
open scoped Classical

namespace E571TreeCount

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- The restriction to the labelled root vertices, as a genuine tuple. -/
def rootTuple (R : Finset W) (f : W → V) : (↥R → V) := fun w => f w

/-- For any finite pattern graph, uniform rooted-copy bounds imply a total
labelled-copy bound by pigeonholing actual root tuples. -/
theorem card_copies_le_root_fibres (T : SimpleGraph W) (G : SimpleGraph V)
    (R : Finset W) (p : ℕ)
    (hbound : ∀ root : W → V, (E571Rooted.rootedCopies T G Rᶜ root).card ≤ p) :
    (copies T G).card ≤ p * (Fintype.card V)^R.card := by
  classical
  let S := copies T G
  let f : (W → V) → (↥R → V) := rootTuple R
  have hfibre : ∀ t ∈ S.image f, #({g ∈ S | f g = t}) ≤ p := by
    intro t ht
    obtain ⟨root, hroot, rfl⟩ := Finset.mem_image.mp ht
    have hsub : {g ∈ S | f g = f root} ⊆ E571Rooted.rootedCopies T G Rᶜ root := by
      intro g hg
      obtain ⟨hcopy, heq⟩ := Finset.mem_filter.mp hg
      obtain ⟨hinj, hadj⟩ := (mem_copies T G g).mp hcopy
      apply (E571Rooted.mem_rootedCopies T G Rᶜ root g).mpr
      refine ⟨hinj, hadj, ?_⟩
      intro w hw
      have hwR : w ∈ R := by simpa using hw
      exact congrFun heq ⟨w, hwR⟩
    exact (Finset.card_le_card hsub).trans (hbound root)
  have hcount := Finset.card_le_mul_card_image S p hfibre
  have himage : #(S.image f) ≤ (Fintype.card V)^R.card := by
    calc
      #(S.image f) ≤ Fintype.card (↥R → V) := by
        simpa using Finset.card_le_univ (S.image f)
      _ = (Fintype.card V)^R.card := by simp
  exact hcount.trans (Nat.mul_le_mul_left p himage)

/-- The standard Bukh–Conlon minimum-degree/root-fibre inequality, valid for
all finite trees, all root sets (including the empty root set), and all finite
hosts (including the empty host). -/
theorem min_degree_root_fibre_bound (T : SimpleGraph W) (htree : T.IsTree)
    (G : SimpleGraph V) (d : ℕ) (hmin : ∀ v, d ≤ G.degree v)
    (R : Finset W) (p : ℕ)
    (hbound : ∀ root : W → V, (E571Rooted.rootedCopies T G Rᶜ root).card ≤ p) :
    Fintype.card V * (d - Fintype.card W)^T.edgeFinset.card ≤
      p * (Fintype.card V)^R.card :=
  (card_copies_ge W T htree G d hmin).trans (card_copies_le_root_fibres T G R p hbound)

/-- The sharper version subtracts the tree's number of edges rather than its
number of vertices. -/
theorem min_degree_root_fibre_bound_edges (T : SimpleGraph W) (htree : T.IsTree)
    (G : SimpleGraph V) (d : ℕ) (hmin : ∀ v, d ≤ G.degree v)
    (R : Finset W) (p : ℕ)
    (hbound : ∀ root : W → V, (E571Rooted.rootedCopies T G Rᶜ root).card ≤ p) :
    Fintype.card V * (d - T.edgeFinset.card)^T.edgeFinset.card ≤
      p * (Fintype.card V)^R.card :=
  (card_copies_ge_edges W T htree G d hmin).trans
    (card_copies_le_root_fibres T G R p hbound)

/-- If there are no `p+1` distinct labelled copies with the same roots, each
fibre contains at most `p` copies.  Overlaps away from the roots are arbitrary. -/
theorem root_fibres_le_of_no_power (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) (hfree : ¬ E571Rooted.HasRootedPower T G U (p+1)) :
    ∀ root : W → V, (E571Rooted.rootedCopies T G U root).card ≤ p := by
  classical
  intro root
  by_contra hnot
  have hsize : Fintype.card (Fin (p+1)) ≤
      Fintype.card ↥(E571Rooted.rootedCopies T G U root) := by
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  let e : Fin (p+1) ↪ ↥(E571Rooted.rootedCopies T G U root) :=
    (Function.Embedding.nonempty_of_card_le hsize).some
  let fs : Fin (p+1) → (W → V) := fun i => (e i).1
  have hinj : Function.Injective fs := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  exact hfree ⟨root, fs, hinj, fun i => (e i).2⟩

/-- Equivalent, in the existing rooted-embedding vocabulary, to saying that
all root fibres have size at most `p`. -/
theorem no_power_iff_root_fibres_le (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) :
    (¬ E571Rooted.HasRootedPower T G U (p+1)) ↔
      ∀ root : W → V, (E571Rooted.rootedCopies T G U root).card ≤ p :=
  ⟨root_fibres_le_of_no_power T G U p,
    E571Rooted.no_rootedPower_of_card_bound T G U p⟩

/-- Pigeonholing reformulated as a genuinely graph-copy-free assertion. -/
theorem min_degree_no_power_bound (T : SimpleGraph W) (htree : T.IsTree)
    (G : SimpleGraph V) (d : ℕ) (hmin : ∀ v, d ≤ G.degree v)
    (R : Finset W) (p : ℕ) (hfree : ¬ E571Rooted.HasRootedPower T G Rᶜ (p+1)) :
    Fintype.card V * (d - Fintype.card W)^T.edgeFinset.card ≤
      p * (Fintype.card V)^R.card :=
  min_degree_root_fibre_bound T htree G d hmin R p
    (root_fibres_le_of_no_power T G Rᶜ p hfree)

end E571TreeCount

#print axioms E571TreeCount.card_copies_le_root_fibres
#print axioms E571TreeCount.min_degree_root_fibre_bound
#print axioms E571TreeCount.root_fibres_le_of_no_power
#print axioms E571TreeCount.min_degree_no_power_bound
