import Submission.Erdos548StarLeafHall

/-! A graph-level one-sided incidence theorem for all star-of-stars targets.
The ambient graph may have arbitrary extra edges.  This is a partial theorem,
not a proof of unrestricted Erdős--Sós. -/
open Finset SimpleGraph Erdos548BipartiteGeneral Erdos548StarMajorization
open Erdos548StarRichIncidence Erdos548StarLeafHall
open scoped Classical BigOperators
namespace Erdos548StarIncidence
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- One root, p branch vertices, and r_i leaves at branch i. -/
abbrev Leaf (p : ℕ) (r : ℕ → ℕ) := Σ i : Fin p, Fin (r i.val)
abbrev Vertices (p : ℕ) (r : ℕ → ℕ) := Option (Fin p ⊕ Leaf p r)
def center (p : ℕ) (r : ℕ → ℕ) : Vertices p r := none
def stem (p : ℕ) (r : ℕ → ℕ) (i : Fin p) : Vertices p r := some (Sum.inl i)
def leaf (p : ℕ) (r : ℕ → ℕ) (z : Leaf p r) : Vertices p r := some (Sum.inr z)

/-- The root is adjacent to every stem, and stem i is adjacent to its r_i
leaves. The graph is non-induced when embedded into a host. -/
def target (p : ℕ) (r : ℕ → ℕ) : SimpleGraph (Vertices p r) :=
  SimpleGraph.fromRel fun x y =>
    (x = center p r ∧ ∃ i, y = stem p r i) ∨
    (∃ z : Leaf p r, x = stem p r z.1 ∧ y = leaf p r z)

noncomputable instance (p : ℕ) (r : ℕ → ℕ) : DecidableRel (target p r).Adj := by
  unfold target
  infer_instance

theorem center_stem_adj (p : ℕ) (r : ℕ → ℕ) (i : Fin p) :
    (target p r).Adj (center p r) (stem p r i) := by
  simp [target,center,stem]

theorem stem_leaf_adj (p : ℕ) (r : ℕ → ℕ) (z : Leaf p r) :
    (target p r).Adj (stem p r z.1) (leaf p r z) := by
  change _ ∧ ((_ ∨ _) ∨ (_ ∨ _))
  exact ⟨by simp [stem,leaf],Or.inl (Or.inr ⟨z,rfl,rfl⟩)⟩

/-- The actual host vertex map from a rich root, distinct stems and leaves. -/
def hostMap {W : Type} (p : ℕ) (r : ℕ → ℕ) (b : W)
    (f : Fin p → W) (g : Leaf p r → W) : Vertices p r → W :=
  fun z => z.elim b (Sum.elim f g)

/-- A one-sided edge count and a one-sided minimum degree force every
star-of-stars with the displayed branch sizes.  The p stems are in A; the
root and all leaves are in B. The branch sequence can be ordered decreasingly
without changing the isomorphism class of the target. -/
theorem star_of_stars_incidence {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W)
    (p : ℕ) (r : ℕ → ℕ)
    (hdis : Disjoint A B)
    (hsorted : ∀ i j, i ≤ j → j < p → r j ≤ r i)
    (hmin : ∀ b ∈ B, p ≤ (A.filter (G.Adj b)).card)
    (hdense : (branchPrefix r p)*A.card < cross G A B) :
    ∃ copy : (target p r).Copy G,
      copy (center p r) ∈ B ∧ (∀ i, copy (stem p r i) ∈ A) ∧
      (∀ z, copy (leaf p r z) ∈ B) := by
  classical
  obtain ⟨b,hb,f,hfinj,hf⟩ := incidence_rich_branch_sequence G A B p r hsorted hmin hdense
  have hstem : ∀ i, G.Adj b (f i) := fun i => (hf i).2.1
  have hrich : ∀ i : Fin p, branchTail r p i.val < (B.filter (G.Adj (f i))).card :=
    fun i => (hf i).2.2
  obtain ⟨g,hginj,hg⟩ := allocate_star_leaves G B b hb p r f hstem hrich
  have hfg : ∀ i z, f i ≠ g z := by
    intro i z he
    have hgB : g z ∈ B := (hg z).1
    have hfB : f i ∈ B := by simpa [he] using hgB
    exact Finset.disjoint_left.mp hdis (hf i).1 hfB
  have hsum : Function.Injective (Sum.elim f g) := hfinj.sumElim hginj hfg
  have hbsum : ∀ z : Fin p ⊕ Leaf p r, b ≠ Sum.elim f g z := by
    intro z
    cases z with
    | inl i =>
      intro he
      have hbA : b ∈ A := by simpa [he] using (hf i).1
      exact Finset.disjoint_left.mp hdis hbA hb
    | inr z => exact Ne.symm (hg z).2.1
  let F : Vertices p r → W := hostMap p r b f g
  have hF : Function.Injective F := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        have hh : b = Sum.elim f g y := he
        exact (hbsum y hh).elim
    | some x =>
      cases y with
      | none =>
        have hh : b = Sum.elim f g x := he.symm
        exact (hbsum x hh).elim
      | some y =>
        have hh : Sum.elim f g x = Sum.elim f g y := he
        have hxy := hsum hh
        exact congrArg some hxy
  have hpres : ∀ x y, (target p r).Adj x y → G.Adj (F x) (F y) := by
    intro x y hxy
    change x ≠ y ∧ ((_ ∨ _) ∨ (_ ∨ _)) at hxy
    rcases hxy.2 with h | h
    · rcases h with ⟨rfl,i,rfl⟩ | ⟨z,rfl,rfl⟩
      · exact hstem i
      · exact (hg z).2.2
    · rcases h with ⟨rfl,i,rfl⟩ | ⟨z,rfl,rfl⟩
      · exact (hstem i).symm
      · exact (hg z).2.2.symm
  let copy : (target p r).Copy G := ⟨⟨F,fun {x y} hxy => hpres x y hxy⟩,hF⟩
  refine ⟨copy,?_,?_,?_⟩
  · exact hb
  · intro i; exact (hf i).1
  · intro z; exact (hg z).1

/-- Ordinary non-induced containment form. -/
theorem star_of_stars_contains {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (A B : Finset W)
    (p : ℕ) (r : ℕ → ℕ)
    (hdis : Disjoint A B)
    (hsorted : ∀ i j, i ≤ j → j < p → r j ≤ r i)
    (hmin : ∀ b ∈ B, p ≤ (A.filter (G.Adj b)).card)
    (hdense : (branchPrefix r p)*A.card < cross G A B) :
    (target p r).IsContained G := by
  obtain ⟨copy,_,_,_⟩ := star_of_stars_incidence G A B p r hdis hsorted hmin hdense
  exact ⟨copy⟩

#print axioms center_stem_adj
#print axioms stem_leaf_adj
#print axioms star_of_stars_incidence
#print axioms star_of_stars_contains
end Erdos548StarIncidence
