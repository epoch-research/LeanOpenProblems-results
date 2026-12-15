import Submission.Erdos548StarTargetTree

/-! A rich-root criterion for a star of stars when its selected stems are
independent.  The host set of leaves can overlap the stem set. -/
open Finset SimpleGraph Erdos548StarMajorization Erdos548StarLeafHall
open Erdos548StarIncidence
open scoped Classical BigOperators
namespace Erdos548StarIndependent
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- A rich root and independent, pairwise-distinct stems give an actual
injective non-induced copy. This allows the leaf set to overlap the stem set. -/
theorem star_of_stars_of_rich_independent {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (B : Finset W) (b : W) (hb : b ∈ B)
    (p : ℕ) (r : ℕ → ℕ) (f : Fin p → W) (hfinj : Function.Injective f)
    (hstem : ∀ i, G.Adj b (f i))
    (hrich : ∀ i : Fin p, branchTail r p i.val < (B.filter (G.Adj (f i))).card)
    (hind : ∀ i j, ¬ G.Adj (f i) (f j)) :
    ∃ copy : (target p r).Copy G, copy (Erdos548StarIncidence.center p r) = b ∧
      (∀ i, copy (stem p r i) = f i) := by
  classical
  obtain ⟨g,hginj,hg⟩ := allocate_star_leaves G B b hb p r f hstem hrich
  have hfg : ∀ i z, f i ≠ g z := by
    intro i z he
    have hadj := (hg z).2.2
    rw [← he] at hadj
    exact hind z.1 i hadj
  have hsum : Function.Injective (Sum.elim f g) := hfinj.sumElim hginj hfg
  have hbsum : ∀ z : Fin p ⊕ Leaf p r, b ≠ Sum.elim f g z := by
    intro z
    cases z with
    | inl i => exact (hstem i).ne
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
        exact congrArg some (hsum hh)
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
  exact ⟨copy,rfl,fun _ => rfl⟩

#print axioms star_of_stars_of_rich_independent
end Erdos548StarIndependent
