import Submission.ThetaFamilyApexCounting

/-!
# Selection from a small global bad-pair count

The relation on the candidate set can have highly nonuniform degrees.
The lemma below needs only a bound for the *total* number of ordered bad
pairs, not a locally bounded conflict graph.  It is the deterministic
Turán form of the path-sampling step used in robust theta arguments.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictSelectionAverage

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The finite set of ordered bad pairs, including diagonal pairs. -/
noncomputable def badPairs (B : A → A → Prop) : Finset (A × A) :=
  univ.filter fun ab => B ab.1 ab.2

/-- The graph on candidates in which edges are good, distinct pairs. -/
noncomputable def goodGraph (B : A → A → Prop) (hsym : Std.Symm B) : SimpleGraph A where
  Adj a b := a ≠ b ∧ ¬ B a b
  symm := ⟨by
    intro a b hab
    exact ⟨hab.1.symm, fun h => hab.2 (hsym.symm _ _ h)⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

/-- If all diagonal pairs are declared bad, the good ordered pairs and
bad ordered pairs partition the entire square. -/
theorem ordered_good_add_bad (B : A → A → Prop) (hsym : Std.Symm B)
    (hdiag : ∀ a, B a a) :
    2*(goodGraph B hsym).edgeFinset.card + (badPairs B).card = (Fintype.card A)^2 := by
  classical
  let H := goodGraph B hsym
  have hbad : ((univ : Finset (A × A)).filter fun ab => ¬ H.Adj ab.1 ab.2) =
      badPairs B := by
    ext ⟨a,b⟩
    by_cases hab : a = b
    · subst b
      simp [H, goodGraph, badPairs, hdiag a]
    · simp [H, goodGraph, badPairs, hab]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (A × A)))
    (fun ab => H.Adj ab.1 ab.2)
  rw [E571ThetaFamilyApex.ordered_adjacent_pairs H, hbad] at h
  simpa only [Finset.card_univ, Fintype.card_prod, pow_two] using h

/-- A small total number of bad ordered pairs forces `p` distinct candidates
with every pair good.  No maximum-degree bound is assumed. -/
theorem exists_pairwise_good_of_few_bad (B : A → A → Prop) (hsym : Std.Symm B)
    (hdiag : ∀ a, B a a) (p : ℕ) (hp : 2 ≤ p)
    (hfew : (p-1)*(badPairs B).card < (Fintype.card A)^2) :
    ∃ f : Fin p → A, Function.Injective f ∧
      ∀ i j, i ≠ j → ¬ B (f i) (f j) := by
  classical
  let H := goodGraph B hsym
  have hpart : 2*H.edgeFinset.card + (badPairs B).card = (Fintype.card A)^2 :=
    ordered_good_add_bad B hsym hdiag
  have hnotfree : ¬ H.CliqueFree p := by
    intro hfree
    let r := p-1
    have hr : 0 < r := by dsimp [r]; omega
    have hrp : r+1 = p := by dsimp [r]; omega
    have hfree' : H.CliqueFree (r+1) := hrp ▸ hfree
    have hT := E571ThetaFamilyApex.cliqueFree_mul_edges_le H r hr hfree'
    have hpart' := congrArg (fun z : ℕ => r*z) hpart
    have hrsub : r-1+1 = r := Nat.sub_add_cancel hr
    dsimp [r] at hpart' hT hrsub
    nlinarith
  have hcopy : (completeGraph (Fin p)).IsContained H :=
    (SimpleGraph.not_cliqueFree_iff_top_isContained p).mp hnotfree
  obtain ⟨f⟩ := hcopy
  refine ⟨f, f.injective, ?_⟩
  intro i j hij
  have hadj : H.Adj (f i) (f j) := f.toHom.map_adj (by simpa using hij)
  exact hadj.2

end E571ConflictSelectionAverage
