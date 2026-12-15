import Submission.ConflictSelectionAverage

/-!
# Averaging good pairs over fibers

A global bound on bad ordered pairs can be averaged over a finite endpoint
map.  The total and bad-pair counts are sums over fibers, so the result
makes no maximum-degree assumption on the candidate conflict graph.  This
is the deterministic averaging step used when pairs of equal-endpoint walks
are viewed as closed even walks.
-/

open Finset
open scoped Classical

namespace E571ConflictFiberAverage

open E571ConflictSelectionAverage

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]

/-- Candidates in a given endpoint fiber. -/
abbrev Fiber (endpoint : A → B) (b : B) := {a : A // endpoint a = b}

/-- Number of ordered equal-endpoint pairs, grouped by endpoint. -/
noncomputable def totalPairs (endpoint : A → B) : ℕ :=
  ∑ b : B, (Fintype.card (Fiber endpoint b))^2

/-- Number of bad ordered equal-endpoint pairs, grouped by endpoint. -/
noncomputable def badFiberPairs (endpoint : A → B) (Bad : A → A → Prop) : ℕ :=
  ∑ b : B, (badPairs (fun a c : Fiber endpoint b => Bad a.val c.val)).card

/-- If the global bad-pair ratio is smaller than `1/(p-1)`, one endpoint
fiber contains `p` different candidates with no bad pair.  This is an exact
finite statement; no density-dependent estimate is assumed or hidden. -/
theorem exists_good_fiber_of_few_bad (endpoint : A → B) (Bad : A → A → Prop)
    (hsym : Std.Symm Bad) (hdiag : ∀ a, Bad a a) (p : ℕ) (hp : 2 ≤ p)
    (hfew : (p-1) * badFiberPairs endpoint Bad < totalPairs endpoint) :
    ∃ b : B, ∃ f : Fin p → A, Function.Injective f ∧
      (∀ i, endpoint (f i) = b) ∧ (∀ i j, i ≠ j → ¬ Bad (f i) (f j)) := by
  classical
  have hfiber : ∃ b : B,
      (p-1) * (badPairs (fun a c : Fiber endpoint b => Bad a.val c.val)).card <
        (Fintype.card (Fiber endpoint b))^2 := by
    by_contra hn
    push_neg at hn
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset B))
      (fun b _ => hn b)
    have hle : totalPairs endpoint ≤ (p-1) * badFiberPairs endpoint Bad := by
      simpa only [totalPairs, badFiberPairs, Finset.mul_sum] using hsum
    exact (not_lt_of_ge hle) hfew
  obtain ⟨b, hb⟩ := hfiber
  let BB : Fiber endpoint b → Fiber endpoint b → Prop := fun a c => Bad a.val c.val
  have hBB : Std.Symm BB := ⟨fun a c h => hsym.symm _ _ h⟩
  have hdiagBB : ∀ a, BB a a := fun a => hdiag a.val
  obtain ⟨f, hf, hgood⟩ := exists_pairwise_good_of_few_bad BB hBB hdiagBB p hp hb
  refine ⟨b, fun i => (f i).val, ?_, ?_, ?_⟩
  · intro i j h
    exact hf (Subtype.ext h)
  · intro i
    exact (f i).property
  · intro i j hij
    exact hgood i j hij

end E571ConflictFiberAverage
