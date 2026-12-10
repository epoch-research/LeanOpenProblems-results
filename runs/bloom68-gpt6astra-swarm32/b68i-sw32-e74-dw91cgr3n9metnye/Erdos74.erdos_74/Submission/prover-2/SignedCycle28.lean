import FormalConjecturesUtil

/-! # Short signed closed walks contain short signed cycles

This module extracts a nonzero mod-two signature on a simple cycle from a
nonzero closed walk, without increasing its length.
-/

namespace Erdos74Signed

open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The mod-two sum of an undirected edge signature along a walk. -/
def walkParity (w : Sym2 V → ZMod 2) {a b : V} (p : G.Walk a b) : ZMod 2 :=
  (p.edges.map w).sum

@[simp] theorem walkParity_nil (w : Sym2 V → ZMod 2) (a : V) :
    walkParity w (SimpleGraph.Walk.nil : G.Walk a a) = 0 := by
  simp [walkParity]

@[simp] theorem walkParity_cons (w : Sym2 V → ZMod 2) {a b c : V}
    (h : G.Adj a b) (p : G.Walk b c) :
    walkParity w (p.cons h) = w s(a, b) + walkParity w p := by
  simp [walkParity]

@[simp] theorem walkParity_append (w : Sym2 V → ZMod 2) {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) :
    walkParity w (p.append q) = walkParity w p + walkParity w q := by
  simp [walkParity]

@[simp] theorem walkParity_reverse (w : Sym2 V → ZMod 2) {a b : V}
    (p : G.Walk a b) : walkParity w p.reverse = walkParity w p := by
  simp [walkParity, List.map_reverse]

@[simp] theorem walkParity_copy (w : Sym2 V → ZMod 2) {a b a' b' : V}
    (p : G.Walk a b) (ha : a = a') (hb : b = b') :
    walkParity w (p.copy ha hb) = walkParity w p := by
  subst_vars
  rfl

@[simp] theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  have h : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  rw [← two_mul, h, zero_mul]

/-- Backtracks and trivial walks have zero signature parity. -/
theorem walkParity_eq_zero_of_length_lt_three (w : Sym2 V → ZMod 2)
    {a : V} (p : G.Walk a a) (hp : p.length < 3) : walkParity w p = 0 := by
  cases p with
  | nil => simp
  | @cons a b a h q =>
    cases q with
    | nil => exact (G.irrefl h).elim
    | @cons b c a k r =>
      cases r with
      | nil => simp [Sym2.eq_swap]
      | cons l s => simp only [SimpleGraph.Walk.length_cons] at hp; omega

/-- A nonzero closed-walk signature is already nonzero on a simple cycle no longer than it. -/
theorem exists_cycle_nonzero_of_walkParity_ne_zero (w : Sym2 V → ZMod 2)
    {a : V} (p : G.Walk a a) (hp : walkParity w p ≠ 0) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length ≤ p.length ∧ walkParity w c ≠ 0 := by
  classical
  suffices main : ∀ n : ℕ, ∀ (a : V) (p : G.Walk a a), p.length = n →
      walkParity w p ≠ 0 →
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length ≤ p.length ∧ walkParity w c ≠ 0 from
    main p.length a p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a p hn hp
    cases p with
    | nil => simp at hp
    | @cons a b a hab q =>
      by_cases hq : q.IsPath
      · refine ⟨a, q.cons hab, ?_, le_rfl, hp⟩
        apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        refine ⟨by simpa using hq, ?_⟩
        by_contra hlen
        exact hp (walkParity_eq_zero_of_length_lt_three w (q.cons hab) (by omega))
      · rw [SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil] at hq
        push Not at hq
        obtain ⟨v, r, hrs, hrnil⟩ := hq
        obtain ⟨q₁, q₂, hsplit⟩ := hrs
        have hrpos : 0 < r.length := by
          by_contra h
          exact hrnil (SimpleGraph.Walk.length_eq_zero_iff.mp (by omega))
        have hn' : q₁.length + r.length + q₂.length + 1 = n := by
          simpa [hsplit, SimpleGraph.Walk.length_append] using hn
        by_cases hr : walkParity w r = 0
        · let p' : G.Walk a a := (q₁.append q₂).cons hab
          have hp' : walkParity w p' ≠ 0 := by
            simpa [p', hsplit, hr, add_assoc] using hp
          obtain ⟨v, c, hc, hcl, hcp⟩ :=
            ih p'.length (by simp only [p', SimpleGraph.Walk.length_cons,
              SimpleGraph.Walk.length_append]; omega) a p' rfl hp'
          refine ⟨v, c, hc, ?_, hcp⟩
          simp only [p', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append] at hcl
          simp only [SimpleGraph.Walk.length_cons]
          have : q.length = q₁.length + r.length + q₂.length := by
            simp [hsplit]
          omega
        · obtain ⟨v', c, hc, hcl, hcp⟩ := ih r.length (by omega) v r rfl hr
          refine ⟨v', c, hc, ?_, hcp⟩
          omega

/-- Vanishing on the short simple cycles implies vanishing on all short closed walks. -/
theorem walkParity_eq_zero_of_short_cycles (w : Sym2 V → ZMod 2) (L : ℕ)
    (hcycles : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≤ L → walkParity w c = 0)
    {a : V} (p : G.Walk a a) (hp : p.length ≤ L) : walkParity w p = 0 := by
  by_contra h
  obtain ⟨v, c, hc, hcl, hcp⟩ := exists_cycle_nonzero_of_walkParity_ne_zero w p h
  exact hcp (hcycles v c hc (hcl.trans hp))

end Erdos74Signed

