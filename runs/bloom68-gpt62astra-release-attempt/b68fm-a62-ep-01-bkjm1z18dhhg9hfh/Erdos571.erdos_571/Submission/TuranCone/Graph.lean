import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The full two-sided cone, with a single new vertex of each color. -/
namespace TuranCone
open SimpleGraph
variable {W : Type*} (H : SimpleGraph W) (c : W → Bool)

/-- Proper coloring by the two Boolean values. -/
def Proper := ∀ ⦃v w⦄, H.Adj v w → c v ≠ c w

lemma Proper.bipartite {c : W → Bool} (hc : Proper H c) : H.IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ if c v then (1 : Fin 2) else 0) ?_⟩
  intro u v h; have := hc h
  cases hu : c u <;> cases hv : c v <;> simp_all

/-- Old vertices retain their color; each pin is labelled by its own color. -/
def coneSide : W ⊕ Bool → Bool := Sum.elim c id

/-- Keep the entire old graph, and join each pin to every opposite-colored
vertex, **including the other pin**. -/
def cone : SimpleGraph (W ⊕ Bool) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr b => c u ≠ b
    | .inr b, .inl v => b ≠ c v
    | .inr b, .inr d => b ≠ d
  symm := ⟨by rintro (u|b) (v|d) h; exact h.symm; all_goals exact Ne.symm h⟩
  loopless := ⟨by rintro (u|b); exact H.irrefl; exact fun h ↦ h rfl⟩

lemma cone_proper (hc : Proper H c) : Proper (cone H c) (coneSide c) := by
  rintro (u|b) (v|d) h; exact hc h; all_goals exact h

/-- The pin-pin edge connects the full cone, even if the old graph was empty. -/
lemma cone_connected : (cone H c).Connected := by
  have pins (b : Bool) : (cone H c).Reachable (.inr b) (.inr false) := by
    cases b; exact .rfl; exact Adj.reachable (G := cone H c) (by decide : true ≠ false)
  have reach (v : W ⊕ Bool) : (cone H c).Reachable v (.inr false) := by
    cases v with
    | inr b => exact pins b
    | inl w =>
      have e : (cone H c).Adj (.inl w) (.inr (!c w)) := by change c w ≠ !c w; cases c w <;> decide
      exact e.reachable.trans (pins _)
  exact ⟨fun u v ↦ (reach u).trans (reach v).symm⟩

/-- A copy of a connected bipartite graph in a bipartite rectangle may
reverse the prescribed parts, but cannot reverse only some components. -/
theorem colors_unique {c d : W → Bool} (hc : Proper H c) (hd : Proper H d)
    (hH : H.Preconnected) : ∃ e : Bool ≃ Bool, ∀ v, d v = e (c v) := by
  classical
  by_cases hall : ∀ v, d v = c v
  · exact ⟨Equiv.refl _, hall⟩
  push Not at hall
  obtain ⟨z, hz⟩ := hall
  let e := Equiv.swap false true
  have start : d z = e (c z) := by cases h : c z <;> cases h' : d z <;> simp_all [e]
  have along {u v} (p : H.Walk u v) : d u = e (c u) → d v = e (c v) := by
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro hh; apply ih
      rw [Bool.eq_not_of_ne (hd h).symm, hh, ← Bool.eq_not_of_ne (e.injective.ne (hc h)).symm]
  exact ⟨e, fun v ↦ (hH z v).elim fun p ↦ along p start⟩

end TuranCone
