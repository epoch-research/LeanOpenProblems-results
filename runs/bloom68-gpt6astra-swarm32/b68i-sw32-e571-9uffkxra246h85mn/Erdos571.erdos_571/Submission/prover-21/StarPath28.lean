import Submission.PathCounting

/-!
# The length-one case of path-to-star extraction

A fixed-start family of one-edge paths has distinct terminal vertices. This
handles the zero-remainder case in anchored-subdivision path constructions.
-/

namespace Erdos571.StarPath28

open Finset

variable {V : Type*}

/-- An ordered one-edge vector is determined by its fixed start and endpoint. -/
lemma endpoint_injOn {u : V} {P : Finset (Fin 2 → V)}
    (hstart : ∀ p ∈ P, p 0 = u) :
    Set.InjOn (fun p : Fin 2 → V => p 1) (P : Set (Fin 2 → V)) := by
  intro p hp q hq he
  funext i
  fin_cases i
  · exact (hstart p hp).trans (hstart q hq).symm
  · exact he

/-- Select exactly `Q` distinct terminal vertices while retaining a path
witness from the original family for each selected vertex. No finiteness of
the host or degree bound is required. -/
theorem exists_star (G : SimpleGraph V) (u : V)
    (P : Finset (Fin 2 → V)) (Q : ℕ)
    (hstart : ∀ p ∈ P, p 0 = u)
    (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p)
    (hcard : Q ≤ P.card) :
    ∃ c : Fin Q ↪ V, (∀ i, G.Adj u (c i)) ∧
      ∀ i, ∃ p ∈ P, p 0 = u ∧ p 1 = c i := by
  classical
  obtain ⟨S, hSP, hS⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin Q ≃ S := (Finset.equivFinOfCardEq hS).symm
  let c : Fin Q ↪ V :=
    ⟨fun i => (e i).1 1, by
      intro i j hij
      apply e.injective
      apply Subtype.ext
      exact endpoint_injOn hstart (hSP (e i).2) (hSP (e j).2) hij⟩
  refine ⟨c, ?_, ?_⟩
  · intro i
    have hi := hwalk (e i).1 (hSP (e i).2) 0
    change G.Adj u ((e i).1 1)
    simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one,
      hstart (e i).1 (hSP (e i).2)] using hi
  · intro i
    exact ⟨(e i).1, hSP (e i).2, hstart (e i).1 (hSP (e i).2), rfl⟩

/-- The selected star preserves endpoint membership in any prescribed set. -/
theorem exists_star_to (G : SimpleGraph V) (u : V)
    (P : Finset (Fin 2 → V)) (Q : ℕ) (Y : Set V)
    (hstart : ∀ p ∈ P, p 0 = u)
    (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p)
    (hend : ∀ p ∈ P, p 1 ∈ Y)
    (hcard : Q ≤ P.card) :
    ∃ c : Fin Q ↪ V, (∀ i, G.Adj u (c i)) ∧
      (∀ i, c i ∈ Y) ∧
      (∀ i, c i ≠ u) ∧
      ∀ i, ∃ p ∈ P, p 0 = u ∧ p 1 = c i := by
  obtain ⟨c, hc, hwitness⟩ := exists_star G u P Q hstart hwalk hcard
  refine ⟨c, hc, ?_, ?_, hwitness⟩
  · intro i
    obtain ⟨p, hp, _, he⟩ := hwitness i
    rw [← he]
    exact hend p hp
  · intro i
    exact (hc i).ne.symm

/-- An arbitrary forbidden set may be retained during star extraction. -/
theorem exists_star_to_avoiding (G : SimpleGraph V) (u : V)
    (P : Finset (Fin 2 → V)) (Q : ℕ) (Y Z : Set V)
    (hstart : ∀ p ∈ P, p 0 = u)
    (hwalk : ∀ p ∈ P, PathCounting.IsWalk G p)
    (hend : ∀ p ∈ P, p 1 ∈ Y)
    (havoid : ∀ p ∈ P, ∀ i, p i ∉ Z)
    (hcard : Q ≤ P.card) :
    ∃ c : Fin Q ↪ V, (∀ i, G.Adj u (c i)) ∧
      (∀ i, c i ∈ Y) ∧ (∀ i, c i ∉ Z) ∧
      ∀ i, ∃ p ∈ P, p 0 = u ∧ p 1 = c i := by
  obtain ⟨c, hc, hy, _, hwitness⟩ :=
    exists_star_to G u P Q Y hstart hwalk hend hcard
  refine ⟨c, hc, hy, ?_, hwitness⟩
  intro i
  obtain ⟨p, hp, _, he⟩ := hwitness i
  rw [← he]
  exact havoid p hp 1

end Erdos571.StarPath28
