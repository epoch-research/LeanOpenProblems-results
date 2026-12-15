import Submission.RootedPower

/-!
# Universal-vertex densification

A fixed two-colouring of the original graph specifies the two sides.  We
adjoin `t` labelled vertices on each side; each new vertex is joined to every
vertex on the opposite side, including the new vertices there.  Original
edges are left unchanged.  Copies and containment here are non-induced.
-/

open SimpleGraph Finset
open scoped Classical

namespace E571Densification

universe u
variable {W : Type u}

/-- Vertices of `F(t)`; `false` and `true` label the new sides. -/
abbrev Vertex (W : Type u) (t : ℕ) := W ⊕ (Bool × Fin t)

/-- The inherited side of a vertex in the extension. -/
def side (c : W → Bool) {t : ℕ} : Vertex W t → Bool
  | .inl w => c w
  | .inr z => z.1

/-- Add `t` universal vertices on each side and all edges between the two
new sides.  Old-to-old adjacency is exactly that of `F`. -/
def graph (F : SimpleGraph W) (c : W → Bool) (t : ℕ) : SimpleGraph (Vertex W t) where
  Adj x y := match x, y with
    | .inl u, .inl v => F.Adj u v
    | .inl u, .inr (b, _) => c u ≠ b
    | .inr (b, _), .inl u => b ≠ c u
    | .inr (b, _), .inr (b', _) => b ≠ b'
  symm := ⟨by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact h.symm
      | inr y => exact h.symm
    | inr x =>
      cases y with
      | inl y => exact h.symm
      | inr y => exact h.symm⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl x => exact F.loopless.irrefl x
    | inr x => exact fun h => h rfl⟩

@[simp] theorem adj_old_old (F : SimpleGraph W) (c : W → Bool) (t : ℕ) (x y : W) :
    (graph F c t).Adj (.inl x) (.inl y) ↔ F.Adj x y := Iff.rfl

@[simp] theorem adj_old_new (F : SimpleGraph W) (c : W → Bool) (t : ℕ)
    (x : W) (b : Bool) (i : Fin t) :
    (graph F c t).Adj (.inl x) (.inr (b,i)) ↔ c x ≠ b := Iff.rfl

@[simp] theorem adj_new_old (F : SimpleGraph W) (c : W → Bool) (t : ℕ)
    (b : Bool) (i : Fin t) (x : W) :
    (graph F c t).Adj (.inr (b,i)) (.inl x) ↔ b ≠ c x := Iff.rfl

@[simp] theorem adj_new_new (F : SimpleGraph W) (c : W → Bool) (t : ℕ)
    (b d : Bool) (i j : Fin t) :
    (graph F c t).Adj (.inr (b,i)) (.inr (d,j)) ↔ b ≠ d := Iff.rfl

@[simp] theorem side_old (c : W → Bool) (t : ℕ) (x : W) :
    side c (t := t) (.inl x) = c x := rfl

@[simp] theorem side_new (c : W → Bool) (t : ℕ) (b : Bool) (i : Fin t) :
    side c (t := t) (.inr (b,i)) = b := rfl

/-- The old graph is contained in its densification. -/
def oldCopy (F : SimpleGraph W) (c : W → Bool) (t : ℕ) : F.Copy (graph F c t) :=
  ⟨⟨Sum.inl, fun h => h⟩, Sum.inl_injective⟩

/-- A proper original colouring remains proper. -/
theorem side_ne_of_adj (F : SimpleGraph W) (c : W → Bool) (t : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) {x y : Vertex W t}
    (hxy : (graph F c t).Adj x y) : side c x ≠ side c y := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact hc hxy
    | inr y => exact hxy
  | inr x =>
    cases y with
    | inl y => exact hxy
    | inr y => exact hxy

/-- Densification is bipartite with the displayed, inherited bipartition. -/
theorem graph_bipartite (F : SimpleGraph W) (c : W → Bool) (t : ℕ)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) : (graph F c t).IsBipartite := by
  have hb : (graph F c t).IsBipartiteWith
      {x | side c x = false} {x | side c x = true} := by
    constructor
    · apply Set.disjoint_left.mpr
      intro x hx hy
      change side c x = false at hx
      change side c x = true at hy
      rw [hx] at hy
      contradiction
    · intro x y hxy
      have h := side_ne_of_adj F c t hc hxy
      cases hx : side c x <;> cases hy : side c y <;> simp_all
  exact hb.isBipartite

/-- Each positive densification is connected, even if the initial graph is
not; every old vertex is attached to the new opposite side. -/
theorem graph_connected_pos (F : SimpleGraph W) (c : W → Bool) (t : ℕ) (ht : 0 < t) :
    (graph F c t).Connected := by
  let i : Fin t := ⟨0, ht⟩
  let x0 : Vertex W t := .inr (false,i)
  let x1 : Vertex W t := .inr (true,i)
  have edge01 : (graph F c t).Adj x0 x1 := by simp [x0, x1]
  have reach0 (x : Vertex W t) : (graph F c t).Reachable x x0 := by
    cases x with
    | inl w =>
      cases h : c w with
      | false =>
        have e : (graph F c t).Adj (.inl w) x1 := by simp [x1, h]
        exact e.reachable.trans edge01.symm.reachable
      | true =>
        have e : (graph F c t).Adj (.inl w) x0 := by simp [x0, h]
        exact e.reachable
    | inr z =>
      rcases z with ⟨b,j⟩
      cases b with
      | false =>
        have e : (graph F c t).Adj (.inr (false,j)) x1 := by simp [x1]
        exact e.reachable.trans edge01.symm.reachable
      | true =>
        have e : (graph F c t).Adj (.inr (true,j)) x0 := by simp [x0]
        exact e.reachable
  letI : Nonempty (Vertex W t) := ⟨x0⟩
  exact ⟨fun x y => (reach0 x).trans (reach0 y).symm⟩

/-- A proper bipartition can be extracted from Mathlib's bipartiteness. -/
theorem exists_bool_coloring (F : SimpleGraph W) (h : F.IsBipartite) :
    ∃ c : W → Bool, ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y := by
  obtain ⟨c⟩ := h
  refine ⟨fun x => decide (c x = 0), ?_⟩
  intro x y hxy
  have hc := c.valid hxy
  have htwo : ∀ x y : Fin 2, x ≠ y → (x = 0 ↔ y ≠ 0) := by decide
  have := htwo (c x) (c y) hc
  simp only [ne_eq, decide_eq_decide]
  by_contra hh
  cases hx : c x using Fin.cases <;> cases hy : c y using Fin.cases <;> simp_all

end E571Densification

namespace E571Densification

variable {W : Type*}

/-- On a walk, two proper two-colourings either agree at both endpoints or
at neither.  Thus connectedness, not merely bipartiteness, is the reason a
copy has a globally consistent orientation. -/
theorem coloring_agreement_on_walk (F : SimpleGraph W) (c d : W → Bool)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hd : ∀ ⦃x y⦄, F.Adj x y → d x ≠ d y)
    {u v : W} (p : F.Walk u v) : (c u = d u ↔ c v = d v) := by
  induction p with
  | nil => rfl
  | @cons u x v h p ih =>
    have hcu := hc h
    have hdu := hd h
    have hstep : (c u = d u ↔ c x = d x) := by
      cases h₁ : c u <;> cases h₂ : d u <;>
      cases h₃ : c x <;> cases h₄ : d x <;> simp_all
    exact hstep.trans ih

/-- The two proper colourings of a connected graph differ by one global
permutation of the two sides, even when the graph has just one vertex. -/
theorem connected_coloring_equiv (F : SimpleGraph W) (hconn : F.Connected)
    (c d : W → Bool)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hd : ∀ ⦃x y⦄, F.Adj x y → d x ≠ d y) :
    ∃ σ : Bool ≃ Bool, ∀ w, d w = σ (c w) := by
  obtain ⟨u⟩ := hconn.nonempty
  have hagree (v : W) : (c u = d u ↔ c v = d v) := by
    obtain ⟨p⟩ := hconn u v
    exact coloring_agreement_on_walk F c d hc hd p
  by_cases h : c u = d u
  · refine ⟨Equiv.refl Bool, ?_⟩
    intro v
    exact ((hagree v).mp h).symm
  · let σ : Bool ≃ Bool := Equiv.boolNot
    refine ⟨σ, ?_⟩
    intro v
    have hv : c v ≠ d v := fun he => h ((hagree v).mpr he)
    cases hcv : c v <;> cases hdv : d v <;> simp_all [σ, Equiv.boolNot]

end E571Densification
