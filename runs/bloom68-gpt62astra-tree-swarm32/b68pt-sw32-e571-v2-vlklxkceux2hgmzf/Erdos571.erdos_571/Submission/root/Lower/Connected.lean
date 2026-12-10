import Submission.Lower.Pattern

/-! # Connected powers of rooted patterns and uniqueness of orientation -/

namespace Erdos571.Lower

open SimpleGraph

namespace Pattern

variable {r a b t : ℕ}

/-- Forget the copy index in a vertex of a pattern power. -/
def collapse {r a t : ℕ} : Fin r ⊕ Fin t × Fin a → Fin r ⊕ Fin a :=
  Sum.elim .inl fun ji => .inr ji.2

@[simp] theorem collapse_node (j : Fin t) (v : Fin r ⊕ Fin a) : collapse (node j v) = v := by
  cases v <;> rfl

/-- View every vertex of one power inside the `j`-th copy of another. -/
def toSheet {s : ℕ} (P : Pattern r a b) (j : Fin t) : P.power s →g P.power t where
  toFun x := node j (collapse x)
  map_rel' := by
    rintro x y ⟨i, e, h | h⟩
    · rcases h with ⟨rfl, rfl⟩
      simpa using P.power_adj j e
    · rcases h with ⟨rfl, rfl⟩
      simpa using (P.power_adj j e).symm

/-- Connected copies glued along at least one common root have connected union. -/
theorem connected_power (P : Pattern r a b) (hr : 0 < r) (ht : 0 < t)
    (hP : (P.power 1).Connected) : (P.power t).Connected := by
  let u : Fin r := ⟨0, hr⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl u, ?_⟩
  rintro (v | ⟨j, v⟩)
  · exact (hP (.inl u) (.inl v)).map (P.toSheet ⟨0, ht⟩)
  · exact (hP (.inl u) (.inr (0, v))).map (P.toSheet j)

/-- Lift a coloring of a pattern to any positive or zero power. -/
def liftColor (c : Fin r ⊕ Fin a → Bool) : Fin r ⊕ Fin t × Fin a → Bool := c ∘ collapse

/-- Boolean-valued coloring conditions on the indexed edges suffice on the power. -/
theorem liftColor_proper (P : Pattern r a b) {c : Fin r ⊕ Fin a → Bool}
    (hc : ∀ e, c (P.src e) ≠ c (P.dst e)) {x y : Fin r ⊕ Fin t × Fin a}
    (h : (P.power t).Adj x y) : liftColor c x ≠ liftColor c y := by
  obtain ⟨j, e, h | h⟩ := h <;> rcases h with ⟨rfl, rfl⟩ <;>
    simp only [liftColor, Function.comp_apply, collapse_node]
  · exact hc e
  · exact (hc e).symm

end Pattern

/-- Two proper Boolean colorings on a connected graph agree or differ by swapping sides. -/
theorem bool_colors_eq_or_not {X : Type*} {G : SimpleGraph X} (hG : G.Connected)
    {c d : X → Bool} (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    (hd : ∀ ⦃u v⦄, G.Adj u v → d u ≠ d v) :
    (∀ v, d v = c v) ∨ (∀ v, d v = !(c v)) := by
  obtain ⟨x⟩ := hG.nonempty
  have hi {u v} (h : G.Adj u v) : (c u = d u) ↔ (c v = d v) := by
    have h₁ := hc h
    have h₂ := hd h
    cases cu : c u <;> cases cv : c v <;> cases du : d u <;> cases dv : d v <;> simp_all
  have hw (v : X) : (c x = d x) ↔ (c v = d v) := by
    obtain ⟨p⟩ := hG x v
    induction p with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (hi h).trans ih
  by_cases h : c x = d x
  · exact .inl fun v => ((hw v).mp h).symm
  · refine .inr fun v => ?_
    have hne := h ∘ (hw v).mpr
    cases cv : c v <;> cases dv : d v <;> simp_all

end Erdos571.Lower
