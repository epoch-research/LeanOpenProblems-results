import Mathlib.Combinatorics.SimpleGraph.Copy

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Finite labeled templates and their **ordinary** simple-graph powers.
There are no fixed sides in the definition of a copy. -/

namespace TuranLower
open scoped Sym2

abbrev BaseVert (r a : ℕ) := Fin r ⊕ Fin a
abbrev PowerVert (r a h : ℕ) := Fin r ⊕ Fin h × Fin a

/-- A template with its roots and nonroots indexed separately and its edges
listed once each. Orientation of the listing has no graph-theoretic meaning. -/
structure Pattern (r a b : ℕ) where
  src : Fin b → BaseVert r a
  dst : Fin b → BaseVert r a
  loopFree : ∀ e, src e ≠ dst e
  simple : Function.Injective (fun e ↦ s(src e, dst e))
  touchesFree : ∀ e, ∃ v : Fin a, src e = .inr v ∨ dst e = .inr v

/-- Roots keep their names and a nonroot acquires its copy index. -/
def place {r a h : ℕ} (j : Fin h) : BaseVert r a → PowerVert r a h :=
  Sum.map id (Prod.mk j)

private def forgetCopy {r a h : ℕ} : PowerVert r a h → BaseVert r a := Sum.map id Prod.snd

@[simp] private lemma forget_place {r a h : ℕ} (j : Fin h) (x : BaseVert r a) :
    forgetCopy (place j x) = x := by cases x <;> rfl

lemma place_injective {r a h : ℕ} (j : Fin h) : Function.Injective (place (r := r) (a := a) j) :=
  (show Function.LeftInverse forgetCopy (place j) from forget_place j).injective

namespace Pattern
variable {r a b h : ℕ} (T : Pattern r a b)

/-- List of the undirected edges of the `h`-power. -/
def powerEdge (p : Fin h × Fin b) : Sym2 (PowerVert r a h) :=
  s(place p.1 (T.src p.2), place p.1 (T.dst p.2))

private lemma index_eq_of_free {j j' : Fin h} {v : Fin a} {x : BaseVert r a}
    (hx : Sum.inr (j,v) = place j' x) : j = j' := by
  cases x with
  | inl _ => contradiction
  | inr _ => exact congrArg Prod.fst (Sum.inr.inj hx)

/-- Distinct constraints, even between copies: this is where the
independence of the roots and disjointness off the roots enter. -/
theorem powerEdge_injective : Function.Injective (T.powerEdge (h := h)) := by
  rintro ⟨j,e⟩ ⟨j',e'⟩ heq
  have he : e = e' := T.simple (by simpa [powerEdge] using congrArg (Sym2.map forgetCopy) heq)
  subst e'
  obtain ⟨v, hv⟩ := T.touchesFree e
  have hmem : (.inr (j,v) : PowerVert r a h) ∈ T.powerEdge (j,e) := by
    apply Sym2.mem_iff.mpr
    rcases hv with hs | hd
    · exact Or.inl (by rw [hs]; rfl)
    · exact Or.inr (by rw [hd]; rfl)
  rw [heq] at hmem
  have hj : j = j' := (Sym2.mem_iff.mp hmem).elim index_eq_of_free index_eq_of_free
  rw [hj]

/-- A disjoint rooted power as a mathlib simple graph. -/
def power (h : ℕ) : SimpleGraph (PowerVert r a h) := SimpleGraph.fromEdgeSet (Set.range T.powerEdge)

lemma power_adj (j : Fin h) (e : Fin b) :
    (T.power h).Adj (place j (T.src e)) (place j (T.dst e)) :=
  (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨(j,e),rfl⟩, (place_injective j).ne (T.loopFree e)⟩

end Pattern
end TuranLower
