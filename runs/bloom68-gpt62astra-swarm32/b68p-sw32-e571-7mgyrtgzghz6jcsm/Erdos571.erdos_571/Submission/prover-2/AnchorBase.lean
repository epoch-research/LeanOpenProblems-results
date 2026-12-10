import FormalConjecturesUtil

/-! # Rooted anchored path transform, with one oriented path for each old edge -/

namespace Erdos571
namespace Anchor
open SimpleGraph

variable {R U : Type} (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m : ℕ)

abbrev Roots (R : Type) := R ⊕ Bool
abbrev FreeV := U ⊕ (T.edgeSet × Fin m)
abbrev Vertex := Roots R ⊕ FreeV T m

def old : R ⊕ U → Vertex T m := Sum.elim (fun r ↦ .inl (.inl r)) (fun u ↦ .inr (.inl u))
def hub (b : Bool) : Vertex T m := .inl (.inr b)
def inter (e : T.edgeSet) (s : Fin m) : Vertex T m := .inr (.inr (e,s))

/-- The old edge is oriented towards the true side of a proper Boolean coloring. -/
noncomputable def src (e : T.edgeSet) := if c e.1.out.1 then e.1.out.2 else e.1.out.1
noncomputable def dst (e : T.edgeSet) := if c e.1.out.1 then e.1.out.1 else e.1.out.2

theorem mk_src_dst (e : T.edgeSet) : s(src T c e, dst T c e) = e.1 := by
  have h : s(e.1.out.1,e.1.out.2) = e.1 := e.1.out_eq
  unfold src dst
  split <;> simp_all [Sym2.eq_swap]

theorem adj_src_dst (e : T.edgeSet) : T.Adj (src T c e) (dst T c e) := by
  change s(src T c e, dst T c e) ∈ T.edgeSet
  rw [mk_src_dst]; exact e.2

theorem color_src_dst (hc : ∀ ⦃v w⦄, T.Adj v w → c v ≠ c w) (e : T.edgeSet) :
    c (src T c e) = false ∧ c (dst T c e) = true := by
  have h : T.Adj e.1.out.1 e.1.out.2 := by
    change s(_,_) ∈ T.edgeSet
    exact (show s(e.1.out.1,e.1.out.2) = e.1 from e.1.out_eq).symm ▸ e.2
  have hh := hc h
  cases ha : c e.1.out.1 <;> cases hb : c e.1.out.2 <;> simp_all [src,dst]

/-- At positions zero and `m+1` are the old endpoints, with `m` new vertices in between. -/
noncomputable def pt (e : T.edgeSet) : Fin (m+2) → Vertex T m :=
  Fin.cases (old T m (src T c e)) (Fin.lastCases (old T m (dst T c e)) (inter T m e))

@[simp] theorem pt_zero (e : T.edgeSet) : pt T c m e 0 = old T m (src T c e) := by simp [pt]
@[simp] theorem pt_last (e : T.edgeSet) : pt T c m e (Fin.last (m+1)) = old T m (dst T c e) := by
  change pt T c m e (Fin.last m).succ = _
  exact by unfold pt; rw [Fin.cases_succ, Fin.lastCases_last]
@[simp] theorem pt_mid (e : T.edgeSet) (i : Fin m) : pt T c m e i.castSucc.succ = inter T m e i := by simp [pt]

abbrev EdgeIdx := U ⊕ (T.edgeSet × Fin (m+1))
noncomputable def edgeMap : EdgeIdx T m → Sym2 (Vertex T m) :=
  Sum.elim (fun u ↦ s(hub T m (c (.inr u)), old T m (.inr u)))
    (fun ⟨e,h⟩ ↦ s(pt T c m e h.castSucc, pt T c m e h.succ))

/-- The transform with paths of length `m+1`. -/
noncomputable def graph : SimpleGraph (Vertex T m) := .fromEdgeSet (Set.range (edgeMap T c m))

end Anchor
end Erdos571
