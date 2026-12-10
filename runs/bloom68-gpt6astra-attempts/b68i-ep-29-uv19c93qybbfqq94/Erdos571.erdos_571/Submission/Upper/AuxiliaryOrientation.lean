import Submission.Upper.CleanPacking

/-! Connected bipartite orientation and pullback of actual apex path systems. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper
open Function SimpleGraph

/-- Two proper Boolean colourings of a connected graph agree everywhere or
are opposite everywhere. Connectivity is used along genuine graph walks. -/
theorem connected_bool_orientation {W : Type*} {H : SimpleGraph W}
    (hH : H.Connected) (a b : W → Bool)
    (ha : ∀ ⦃x y⦄, H.Adj x y → a x ≠ a y)
    (hb : ∀ ⦃x y⦄, H.Adj x y → b x ≠ b y) :
    (∀ w, b w = a w) ∨ (∀ w, b w = !(a w)) := by
  let : Nonempty W := hH.nonempty
  let z : W := Classical.choice hH.nonempty
  have propagate {x y : W} (p : H.Walk x y) : (b x = a x ↔ b y = a y) := by
    induction p with
    | nil => rfl
    | @cons x y z h p ih =>
      have hx := ha h
      have hy := hb h
      have he : (b x = a x ↔ b y = a y) := by
        cases hax : a x <;> cases hay : a y <;> cases hbx : b x <;> cases hby : b y <;>
          simp_all
      exact he.trans ih
  by_cases hz : b z = a z
  · exact Or.inl fun w => (propagate (Classical.choice (hH z w))).mp hz
  · refine Or.inr fun w => ?_
    have hn : b w ≠ a w := fun he => hz ((propagate (Classical.choice (hH z w))).mpr he)
    cases ha : a w <;> cases hb : b w <;> simp_all

namespace FPath
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
@[simp] theorem reverse_inner (p : FPath G (k+1)) (i : Fin k) :
    p.reverse.vertex (innerIndex k i) = p.vertex (innerIndex k i.rev) := by
  rw [reverse_vertex]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev, innerIndex]
  omega
end FPath

namespace ApexSubdivision
namespace PathSystem
variable {W A V : Type*} {H : SimpleGraph W} {J : SimpleGraph A}
  {G : SimpleGraph V} {side : W → Bool} {color : A → Bool} {k : ℕ}

/-- Reverse the designated orientation of every core edge and exchange the
apices. The underlying host placement and all separation properties persist. -/
def flip (P : PathSystem J color k G) : PathSystem J (fun a => !(color a)) k G := by
  let edge : Edge J (fun a => !(color a)) → Edge J color := fun e =>
    ⟨(e.right, e.left), e.property.1.symm, by
      have h := e.property.2.2
      cases he : color e.right <;> simp_all [Edge.right], by
      have h := e.property.2.1
      cases he : color e.left <;> simp_all [Edge.left]⟩
  have hedge : Injective edge := by
    intro e f he
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : Edge J color => z.right) he)
      (congrArg (fun z : Edge J color => z.left) he)
  refine {
    proper_side := fun {_ _} h => by simpa using P.proper_side h
    core := P.core
    apex := ⟨fun b => P.apex (!b), by intro a b he; have := P.apex.injective he; simpa using this⟩
    core_apex := fun w s => P.core_apex w (!s)
    path := fun e => (P.path (edge e)).reverse
    start := fun e => by simpa [edge, Edge.left, Edge.right] using P.finish (edge e)
    finish := fun e => by simpa [edge, Edge.left, Edge.right] using P.start (edge e)
    apex_adj := fun w => by simpa using P.apex_adj w
    inner_core := fun e i w => by simpa only [FPath.reverse_inner] using P.inner_core (edge e) i.rev w
    inner_apex := fun e i s => by
      change (P.path (edge e)).reverse.vertex (FPath.innerIndex k i) ≠ P.apex (!s)
      simpa only [FPath.reverse_inner] using P.inner_apex (edge e) i.rev (!s)
    inner_disjoint := fun e f hef i j => by
      simpa only [FPath.reverse_inner] using P.inner_disjoint (edge e) (edge f)
        (fun he => hef (hedge he)) i.rev j.rev }

/-- Pull back a path system through a bipartition-preserving ordinary graph copy. -/
def comap (P : PathSystem J color k G) (f : H.Copy J)
    (hside : ∀ ⦃x y⦄, H.Adj x y → side x ≠ side y)
    (hc : ∀ w, color (f w) = side w) : PathSystem H side k G := by
  let edge : Edge H side → Edge J color := fun e =>
    ⟨(f e.left, f e.right), f.toHom.map_rel e.property.1,
      (hc e.left).trans e.property.2.1, (hc e.right).trans e.property.2.2⟩
  have hedge : Injective edge := by
    intro e e' he
    apply Subtype.ext
    exact Prod.ext (f.injective (congrArg (fun z : Edge J color => z.left) he))
      (f.injective (congrArg (fun z : Edge J color => z.right) he))
  exact {
    proper_side := hside
    core := ⟨fun w => P.core (f w), P.core.injective.comp f.injective⟩
    apex := P.apex
    core_apex := fun w s => P.core_apex (f w) s
    path := fun e => P.path (edge e)
    start := fun e => P.start (edge e)
    finish := fun e => P.finish (edge e)
    apex_adj := fun w => by
      change G.Adj (P.apex (side w)) (P.core (f w))
      simpa only [hc w] using P.apex_adj (f w)
    inner_core := fun e i w => P.inner_core (edge e) i (f w)
    inner_apex := fun e i s => P.inner_apex (edge e) i s
    inner_disjoint := fun e e' he i j => P.inner_disjoint (edge e) (edge e')
      (fun hee => he (hedge hee)) i j }

/-- A copy of a connected bipartite core in an auxiliary graph lifts, even if
its bipartition is globally reversed. No orientation assumption on the copy
is needed. -/
theorem of_connected_copy (P : PathSystem J color k G) (f : H.Copy J)
    (hH : H.Connected) (hside : ∀ ⦃x y⦄, H.Adj x y → side x ≠ side y) :
    Nonempty (PathSystem H side k G) := by
  obtain h | h := connected_bool_orientation hH side (fun w => color (f w)) hside
    (fun {_ _} h => P.proper_side (f.toHom.map_rel h))
  · exact ⟨P.comap f hside h⟩
  · exact ⟨P.flip.comap f hside (fun w => by simp only [h w, Bool.not_not])⟩

end PathSystem
end ApexSubdivision
end Erdos571.Upper
