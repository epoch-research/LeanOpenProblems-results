import Submission.Graph.ConstructionsRooted

/-! Functoriality of colored subdivisions and distinct-hub extensions under
ordinary color-preserving graph copies. -/
namespace Erdos571Proof

open Function SimpleGraph
attribute [local instance] Classical.propDecidable

namespace ColoredEdge
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {c : G.Coloring (Fin 2)} {d : H.Coloring (Fin 2)}
variable (f : G.Copy H) (hc : ∀ v, d (f v) = c v)

def map (e : Edge G c) : Edge H d :=
  ⟨(f e.1.1, f e.1.2), f.toHom.map_rel e.2.1,
    (hc e.1.1).trans e.2.2.1, (hc e.1.2).trans e.2.2.2⟩

 theorem map_injective : Injective (map f hc) := by
  intro e e' h
  apply Subtype.ext
  apply Prod.ext
  · exact f.injective (congrArg (fun e : Edge H d => e.1.1) h)
  · exact f.injective (congrArg (fun e : Edge H d => e.1.2) h)

end ColoredEdge

namespace Subdivision
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {c : G.Coloring (Fin 2)} {d : H.Coloring (Fin 2)}
variable (f : G.Copy H) (hc : ∀ v, d (f v) = c v) (m : ℕ)

def mapVertex : Vertex G c m → Vertex H d m :=
  Sum.map f (fun p => (ColoredEdge.map f hc p.1, p.2))

 theorem mapVertex_injective : Injective (mapVertex f hc m) := by
  apply Sum.map_injective.2
  refine ⟨f.injective, ?_⟩
  intro p q h
  exact Prod.ext (ColoredEdge.map_injective f hc (congrArg Prod.fst h)) (congrArg (fun p : Edge H d × Fin m => p.2) h)

 theorem map_leftPoint (p : Segment G c m) :
    mapVertex f hc m (leftPoint G c m p) =
      leftPoint H d m (ColoredEdge.map f hc p.1, p.2) := by
  unfold leftPoint
  split_ifs <;> rfl

 theorem map_rightPoint (p : Segment G c m) :
    mapVertex f hc m (rightPoint G c m p) =
      rightPoint H d m (ColoredEdge.map f hc p.1, p.2) := by
  unfold rightPoint
  split_ifs <;> rfl

 def mapCopy : (graph G c m).Copy (graph H d m) where
  toHom :=
    { toFun := mapVertex f hc m
      map_rel' := by
        intro x y h
        obtain ⟨p, hp | hp⟩ := (model G c m).adj_iff _ _ |>.1 h
        · apply (model H d m).adj_iff _ _ |>.2
          refine ⟨(ColoredEdge.map f hc p.1, p.2), Or.inl ⟨?_, ?_⟩⟩
          · exact (map_leftPoint f hc m p).symm.trans (congrArg (mapVertex f hc m) hp.1)
          · exact (map_rightPoint f hc m p).symm.trans (congrArg (mapVertex f hc m) hp.2)
        · apply (model H d m).adj_iff _ _ |>.2
          refine ⟨(ColoredEdge.map f hc p.1, p.2), Or.inr ⟨?_, ?_⟩⟩
          · exact (map_leftPoint f hc m p).symm.trans (congrArg (mapVertex f hc m) hp.1)
          · exact (map_rightPoint f hc m p).symm.trans (congrArg (mapVertex f hc m) hp.2) }
  injective' := mapVertex_injective f hc m

end Subdivision

namespace TwoHub
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {c : G.Coloring (Fin 2)} {d : H.Coloring (Fin 2)}
variable (f : G.Copy H) (hc : ∀ v, d (f v) = c v) (m : ℕ)
variable {p : V → Prop} {q : W → Prop} (ha : ∀ v, p v → q (f v))

def mapVertex : Vertex G c m → Vertex H d m := Sum.map id (Subdivision.mapVertex f hc m)

 theorem mapVertex_injective : Injective (mapVertex f hc m) :=
  Sum.map_injective.2 ⟨injective_id, Subdivision.mapVertex_injective f hc m⟩

 def mapEdge : Edge G c m p → Edge H d m q
  | .inl e => .inl (ColoredEdge.map f hc e.1, e.2)
  | .inr v => .inr ⟨f v.1, ha v.1 v.2⟩

 theorem map_left (e : Edge G c m p) :
    mapVertex f hc m (left G c m p e) = left H d m q (mapEdge f hc m ha e) := by
  cases e with
  | inl e => exact congrArg Sum.inr (Subdivision.map_leftPoint f hc m e)
  | inr v => change Sum.inl (c v.1) = Sum.inl (d (f v.1)); rw [hc]

 theorem map_right (e : Edge G c m p) :
    mapVertex f hc m (right G c m p e) = right H d m q (mapEdge f hc m ha e) := by
  cases e with
  | inl e => exact congrArg Sum.inr (Subdivision.map_rightPoint f hc m e)
  | inr v => rfl

/-- A color-preserving copy extends to a copy of the two-hub constructors,
provided allowed hub attachments are preserved. -/
def mapCopy : (graph G c m p).Copy (graph H d m q) where
  toHom :=
    { toFun := mapVertex f hc m
      map_rel' := by
        intro x y h
        obtain ⟨e, he | he⟩ := (model G c m p).adj_iff _ _ |>.1 h
        · apply (model H d m q).adj_iff _ _ |>.2
          refine ⟨mapEdge f hc m ha e, Or.inl ⟨?_, ?_⟩⟩
          · exact (map_left f hc m ha e).symm.trans (congrArg (mapVertex f hc m) he.1)
          · exact (map_right f hc m ha e).symm.trans (congrArg (mapVertex f hc m) he.2)
        · apply (model H d m q).adj_iff _ _ |>.2
          refine ⟨mapEdge f hc m ha e, Or.inr ⟨?_, ?_⟩⟩
          · exact (map_left f hc m ha e).symm.trans (congrArg (mapVertex f hc m) he.1)
          · exact (map_right f hc m ha e).symm.trans (congrArg (mapVertex f hc m) he.2) }
  injective' := mapVertex_injective f hc m

end TwoHub
end Erdos571Proof
