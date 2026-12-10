import Submission.LowerCharts
import Submission.Common

/-! A bipartite graph with one edge for every input to the polynomials. The
Boolean coordinate separates the two ends even if their vector coordinates agree. -/
namespace E571.Lower
open Finset SimpleGraph
noncomputable section

abbrev Vertex (q a : ℕ) (R : Type) := Bool × (Slot q a → R)

variable {q a H e : ℕ} {R : Type}

def leftEnd (x : Input q a → R) : Vertex q a R :=
  (false, fun k ↦ x (.inl k))

def rightEnd [CommRing R] (c : Coef a H e → R) (x : Input q a → R) : Vertex q a R :=
  (true, Sum.elim (fun k ↦ x (.inr k)) (value c x))

theorem input_ends [CommRing R] (c : Coef a H e → R) (x : Input q a → R) :
    edgeInput (leftEnd x).2 (rightEnd c x).2 = x := by
  funext k
  cases k <;> rfl

def graphEdge [CommRing R] (c : Coef a H e → R) (x : Input q a → R) : Sym2 (Vertex q a R) :=
  s(leftEnd x, rightEnd c x)

theorem graphEdge_injective [CommRing R] (c : Coef a H e → R) :
    Function.Injective (graphEdge (q := q) c) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with ⟨hx,hy⟩ | ⟨hx,_⟩
  · calc
      x = edgeInput (leftEnd x).2 (rightEnd c x).2 := (input_ends c x).symm
      _ = edgeInput (leftEnd y).2 (rightEnd c y).2 := by rw [hx, hy]
      _ = y := input_ends c y
  · exact Bool.noConfusion (congrArg Prod.fst hx)

def fieldGraph (q : ℕ) [CommRing R] {a H e : ℕ} (c : Coef a H e → R) : SimpleGraph (Vertex q a R) :=
  fromEdgeSet (Set.range (graphEdge c))

open scoped Classical in
theorem card_fieldGraph [CommRing R] [Fintype R] (c : Coef a H e → R) :
    (fieldGraph q c).edgeFinset.card = (Fintype.card R) ^ ((q+a)+q) := by
  classical
  have he : (fieldGraph q c).edgeFinset = univ.image (graphEdge c) := by
    ext z
    rw [SimpleGraph.mem_edgeFinset (G := fieldGraph q c)]
    simp only [fieldGraph, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_range,
      mem_image, mem_univ, true_and]
    constructor
    · exact And.left
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x,rfl⟩, fun hd ↦ Bool.noConfusion (congrArg Prod.fst (Sym2.mk_isDiag_iff.mp (Sym2.mem_diagSet.mp hd)))⟩
  rw [he, card_image_of_injective _ (graphEdge_injective c)]
  simp [Input, Slot]

/-- All edges in an embedded simple pattern have different polynomial inputs. -/
theorem model_keys [CommRing R] {F : Pattern} (c : Coef a H e → R)
    (f : F.V ↪ Vertex q a R) (hf : ∀ i, (fieldGraph q c).Adj (f (F.src i)) (f (F.dst i))) :
    ∃ key : F.E ↪ (Input q a → R), ∀ i, graphEdge c (key i) = s(f (F.src i), f (F.dst i)) := by
  choose key hkey using fun i ↦ ((fromEdgeSet_adj _).mp (hf i)).1
  have hi : Function.Injective key := by
    intro i j hij
    apply F.simple
    apply Sym2.map.injective f.injective
    simp only [Sym2.map_mk]
    rw [← hkey i, ← hkey j, hij]
  exact ⟨⟨key, hi⟩, hkey⟩

end
end E571.Lower
