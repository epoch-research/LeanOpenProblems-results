import FormalConjecturesUtil

/-! # Realizing a composable list of edge indices as a walk -/
open SimpleGraph
namespace Erdos184.EdgeList
variable {E V : Type*}

theorem exists_walk (tail head : E → V) (G : SimpleGraph V)
    (hadj : ∀ e, G.Adj (tail e) (head e)) (es : List E) (hne : es ≠ [])
    (hc : es.IsChain fun e f ↦ head e = tail f) :
    ∃ w : G.Walk (tail (es.head hne)) (head (es.getLast hne)),
      w.support = tail (es.head hne) :: es.map head ∧
      w.edges = es.map (fun e ↦ s(tail e, head e)) := by
  induction es with
  | nil => exact (hne rfl).elim
  | cons e es ih =>
    cases es with
    | nil => exact ⟨(hadj e).toWalk, rfl, rfl⟩
    | cons f es =>
      obtain ⟨w, hs, he⟩ := ih (by simp) hc.of_cons
      have hf : head e = tail f := hc.rel
      have hE : G.Adj (tail e) (tail f) := hf ▸ hadj e
      refine ⟨w.cons hE, ?_, ?_⟩
      · change tail e :: w.support = tail e :: head e :: _
        rw [hs, hf]
        rfl
      · change s(tail e, tail f) :: w.edges = s(tail e, head e) :: _
        rw [he, hf]

theorem exists_path (tail head : E → V) (G : SimpleGraph V)
    (hadj : ∀ e, G.Adj (tail e) (head e)) (es : List E) (hne : es ≠ [])
    (hc : es.IsChain fun e f ↦ head e = tail f)
    (hs : (tail (es.head hne) :: es.map head).Nodup) :
    ∃ w : G.Walk (tail (es.head hne)) (head (es.getLast hne)),
      w.IsPath ∧ w.support = tail (es.head hne) :: es.map head ∧
      w.edges = es.map (fun e ↦ s(tail e, head e)) := by
  obtain ⟨w, hw, he⟩ := exists_walk tail head G hadj es hne hc
  exact ⟨w, .mk' (hw ▸ hs), hw, he⟩
end Erdos184.EdgeList
