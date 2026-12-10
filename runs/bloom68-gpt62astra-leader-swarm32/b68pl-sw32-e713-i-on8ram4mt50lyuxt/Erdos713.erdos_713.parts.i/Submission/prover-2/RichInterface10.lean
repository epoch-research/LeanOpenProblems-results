import Submission.Reroute16

/-! Common menu vocabulary for rich-core extraction and palette completion. -/
namespace Erdos713.RichInterface

open Finset SimpleGraph Reroute
open scoped Classical

/-- An anchor menu at the physical scaffold label `x`. Every optional book is viewed from
    `x`, with the menu label itself as its opposite endpoint. `light` is only required at
    the paired posts of a diamond. -/
structure Menu {V : Type*} [Fintype V] (G : SimpleGraph V) (r T L d : ℕ) (x : V)
    (light : Prop) where
  anchors : Finset V
  raw : anchors → Raw V r
  view : anchors → Bool
  size : d ≤ anchors.card
  root_eq : ∀ a, (raw a).root (view a) = x
  anc_eq : ∀ a, (raw a).root (!(view a)) = (a:V)
  legal : ∀ a, (raw a).Legal G
  sep : ∀ a, (raw a).Separated
  load : ∀ w, (Finset.univ.filter (fun a : anchors ↦ s(x,w) ∈ (raw a).edges)).card ≤ L
  few : light → ∀ a, (marked G T (raw a) (view a)).card ≤ r/2

end Erdos713.RichInterface
