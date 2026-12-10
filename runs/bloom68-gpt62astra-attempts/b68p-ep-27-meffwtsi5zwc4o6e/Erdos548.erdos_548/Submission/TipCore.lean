import Mathlib

/-! Records for the leaf-scan count. At each role, keep one skipped list for each
incident edge except one. Two remaining lists are unrestricted. -/
namespace Erdos548.Tip
open SimpleGraph Finset

structure Rec {V W : Type*} [Fintype V] [Fintype W] (T : SimpleGraph V)
    [DecidableRel T.Adj] (G : SimpleGraph W) where
  f : T.Copy G
  blocks : V → List (List W)
  free : List W
  tail : List W
  lens : ∀ v, (blocks v).length = T.degree v - 1
  neg : ∀ v b, b ∈ blocks v → ∀ x ∈ b, ¬ G.Adj (f v) x
  mass : (∑ v, ({f v} + ((blocks v).flatten : Multiset W))) +
      (free : Multiset W) + (tail : Multiset W) = (univ : Finset W).val

@[ext] theorem Rec.ext {V W : Type*} [Fintype V] [Fintype W] {T : SimpleGraph V}
    [DecidableRel T.Adj] {G : SimpleGraph W} {a b : Rec T G}
    (hf : a.f = b.f) (hB : a.blocks = b.blocks) (hU : a.free = b.free)
    (hR : a.tail = b.tail) : a = b := by cases a; cases b; congr

def Failed {V W : Type*} [Fintype V] [Fintype W] {T : SimpleGraph V}
    [DecidableRel T.Adj] {G : SimpleGraph W} (r : V) (a : Rec T G) : Prop :=
  ∀ x ∈ a.free, ¬ G.Adj (a.f r) x

end Erdos548.Tip
