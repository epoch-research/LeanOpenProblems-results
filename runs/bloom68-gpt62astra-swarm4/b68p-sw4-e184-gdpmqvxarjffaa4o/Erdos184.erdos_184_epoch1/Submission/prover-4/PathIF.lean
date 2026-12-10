import FormalConjecturesUtil
/-! # Transition and segment interfaces for bounded-endpoint paths -/

namespace EG184
universe u
open SimpleGraph Equiv
open scoped Classical

/-- The transitive bipartite-lift flow, written on original vertices. `true` denotes
    a source on the high (descendingly ordered) side. -/
structure RunData {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) where
  E : Type u
  [finE : Fintype E]
  src : E → V
  dst : E → V
  hi : E → Bool
  f : Perm E
  cut : Finset E
  F : Finset (Sym2 V)
  adj : ∀ e, G.Adj (src e) (dst e)
  distinct : Function.Injective (fun e => s(src e, dst e))
  flow : ∀ e, src (f e) = dst e
  flip : ∀ e, hi (f e) = !(hi e)
  orient : ∀ e, if hi e then dst e < src e else src e < dst e
  good : ∀ e, e ∉ cut → if hi e then dst (f e) < src e else src e < dst (f e)
  cutInj : ∀ e ∈ cut, ∀ e' ∈ cut, dst e = dst e' → hi e = hi e' → e = e'
  left : F.card ≤ 2 * Fintype.card V
  disj : Disjoint F (Finset.univ.image (fun e => s(src e, dst e)))
  cover : F ∪ Finset.univ.image (fun e => s(src e, dst e)) = G.edgeFinset
attribute [instance] RunData.finE

/-- Segments from one cut edge (exclusive) to the next (inclusive). -/
structure Segs {E : Type u} (f : Perm E) (cut : Finset E) where
  len : cut → ℕ
  nextCut : cut ≃ cut
  pos : ∀ b, 0 < len b
  finish : ∀ b, (f ^ len b) (b : E) = (nextCut b : E)
  nocut : ∀ b j, 0 < j → j < len b → (f ^ j) (b : E) ∉ cut
  cover : ∀ e : E, ∃! b : cut, ∃ j, 0 < j ∧ j ≤ len b ∧ (f^j) (b:E) = e
end EG184
