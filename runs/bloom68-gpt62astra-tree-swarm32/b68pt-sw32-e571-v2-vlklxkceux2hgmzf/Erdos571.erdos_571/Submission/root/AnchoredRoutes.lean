import Mathlib
namespace Erdos571
structure AnchoredRoutes {V E X : Type*} (G : SimpleGraph X) (src dst : E → V)
    (col : V → Bool) (k : ℕ) where
  anchor : Bool → X
  branch : V → X
  route : E → Fin (k+1) → X
  start : ∀ e, route e 0 = branch (src e)
  finish : ∀ e, route e (Fin.last k) = branch (dst e)
  walk : ∀ e (i:Fin k), G.Adj (route e i.castSucc) (route e i.succ)
  attach : ∀ v, G.Adj (anchor (col v)) (branch v)
  inj : Function.Injective (Sum.elim anchor (Sum.elim branch
    (fun ei : E × Fin (k-1) => route ei.1 ⟨ei.2.val+1, by omega⟩)))
end Erdos571
namespace Erdos571.AnchoredRoutes

/-- Supply coordinatewise injectivity and the three cross-type noncollision conditions
instead of the combined `Sum.elim`-injectivity condition. -/
def ofPairwise {V E X : Type*} {G : SimpleGraph X} {src dst : E → V}
    {col : V → Bool} {k : ℕ}
    (anchor : Bool → X) (branch : V → X) (route : E → Fin (k + 1) → X)
    (start : ∀ e, route e 0 = branch (src e))
    (finish : ∀ e, route e (Fin.last k) = branch (dst e))
    (walk : ∀ e (i : Fin k), G.Adj (route e i.castSucc) (route e i.succ))
    (attach : ∀ v, G.Adj (anchor (col v)) (branch v))
    (ha : Function.Injective anchor) (hb : Function.Injective branch)
    (hi : Function.Injective (fun ei : E × Fin (k - 1) =>
      route ei.1 ⟨ei.2.val + 1, by have := ei.2.isLt; omega⟩))
    (hab : ∀ a v, anchor a ≠ branch v)
    (hai : ∀ a e (i : Fin (k-1)), anchor a ≠ route e ⟨i.val + 1, by have := i.isLt; omega⟩)
    (hbi : ∀ v e (i : Fin (k-1)), branch v ≠ route e ⟨i.val + 1, by have := i.isLt; omega⟩) :
    AnchoredRoutes G src dst col k where
  anchor := anchor
  branch := branch
  route := route
  start := start
  finish := finish
  walk := walk
  attach := attach
  inj := by
    rintro (a | v | i) (b | w | j) h
    · exact congrArg Sum.inl (ha h)
    · exact (hab a w h).elim
    · exact (hai a j.1 j.2 h).elim
    · exact (hab b v h.symm).elim
    · exact congrArg Sum.inr (congrArg Sum.inl (hb h))
    · exact (hbi v j.1 j.2 h).elim
    · exact (hai b i.1 i.2 h.symm).elim
    · exact (hbi w i.1 i.2 h.symm).elim
    · exact congrArg Sum.inr (congrArg Sum.inr (hi h))

end Erdos571.AnchoredRoutes
