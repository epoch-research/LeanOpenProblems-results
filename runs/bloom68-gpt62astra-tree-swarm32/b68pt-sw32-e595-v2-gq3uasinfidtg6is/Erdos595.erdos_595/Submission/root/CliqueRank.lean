import Mathlib

/-! A graph with independent levels and triangle-free backwards neighborhoods is K₄-free. -/

namespace E595Host

variable {V I : Type*}

theorem cf4_of_backTri (G : SimpleGraph V) (lev : V → I) [LinearOrder I]
    (same : ∀ a b, lev a = lev b → ¬ G.Adj a b)
    (back : ∀ y a b d, lev a < lev y → lev b < lev y → lev d < lev y →
      G.Adj y a → G.Adj y b → G.Adj y d → G.Adj a b → G.Adj a d → G.Adj b d → False) :
    G.CliqueFree 4 := by
  classical
  intro s hs
  have hinj : Set.InjOn lev s := by
    intro a ha b hb h
    by_contra hn
    exact same a b h (hs.1 ha hb hn)
  let t := s.image lev
  have ht : t.card = 4 := (Finset.card_image_of_injOn hinj).trans hs.2
  let l := t.orderEmbOfFin ht
  have hl (i : Fin 4) : ∃ v ∈ s, lev v = l i :=
    Finset.mem_image.mp (t.orderEmbOfFin_mem ht i)
  choose z hz he using hl
  have hlt {i j : Fin 4} (h : i < j) : lev (z i) < lev (z j) := by
    rw [he, he]; exact l.strictMono h
  have adj {i j : Fin 4} (h : i ≠ j) : G.Adj (z i) (z j) := by
    apply hs.1 (hz i) (hz j)
    intro e
    apply h
    exact l.injective ((he i).symm.trans ((congrArg lev e).trans (he j)))
  exact back (z 3) (z 0) (z 1) (z 2) (hlt (by decide)) (hlt (by decide)) (hlt (by decide))
    (adj (by decide)) (adj (by decide)) (adj (by decide))
    (adj (by decide)) (adj (by decide)) (adj (by decide))

end E595Host
