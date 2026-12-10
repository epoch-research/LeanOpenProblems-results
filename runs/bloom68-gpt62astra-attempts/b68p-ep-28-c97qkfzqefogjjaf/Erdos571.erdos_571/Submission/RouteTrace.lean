import Submission.PathDefs

namespace E571.Routing

/-- A run of `n` edges whose successive vertices carry the required position
tags. Values outside `[0,n]` are immaterial. -/
structure Trace {X : Type} (R : X → X → Prop) (P : ℕ → X → Prop) (n : ℕ) (x y : X) where
  pt : ℕ → X
  first : pt 0 = x
  last : pt n = y
  tag : ∀ t, t ≤ n → P t (pt t)
  edge : ∀ t, t < n → R (pt t) (pt (t+1))

namespace Trace
variable {X : Type} {R : X → X → Prop} {P : ℕ → X → Prop} {x y z : X} {n m : ℕ}

def ofFn (v : Vec X n) (h₀ : v 0 = x) (hn : v (Fin.last n) = y)
    (ht : ∀ t : Fin (n+1), P t.val (v t)) (ha : ∀ t : Fin n, R (v t.castSucc) (v t.succ)) :
    Trace R P n x y := by
  let pt (t : ℕ) := v ⟨min t n,by omega⟩
  have at_t (t : ℕ) (h : t ≤ n) : pt t = v ⟨t,by omega⟩ := congrArg v (Fin.ext (min_eq_left h))
  refine ⟨pt,(at_t 0 (by omega)).trans h₀,(at_t n le_rfl).trans hn,?_,?_⟩
  · intro t h; rw [at_t t h]; exact ht ⟨t,by omega⟩
  · intro t h; rw [at_t t h.le, at_t (t+1) h]; exact ha ⟨t,h⟩

/-- The shared vertex at the splice is counted only once. -/
def append (a : Trace R P n x y) (b : Trace R (fun t => P (n+t)) m y z) :
    Trace R P (n+m) x z := by
  let pt (t : ℕ) := if t ≤ n then a.pt t else b.pt (t-n)
  have left {t : ℕ} (h : t ≤ n) : pt t = a.pt t := if_pos h
  have right {t : ℕ} (h : n ≤ t) : pt t = b.pt (t-n) := by
    by_cases h' : t ≤ n
    · obtain rfl : t = n := by omega
      simp [pt,a.last,b.first]
    · exact if_neg h'
  refine ⟨pt,(left (Nat.zero_le n)).trans a.first,?_,?_,?_⟩
  · rw [right (show n ≤ n+m by omega), Nat.add_sub_cancel_left, b.last]
  · intro t ht
    by_cases h : t ≤ n
    · rw [left h]; exact a.tag _ h
    · rw [right (by omega : n ≤ t)]
      simpa only [show n+(t-n) = t by omega] using b.tag (t-n) (by omega)
  · intro t ht
    by_cases h : t < n
    · rw [left h.le,left h]; exact a.edge t h
    · rw [right (by omega : n ≤ t), right (by omega : n ≤ t+1), show t+1-n = t-n+1 by omega]
      exact b.edge _ (by omega)

end Trace
end E571.Routing
