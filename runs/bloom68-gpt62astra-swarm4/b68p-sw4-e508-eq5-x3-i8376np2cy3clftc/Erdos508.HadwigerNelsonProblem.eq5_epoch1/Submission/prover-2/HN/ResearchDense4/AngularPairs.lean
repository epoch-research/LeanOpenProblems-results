import Std


namespace HN4.Angular.Pairs
abbrev Id := Fin 10
abbrev Name := Fin 5

def ends (i : Id) : Name × Name := match i with
  | 0 => (0,1) | 1 => (0,2) | 2 => (0,3) | 3 => (0,4)
  | 4 => (1,2) | 5 => (1,3) | 6 => (1,4) | 7 => (2,3) | 8 => (2,4) | _ => (3,4)

def mem (e : Id) (x : Name) := (ends e).1 == x || (ends e).2 == x
def separate (e f : Id) := !(mem e (ends f).1 || mem e (ends f).2)
def across (c e : Id) := mem c (ends e).1 != mem c (ends e).2

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem endpoints_diff : ∀ i : Id, (ends i).1 ≠ (ends i).2 := by decide +kernel
theorem represent : ∀ (a b : Name), a ≠ b → ∃ e : Id, ends e = (a,b) ∨ ends e = (b,a) := by decide +kernel


theorem full_cut : ∀ a b : Id, separate a b = true →
    ∀ c : Id, separate b c = true →
    ∀ d : Id, separate c d = true → separate a d = false →
    ∀ e : Id, separate d e = true → separate b e = false →
    ∀ f : Id, separate e f = true → separate f a = true → separate c f = false →
      ∃ k : Id, ∀ t : Id, across k t = true → t ∈ [a,b,c,d,e,f] := by decide +kernel
end HN4.Angular.Pairs
