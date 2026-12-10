import FormalConjecturesUtil

/-! # Abstract finite three-level configuration of paired bits -/

namespace E97

/-- Indices whose two bits have both been selected. -/
def full {J : Type} [Fintype J] [DecidableEq J] (s : Finset (J × Bool)) : Finset J :=
  Finset.univ.filter (fun j => (j, false) ∈ s ∧ (j, true) ∈ s)

/-- A lone true bit has sign +1, a lone false bit sign -1. -/
def sgn {J : Type} [DecidableEq J] (s : Finset (J × Bool)) (j : J) : ℤ :=
  if (j, true) ∈ s then (if (j, false) ∈ s then 0 else 1)
  else (if (j, false) ∈ s then -1 else 0)

structure ConfigData (J E : Type) [Fintype J] [Fintype E] [DecidableEq J] [DecidableEq E] where
  sel : E → Finset (J × Bool)
  sel_inj : Function.Injective sel
  lev : E → Fin 3
  count : ℕ
  cards : ∀ i, (sel i).card = count + (lev i).val
  var : E → J
  fixedFull : E → Finset J
  full_eq : ∀ i, full (sel i) = insert (var i) (fixedFull i)
  var_not_mem : ∀ i, var i ∉ fixedFull i
  fixedFull_eq : ∀ i j, lev i = lev j → sgn (sel i) = sgn (sel j) → fixedFull i = fixedFull j
  next : E → Fin 4 → E
  inj_next : ∀ i, Function.Injective (next i)
  moves : ∀ i k,
    ((lev i = 0) ∧ ∃ j, (j, false) ∉ sel i ∧ (j, true) ∉ sel i ∧
      sel (next i k) = insert (j, true) (insert (j, false) (sel i))) ∨
    ((lev i ≠ 0) ∧ ∃ b ∈ sel i, sel (next i k) = (sel i).erase b)

end E97
