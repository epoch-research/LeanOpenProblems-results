import FormalConjecturesUtil
/-! # Finite table and approximate group interfaces for the non-Fano order theorem -/

namespace Cap713
open Finset Equiv
open scoped Classical

/-- A Latin table whose three alphabets have been padded to a common size. -/
structure Table (w : ℕ) where
  cell : Fin w → Fin w → Option (Fin w)
  row_inj : ∀ {i x y s}, cell i x = some s → cell i y = some s → x = y
  col_inj : ∀ {i j x s}, cell i x = some s → cell j x = some s → i = j

def Table.Pass {w : ℕ} (T : Table w) (i j x : Fin w) : Prop :=
  ∃ y u v, y ≠ x ∧ i ≠ j ∧ T.cell i x = some u ∧ T.cell j y = some u ∧
    T.cell i y = some v ∧ T.cell j x = some v

noncomputable def Table.tests {w : ℕ} (T : Table w) : ℕ :=
  #{p : Fin w × Fin w × Fin w | T.Pass p.1 p.2.1 p.2.2}

noncomputable def pd {w : ℕ} (a b : Perm (Fin w)) : ℕ := hammingDist a b

/-- Integer form of ε=0.001 partial-product data. -/
structure RoundData (w : ℕ) where
  S : Finset (Perm (Fin w))
  B : Finset (Perm (Fin w))
  sub : B ⊆ S
  big : 999 * w ≤ 1000 * B.card
  small : S.card ≤ w
  sep : ∀ {a}, a ∈ S → ∀ {b}, b ∈ S → a ≠ b → 9*w ≤ 10*pd a b
  invtest : ∀ b ∈ B, 1000 * pd (b*b) 1 ≤ w
  matched : ∀ b ∈ B, 999 * S.card ≤ 1000 * (S.filter (fun u ↦ ∃ v ∈ S,
    1000 * pd (b*u) v ≤ w)).card

end Cap713
