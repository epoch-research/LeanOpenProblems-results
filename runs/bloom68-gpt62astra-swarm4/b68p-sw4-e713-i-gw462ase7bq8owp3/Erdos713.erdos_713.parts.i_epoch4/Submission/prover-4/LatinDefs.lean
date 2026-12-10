import FormalConjecturesUtil

open Finset
open scoped Classical
namespace E713.Scale

/-- A partial Latin table in a common padded alphabet, with a diagonal rectangle law. -/
structure Table (m : ℕ) where
  cell : Fin m → Fin m → Fin m → Prop
  sym_unique : ∀ {r c s s'}, cell r c s → cell r c s' → s = s'
  col_unique : ∀ {r c c' s}, cell r c s → cell r c' s → c = c'
  row_unique : ∀ {r r' c s}, cell r c s → cell r' c s → r = r'
  rect : ∀ {r r' c c' d x y}, cell r c d → cell r c' x → cell r' c y → cell r' c' d → x = y

noncomputable def Table.occupied {m : ℕ} (T : Table m) : Finset (Fin m × Fin m) :=
  univ.filter fun q ↦ ∃ s, T.cell q.1 q.2 s
noncomputable abbrev Table.filled {m : ℕ} (T : Table m) : ℕ := T.occupied.card

/-- Unnormalized Hamming mismatch count. -/
noncomputable def err {m : ℕ} (p q : Equiv.Perm (Fin m)) : ℕ :=
  (univ.filter fun x ↦ p x ≠ q x).card

/-- Normalized and completed rows, retaining the partial table's active inputs. -/
structure DenseRows (m : ℕ) (e : ℝ) where
  A : Finset (Equiv.Perm (Fin m))
  act : Equiv.Perm (Fin m) → Finset (Fin m)
  card_le : A.card ≤ m
  card_ge : (1-e)*(m:ℝ) ≤ A.card
  full : ∀ u∈A, (1-e)*(m:ℝ) ≤ (act u).card
  det : ∀ {u v}, u∈A → v∈A → ∀ {x}, x∈act u → x∈act v → u x = v x → u=v
  inv_bound : ∀ u∈A, (err (u*u) 1 : ℝ) ≤ 4*e*m
  comm_bound : ∀ u∈A, ∀ v∈A, (err (u*v) (v*u) : ℝ) ≤ 12*e*m

end E713.Scale
