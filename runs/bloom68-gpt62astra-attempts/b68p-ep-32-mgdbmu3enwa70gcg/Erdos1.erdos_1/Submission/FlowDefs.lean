import FormalConjecturesUtil

/-! Data for the zero-carry construction. A list of sites specifies, in time
order, where to split a mass on the integer line between its two neighbors.
The potential is the numerator of the fraction reaching a bad terminal site,
with denominator two to the number of remaining steps. -/
namespace Erdos1Flow

/-- At the end, either endpoint is good (potential zero). -/
def pot (d : ℤ) : List ℤ → ℤ → ℤ
  | [], x => if |x| = d then 0 else 1
  | v :: vs, x => if x = v then pot d vs (v+1) + pot d vs (v-1) else 2 * pot d vs x

/-- Difference of the two successor numerators. -/
def bias (d : ℤ) (vs : List ℤ) (v : ℤ) : ℤ := pot d vs (v+1) - pot d vs (v-1)

/-- Odd pivot at every split. -/
def Valid (d : ℤ) : List ℤ → Prop
  | [] => True
  | v :: vs => Odd (bias d vs v) ∧ Valid d vs

/-- Weights of the split decisions, scaled to the denominator at the start. -/
def weights (d : ℤ) : (vs : List ℤ) → Fin vs.length → ℤ
  | [] => fun i => Fin.elim0 i
  | v :: vs => Fin.cons (bias d vs v) (fun i => 2 * weights d vs i)

/-- The block has one additional digit for the initial mass. -/
def blockWeights (d : ℤ) (vs : List ℤ) : Fin (vs.length + 1) → ℤ :=
  Fin.cons (pot d vs 1) (weights d vs)

def radix (d : ℤ) (vs : List ℤ) : ℤ := (2 : ℤ) ^ vs.length + pot d vs 1

/-- The modular relations in one block are true integer relations; if
nontrivial, their imbalance is the prescribed magnitude. -/
def HasBlock (d : ℤ) : Prop :=
  ∃ (n : ℕ) (q : ℤ) (b : Fin n → ℤ),
    0 < q ∧ 4 * q ≤ 3 * 2 ^ n ∧ (∀ i, |b i| ≤ q) ∧
    ∀ z : Fin n → ℤ, (∀ i, |z i| ≤ 1) → q ∣ (∑ i, b i * z i) →
      (∑ i, b i * z i) = 0 ∧ ((∀ i, z i = 0) ∨ |∑ i, z i| = d)

/-- Indexed version of a counterexample at constant `C`. -/
def HasSmallFamily (C : ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℕ) (N : ℕ),
    0 < N ∧ (∀ i, 0 < w i ∧ w i ≤ N) ∧
    (∀ z : Fin n → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, (w i : ℤ) * z i) = 0 → ∀ i, z i = 0) ∧
    (N : ℝ) ≤ C * 2 ^ n

end Erdos1Flow
