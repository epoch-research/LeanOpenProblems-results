import Submission.PrimeColorDigits
import Submission.PrimeKernel

/-! Prime-field branch separator: common bundle for bounded digit lifts. -/
namespace PrimeColor

/-- A coarse digit observation consists of the bucket of width `T` and the parity. -/
abbrev Bucket (d e M T : ℕ) := Fin e → Fin d → Fin (M / T + 1) × Fin 2

/-- Base-`M` digits in a chosen basis, for a family `r` of integral lifts. -/
structure Tape {O : Type*} [CommRing O] {d : ℕ} (b : Module.Basis (Fin d) ℤ O)
    {V : Type*} (r : V → O) (e M T : ℕ) where
  digit : V → Fin e → O
  bucket : V → Bucket d e M T
  offset : O
  recover : ∀ v, r v + offset = ∑ l : Fin e, ((M : ℤ) ^ (l : ℕ)) • digit v l
  bounded : ∀ v l i, 0 ≤ b.repr (digit v l) i ∧ b.repr (digit v l) i < (M : ℤ)
  close : ∀ {v w}, bucket v = bucket w → ∀ l i,
    (b.repr (digit v l) i - b.repr (digit w l) i).natAbs < T
  parity : ∀ {v w}, bucket v = bucket w → ∀ l i,
    Even (b.repr (digit v l) i + b.repr (digit w l) i)

/-- Certificate needed by the finite-field separator: the digit-column sums and
projective directions are independent of the coarse-colliding multiplier. -/
structure PairLines {O V : Type*} [CommRing O] (U : Finset O) {e : ℕ}
    (dig : V → Fin e → O) (v w : O → V) : Prop where
  sums : ∀ i ∈ U, ∀ j ∈ U, ∀ l, dig (v i) l + dig (w i) l = dig (v j) l + dig (w j) l
  crosses : ∀ i ∈ U, ∀ j ∈ U, ∀ l,
    j * (dig (v i) l - dig (w i) l) = i * (dig (v j) l - dig (w j) l)

end PrimeColor
