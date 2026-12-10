import FormalConjecturesUtil

/-! # Finite near-Latin data for the dyadic incidence candidate

`ham` is unnormalized Hamming distance. `RoundData` records separation and approximate
multiplication of a near-complete collection of permutations, and the predominance of
relative involutions. All cardinal error budgets are absolute counts.
-/

open Fintype Finset
open scoped Classical
namespace Rigidity713
variable {V : Type*} [Fintype V]
noncomputable def ham (f g : Equiv.Perm V) : ℕ :=
  (univ.filter (fun x => f x ≠ g x)).card

structure RoundData (g : V → Equiv.Perm V) (S : Finset V) (e : ℕ) : Prop where
  fewBad : (univ \ S).card ≤ e
  sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → card V ≤ ham (g x) (g y) + 2 * e
  close : ∀ x ∈ S, (univ.filter (fun y => e < ham (g x * g y) (g (g x y)))).card ≤ e
  invol : ∃ y ∈ S, (univ.filter (fun x => e < ham ((g x * (g y)⁻¹)^2) 1)).card ≤ e

/-- Present cells are indexed by a column and a symbol. `f i z` gives the row.
    Each column comes with an arbitrary permutation completion. -/
structure NearLatin (f : V → Equiv.Perm V) (present : V → V → Prop) : Prop where
  latin : ∀ i j z, present i z → present j z → f i z = f j z → i = j
  rectangle : ∀ i j z, present i z → present j z →
    present i ((f i).symm (f j z)) → present j ((f j).symm (f i z)) →
    (f i).symm (f j z) = (f j).symm (f i z)

noncomputable def holes (present : V → V → Prop) : ℕ :=
  (univ.filter (fun p : V × V => ¬ present p.1 p.2)).card
end Rigidity713
