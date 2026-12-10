import FormalConjecturesUtil

/-!
# Finite abelian encoders for distinct sums

An encoder assigns a group element to each index. Differences between subset
indicators are integer vectors with entries in `{-1,0,1}`. The encoder is
`Balanced` when its kernel contains no nonzero such vector of coordinate sum
zero; equivalently, it distinguishes all subsets of each fixed cardinality.
`Gap` quantifies how far the coordinate sum of a nonzero relation is from zero.
-/

namespace DSS

structure Enc (ι : Type) where
  G : Type
  [finG : Fintype G]
  [grp : AddCommGroup G]
  g : ι → G

attribute [instance] Enc.finG Enc.grp

def Enc.eval {ι : Type} [Fintype ι] (e : Enc ι) (w : ι → ℤ) : e.G := ∑ i, w i • e.g i

def Small {ι : Type} (w : ι → ℤ) : Prop := ∀ i, -1 ≤ w i ∧ w i ≤ 1

def Balanced {ι : Type} [Fintype ι] (e : Enc ι) : Prop :=
  ∀ w, Small w → e.eval w = 0 → (∑ i, w i) = 0 → w = 0

def Gap {ι : Type} [Fintype ι] (e : Enc ι) (t : ℕ) : Prop :=
  ∀ w, Small w → e.eval w = 0 → w ≠ 0 → (t : ℤ) ≤ |∑ i, w i|

def Good (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective

end DSS
