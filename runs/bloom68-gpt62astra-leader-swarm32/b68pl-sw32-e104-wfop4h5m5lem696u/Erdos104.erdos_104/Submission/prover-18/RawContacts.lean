import Submission.FunctionHeight

/-!
# Input scalar records for the bounded-owner contact theorem

The level of a mark stores the required precision minus one, so level zero is an actual
order-two contact. Caps involve true record multiplicities, not just simple pairs of sites.
-/
noncomputable section
namespace Erdos104.ScalarContact
open TauCeti Finset Erdos104.FunctionHeight
attribute [local instance] Classical.propDecidable Classical.decEq

structure Raw {k F : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (I J : Type*) [Fintype I] (H K : ℕ) where
  marks : Finset J
  x : I → F
  injective : Function.Injective x
  height_le : ∀ i, height hF (x i) ≤ H
  l : J → I
  r : J → I
  place : J → Place k F
  level : J → ℕ
  left_regular : ∀ j ∈ marks, 0 ≤ (place j).ord (x (l j))
  right_regular : ∀ j ∈ marks, 0 ≤ (place j).ord (x (r j))
  distinct : ∀ j ∈ marks, l j ≠ r j
  contact : ∀ j ∈ marks, 2*((level j+1:ℕ):ℤ) ≤ (place j).ord (x (r j)-x (l j))
  incidence : ∀ i v h, (marks.filter (fun j => (l j=i ∨ r j=i) ∧ (place j,level j)=(v,h))).card ≤ K
  pairCap : ∀ i t, (marks.filter (fun j => l j=i ∧ r j=t)).card ≤ K*H
  layerCap : (marks.image fun j => (place j,level j)).card ≤ K*Fintype.card I*H

end Erdos104.ScalarContact
