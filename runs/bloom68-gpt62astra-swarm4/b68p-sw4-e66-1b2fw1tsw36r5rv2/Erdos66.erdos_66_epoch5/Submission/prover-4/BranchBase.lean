import FormalConjecturesUtil

namespace Erdos66.Branch

noncomputable def mulMat {R : Type} [CommRing R] {b : ℕ}
    (e : Module.Basis (Fin b) ℤ R) (a : R) : Matrix (Fin b) (Fin b) ℤ :=
  fun i j ↦ e.repr (a * e i) j

structure RadicalOrder {ι : Type} (s : ι → ℤ) where
  carrier : Type
  [commRing : CommRing carrier]
  [isDomain : IsDomain carrier]
  [charZero : CharZero carrier]
  [finiteZ : Module.Finite ℤ carrier]
  [freeZ : Module.Free ℤ carrier]
  root : ι → carrier
  root_sq : ∀ i, root i ^ 2 = (s i : carrier)
  eval_exists (p : ℕ) [Fact p.Prime] (hs : ∀ i, IsSquare (s i : ZMod p)) :
    Nonempty (carrier →+* ZMod p)

attribute [instance] RadicalOrder.commRing RadicalOrder.isDomain RadicalOrder.charZero
    RadicalOrder.finiteZ RadicalOrder.freeZ

end Erdos66.Branch
