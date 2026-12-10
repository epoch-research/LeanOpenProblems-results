import Submission.PaletteBridge11

/-! The two-arm callback for the bad-pair estimate, using the selected packed flags. -/

namespace E713.Packing.Palette
open Erdos713.Mark

variable {V : Type*} [Fintype V] {J G : SimpleGraph V} {m cap : ℕ}

/-- This is definitionally `FitsArms J bag P.flag (LiftPair G m)` when importing
`RichOracle14` and `RichSelectMark2`. No bag-size condition is needed here:
the estimator itself supplies two distinct witnesses from each bag. -/
theorem fitsArms (P : Palette G J m cap) (bag : V → V → Finset V)
    (hbag : ∀ A a x, x ∈ bag A a → J.Adj A x ∧ J.Adj a x) :
    ∀ (A B a b : V) (T : Finset V), J.Adj a b → ∀ x y : Bool → V,
      (∀ z, x z ∈ bag A a) → (∀ z, y z ∈ bag B b) → x false ≠ x true → y false ≠ y true →
      (∀ z z', Disjoint (P.flag a (x z)) (P.flag b (y z'))) → (∀ z, Disjoint (P.flag a (x z)) T) →
      (∀ z, Disjoint (P.flag b (y z)) T) →
      ∃ Q : IncPalette G m (Bool.rec (motive := fun _ ↦ V) A B), Disjoint Q.foot T := by
  intro A B a b T hab x y hx hy hxn hyn cross avoidL avoidR
  refine P.incidence_of_commonNeighbors (Bool.rec (motive := fun _ ↦ V) a b)
    (Bool.rec (motive := fun _ ↦ Bool → V) x y) ?_ hab ?_ cross ?_
  · exact fun | false, z => hbag A a _ (hx z) | true, z => hbag B b _ (hy z)
  · exact fun | false => hxn | true => hyn
  · exact fun | false => avoidL | true => avoidR

end E713.Packing.Palette
