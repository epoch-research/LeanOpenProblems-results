import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.SimpleRing.Basic

/-! Finite-height capture. -/

namespace Erdos104.GermFlatten15

open Filter

variable {ι τ A B C D : Type*} (u : Ultrafilter ι) (U : Ultrafilter τ)

def prodUltra : Ultrafilter (τ × ι) :=
  U.bind fun j => u.map (Prod.mk j)

theorem eventually_prodUltra {p : τ × ι → Prop} :
    (∀ᶠ x in prodUltra u U, p x) ↔ ∀ᶠ j in U, ∀ᶠ i in u, p (j, i) := Iff.rfl

theorem ofFun_eq_iff_rows (f g : τ × ι → B) :
    (Germ.ofFun f : Germ (prodUltra u U : Filter (τ × ι)) B) = Germ.ofFun g ↔
      ∀ᶠ j in U, (Germ.ofFun (fun i => f (j, i)) : Germ (u : Filter ι) B) =
        Germ.ofFun (fun i => g (j, i)) := by
  rw [Germ.coe_eq]
  exact (eventually_prodUltra u U).trans <| eventually_congr <|
    Eventually.of_forall fun _ => Germ.coe_eq.symm

private theorem ofFun_out {l : Filter ι} (z : Germ l B) : Germ.ofFun (Quotient.out z) = z :=
  Quotient.out_eq z

noncomputable def flattenMap (e : A → Germ (u : Filter ι) B) :
    Germ (U : Filter τ) A → Germ (prodUltra u U : Filter (τ × ι)) B :=
  Germ.map' (fun f p => Quotient.out (e (f p.1)) p.2) fun _ _ h =>
    (eventually_prodUltra u U).2 <| h.mono fun _ hj =>
      Eventually.of_forall fun i => congrArg (fun a => Quotient.out (e a) i) hj

theorem flattenMap_ofFun (e : A → Germ (u : Filter ι) B) (f : τ → A) :
    flattenMap u U e (Germ.ofFun f) = Germ.ofFun (fun p => Quotient.out (e (f p.1)) p.2) := rfl

theorem flattenMap_ofFun_eq_iff (e : A → Germ (u : Filter ι) B) (f : τ → A) (g : τ × ι → B) :
    flattenMap u U e (Germ.ofFun f) = Germ.ofFun g ↔
      ∀ᶠ j in U, e (f j) = Germ.ofFun (fun i => g (j, i)) := by
  rw [flattenMap_ofFun, ofFun_eq_iff_rows]
  simp only [ofFun_out]

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S] (e : R →+* Germ (u : Filter ι) S)

noncomputable def flatten : Germ (U : Filter τ) R →+* Germ (prodUltra u U : Filter (τ × ι)) S where
  toFun := flattenMap u U e
  map_zero' := (flattenMap_ofFun_eq_iff u U e 0 0).mpr <| Eventually.of_forall fun _ => e.map_zero
  map_one' := (flattenMap_ofFun_eq_iff u U e 1 1).mpr <| Eventually.of_forall fun _ => e.map_one
  map_add' x y := Germ.inductionOn₂ x y fun f g => by
    refine (flattenMap_ofFun_eq_iff u U e (f + g) _).2 (Eventually.of_forall fun j => ?_)
    change e (f j + g j) = Germ.ofFun (Quotient.out (e (f j))) + Germ.ofFun (Quotient.out (e (g j)))
    simp only [ofFun_out, map_add]
  map_mul' x y := Germ.inductionOn₂ x y fun f g => by
    refine (flattenMap_ofFun_eq_iff u U e (f * g) _).2 (Eventually.of_forall fun j => ?_)
    change e (f j * g j) = Germ.ofFun (Quotient.out (e (f j))) * Germ.ofFun (Quotient.out (e (g j)))
    simp only [ofFun_out, map_mul]

end Semiring

variable {F K : Type*} [Field F] [Semiring K] [Nontrivial K]

end Erdos104.GermFlatten15
