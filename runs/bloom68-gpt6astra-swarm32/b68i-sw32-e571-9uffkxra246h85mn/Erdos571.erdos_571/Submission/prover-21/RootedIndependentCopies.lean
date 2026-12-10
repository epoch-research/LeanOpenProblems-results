import Submission.GenericFiber23
import Submission.RootedCopyGerms

/-!
# Algebraically independent rooted copies in a germ field

An infinite fixed-color rooted-copy fiber yields copies in a single ultrapower
whose values at one common free coordinate are algebraically independent over
the entire original field. All copies retain the original coefficients and roots
under the constant embedding. This is an adapter between the canonical
`GenericFiber` and `RootedCopyGerms` APIs, not a fiber-finiteness theorem.

No algebraic-closedness assumption is used. The copy index `J` and polynomial-row
index `κ` need not be finite. All type universes are independent.
-/

noncomputable section

namespace Erdos571.RootedIndependentCopies

open Filter
open Erdos571.RootedCopyGerms

universe uM uη uκ uV uK uJ uA uk

variable {M : Type uM} {η : Type uη} {κ : Type uκ} {V : Type uV}
  {K : Type uK} [Fintype M] [Field K]

/-- Fixed coefficients and roots pass to germs through the constant field
embedding. This also identifies the two canonical coordinatewise-germ APIs. -/
theorem tuple_mem_colorFiber_const [Finite η] {A : Type uA}
    (U : Ultrafilter A) (G : SimpleGraph V) (R : Set V)
    (mon : M → ((η ⊕ η) →₀ ℕ)) (side : V → Bool)
    (c : κ × M → K) (r : RootCoord R η → K) (x : A → FreeCoord R η → K)
    (hx : ∀ᶠ a in (U : Filter A), x a ∈ colorFiber G R mon side c r) :
    GenericFiber.tuple (U : Filter A) x ∈ colorFiber G R mon side
      (GenericFiber.constantHom (U : Filter A) ∘ c)
      (GenericFiber.constantHom (U : Filter A) ∘ r) := by
  exact RootedCopyGerms.tuple_mem_colorFiber U G R mon side
    (fun _ => c) (fun _ => r) x hx

/-- An infinite rooted-copy fiber has arbitrarily many copies in one germ
extension, all with the mapped constant coefficients and roots, and with their
values at one fixed free coordinate algebraically independent over `K`.

The field structure on `L` is the canonical ultrafilter-germ field structure;
the displayed algebra structure is the constant embedding `K →+* L`.
The result holds for every `J`, in particular for every finite desired family. -/
theorem exists_independent_copies [Finite V] [Finite η]
    (G : SimpleGraph V) (R : Set V) (mon : M → ((η ⊕ η) →₀ ℕ))
    (side : V → Bool) (c : κ × M → K) (r : RootCoord R η → K)
    (hinfinite : (colorFiber G R mon side c r).Infinite) (J : Type uJ) :
    ∃ U : Ultrafilter (J → colorFiber G R mon side c r),
      let L := Germ (U : Filter (J → colorFiber G R mon side c r)) K
      letI : Algebra K L :=
        (GenericFiber.constantHom
          (U : Filter (J → colorFiber G R mon side c r))).toAlgebra
      ∃ (x : J → FreeCoord R η → L) (i : FreeCoord R η),
        (∀ j, x j ∈ colorFiber G R mon side
          (algebraMap K L ∘ c) (algebraMap K L ∘ r)) ∧
        AlgebraicIndependent K (fun j => x j i) := by
  let : Infinite (colorFiber G R mon side c r) := hinfinite.to_subtype
  obtain ⟨U, i, hi⟩ := GenericFiber.exists_algebraicallyIndependent_copies
    (fun a : colorFiber G R mon side c r => a.1) Subtype.val_injective J
  refine ⟨U, ?_⟩
  let L := Germ (U : Filter (J → colorFiber G R mon side c r)) K
  let : Algebra K L :=
    (GenericFiber.constantHom
      (U : Filter (J → colorFiber G R mon side c r))).toAlgebra
  refine ⟨fun j => GenericFiber.tuple (U : Filter (J → colorFiber G R mon side c r))
    (fun a => (a j).1), i, ?_, hi⟩
  intro j
  exact tuple_mem_colorFiber_const U G R mon side c r (fun a => (a j).1)
    (Eventually.of_forall fun a => (a j).2)

/-- If the coefficients were already generic over a base field `k`, the new
selected coordinates are jointly algebraically independent with their mapped
coefficients over `k`. The `Sum.inl` variables are the new copy coordinates;
the `Sum.inr` variables are the original coefficients.

The `k`-algebra structure is explicitly the composite `k → K → L`, so the
constant embeddings form a scalar tower. Joint independence is exactly
`AlgebraicIndependent.sumElim_comp`. -/
theorem exists_jointly_independent_copies {k : Type uk} [Field k] [Algebra k K]
    [Finite V] [Finite η]
    (G : SimpleGraph V) (R : Set V) (mon : M → ((η ⊕ η) →₀ ℕ))
    (side : V → Bool) (c : κ × M → K) (r : RootCoord R η → K)
    (hc : AlgebraicIndependent k c)
    (hinfinite : (colorFiber G R mon side c r).Infinite) (J : Type uJ) :
    ∃ U : Ultrafilter (J → colorFiber G R mon side c r),
      let L := Germ (U : Filter (J → colorFiber G R mon side c r)) K
      letI : Algebra K L :=
        (GenericFiber.constantHom
          (U : Filter (J → colorFiber G R mon side c r))).toAlgebra
      letI : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
      ∃ (x : J → FreeCoord R η → L) (i : FreeCoord R η),
        (∀ j, x j ∈ colorFiber G R mon side
          (algebraMap K L ∘ c) (algebraMap K L ∘ r)) ∧
        AlgebraicIndependent K (fun j => x j i) ∧
        AlgebraicIndependent k (Sum.elim (fun j => x j i) (algebraMap K L ∘ c)) := by
  obtain ⟨U, hU⟩ := exists_independent_copies G R mon side c r hinfinite J
  refine ⟨U, ?_⟩
  let L := Germ (U : Filter (J → colorFiber G R mon side c r)) K
  let : Algebra K L :=
    (GenericFiber.constantHom
      (U : Filter (J → colorFiber G R mon side c r))).toAlgebra
  let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  -- Infer the scalar actions from these algebras rather than `Germ.instSMul`.
  let := IsScalarTower.of_algebraMap_eq (R := k) (S := K) (A := L) fun _ => rfl
  obtain ⟨x, i, hx, hi⟩ := hU
  exact ⟨x, i, hx, hi, hc.sumElim_comp hi⟩

end Erdos571.RootedIndependentCopies
