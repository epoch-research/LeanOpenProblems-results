import Submission.SpanZeroRectangle

/-!
# Complete zero rectangles over function fields of labels

A polynomial equation holding on an entire rectangle persists in the tensor product of
two germ fields, with the two classes of endpoint codes living in separate factors.
Nonvanishing is needed only at matched pairs. A single ultrafilter on the matched labels
makes any prescribed finite collection of coordinate planes generically dominant, using a
finite simultaneous curve-avoidance test. No irreducible carrier selection is used.
-/

namespace Erdos104.ProductExtraction

open Filter Finset
open scoped TensorProduct

variable {k I J : Type*} [Field k]

/-- Point evaluations on the Cartesian product separate tensors of scalar functions.
Neither set is required to be finite. -/
theorem function_tensor_eq_zero {t : (I → k) ⊗[k] (J → k)}
    (h : ∀ i j, Algebra.TensorProduct.productMap (Pi.evalAlgHom k _ i) (Pi.evalAlgHom k _ j) t = 0) :
    t = 0 := by
  classical
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset t
  let b := Module.Free.chooseBasis k (J → k)
  have hr (i : I) : ∑ z ∈ s, z.1 i • z.2 = 0 := by
    ext j
    simpa [Finset.sum_apply, Pi.smul_apply] using h i j
  apply (b.baseChange (I → k)).repr.injective
  ext c i
  have hi := congrArg (fun p => b.repr p c) (hr i)
  simpa [Finset.sum_apply, Finsupp.finsetSum_apply, Pi.smul_apply, mul_comm] using hi

variable {σ τ : Type*} {E L : Type*} [CommSemiring E] [CommSemiring L] [Algebra k E] [Algebra k L]

/-- Evaluate the two code lists in separate tensor factors. -/
noncomputable def tensorEval (x : σ → E) (y : τ → L) :
    MvPolynomial (σ ⊕ τ) k →ₐ[k] E ⊗[k] L :=
  MvPolynomial.aeval (Sum.elim (fun i => x i ⊗ₜ[k] (1:L)) (fun j => (1:E) ⊗ₜ[k] y j))

/-- Separate evaluation composes with any pair of maps into a common target. -/
lemma productMap_tensorEval {T : Type*} [CommSemiring T] [Algebra k T]
    (f : E →ₐ[k] T) (g : L →ₐ[k] T) (x : σ → E) (y : τ → L) (p : MvPolynomial (σ ⊕ τ) k) :
    Algebra.TensorProduct.productMap f g (tensorEval x y p) =
      MvPolynomial.aeval (Sum.elim (f ∘ x) (g ∘ y)) p := by
  unfold tensorEval
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext t; cases t <;> simp

lemma map_tensorEval {E' L' : Type*} [CommSemiring E'] [CommSemiring L']
    [Algebra k E'] [Algebra k L'] (f : E →ₐ[k] E') (g : L →ₐ[k] L')
    (x : σ → E) (y : τ → L) (p : MvPolynomial (σ ⊕ τ) k) :
    Algebra.TensorProduct.map f g (tensorEval x y p) = tensorEval (f ∘ x) (g ∘ y) p := by
  unfold tensorEval
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext t; cases t <;> simp

/-- Lift a complete rectangle using arbitrary algebra homomorphisms out of each
function algebra. For example they can be quotient maps to a pair of germ fields. -/
theorem tensorEval_eq_zero_of_rectangle (x : σ → I → k) (y : τ → J → k)
    (p : MvPolynomial (σ ⊕ τ) k)
    (h : ∀ i j, MvPolynomial.eval (Sum.elim (fun a => x a i) (fun b => y b j)) p = 0)
    (f : (I → k) →ₐ[k] E) (g : (J → k) →ₐ[k] L) : tensorEval (f ∘ x) (g ∘ y) p = 0 := by
  have ht : tensorEval x y p = 0 := function_tensor_eq_zero fun i j => by
    rw [productMap_tensorEval]
    exact h i j
  rw [← map_tensorEval, ht, map_zero]

variable (k) in
/-- Algebra structure from the inclusion of constant germs. -/
abbrev germAlgebra (v : Filter I) : Algebra k (Germ v k) :=
  Algebra.ofModule
    (fun r x y => by
      induction x,y using Germ.inductionOn₂ with | _ f g =>
        exact Germ.coe_eq.mpr (Eventually.of_forall fun i => mul_assoc r (f i) (g i)))
    (fun r x y => by
      induction x,y using Germ.inductionOn₂ with
      | _ f g => exact Germ.coe_eq.mpr (Eventually.of_forall fun i => by
          change f i * (r * g i) = r * (f i * g i); ring))

attribute [local instance] germAlgebra

/-- Quotient map from functions considered as a map of algebras. -/
def germHom (v : Filter I) : (I → k) →ₐ[k] Germ v k where
  __ := Germ.coeRingHom v
  commutes' a := by
    change (Germ.const a : Germ v k) = a • (1 : Germ v k)
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (mul_one a).symm)

/-- Polynomial values in a germ are represented by pointwise values. -/
lemma aeval_germ (v : Filter I) (s : σ → I → k) (p : MvPolynomial σ k) :
    MvPolynomial.aeval (germHom v ∘ s) p = germHom v (fun i => MvPolynomial.eval (fun a => s a i) p) := by
  change MvPolynomial.aeval (fun j => germHom v (s j)) p = _
  rw [← MvPolynomial.comp_aeval_apply]
  congr 1
  funext i
  exact MvPolynomial.comp_aeval_apply s (Pi.evalAlgHom k (fun _ : I => k) i) p

/-- The FIP hypothesis concerns honest *matching* labels: every finite set of plane tests
can simultaneously be avoided at one of them. The resulting four (or more) independent
pairs may live in the same germ field; no joint independence of all their coordinates is claimed. -/
theorem exists_plane_generic {A β : Type*} (z : A → β → I → k)
    (avoid : ∀ s : Finset (A × {p : MvPolynomial β k // p ≠ 0}), ∃ i : I, ∀ t ∈ s,
      MvPolynomial.eval (fun j => z t.1 j i) t.2.val ≠ 0) :
    ∃ v : Ultrafilter I, ∀ a : A, AlgebraicIndependent k (germHom (v : Filter I) ∘ z a) := by
  classical
  let Z (t : A × {p : MvPolynomial β k // p ≠ 0}) : Set I :=
    {i | MvPolynomial.eval (fun j => z t.1 j i) t.2.val ≠ 0}
  obtain ⟨v,hv⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (Set.range Z) (by
    intro T hT
    choose g hg using fun U : T => hT U.property
    obtain ⟨i,hi⟩ := avoid (Finset.univ.image g)
    refine ⟨i, fun U hU => ?_⟩
    change i ∈ ((⟨U,hU⟩ : T) : Set I)
    rw [← hg ⟨U,hU⟩]
    exact hi (g ⟨U,hU⟩) (by simp))
  refine ⟨v, fun a => algebraicIndependent_iff.mpr fun p hp => ?_⟩
  by_contra pn
  have hn : ∀ᶠ i in v, MvPolynomial.eval (fun j => z a j i) p ≠ 0 := hv ⟨(a,⟨p,pn⟩),rfl⟩
  rw [aeval_germ] at hp
  exact (Ultrafilter.eventually_not.mp hn) (Germ.coe_eq.mp hp)

/-- Evaluation in the two copies followed by identifying them recovers ordinary
pointwise evaluation on *matching* labels. -/
lemma diagonal_tensorEval (v : Filter I) (x : σ → I → k) (y : τ → I → k)
    (p : MvPolynomial (σ ⊕ τ) k) :
    Algebra.TensorProduct.productMap (AlgHom.id k (Germ v k)) (AlgHom.id k (Germ v k))
        (tensorEval (germHom v ∘ x) (germHom v ∘ y) p) =
      germHom v (fun i => MvPolynomial.eval (Sum.elim (fun a => x a i) (fun b => y b i)) p) := by
  rw [productMap_tensorEval]
  have hg : Sum.elim ((AlgHom.id k (Germ v k)) ∘ germHom v ∘ x)
      ((AlgHom.id k (Germ v k)) ∘ germHom v ∘ y) = germHom v ∘ Sum.elim x y := by
    funext t; cases t <;> rfl
  rw [hg, aeval_germ]
  congr 1; funext i; congr 2; funext t; cases t <;> rfl

/-- An eventual nonzero value on matching labels prevents identically zero in the tensor. -/
lemma tensorEval_ne_zero_of_diagonal (v : Ultrafilter I) (x : σ → I → k) (y : τ → I → k)
    (p : MvPolynomial (σ ⊕ τ) k)
    (h : ∀ᶠ i in v, MvPolynomial.eval (Sum.elim (fun a => x a i) (fun b => y b i)) p ≠ 0) :
    tensorEval (germHom (v : Filter I) ∘ x) (germHom (v : Filter I) ∘ y) p ≠ 0 := by
  intro he
  have hd := diagonal_tensorEval (v : Filter I) x y p
  rw [he, map_zero] at hd
  exact (Ultrafilter.eventually_not.mp h) (Germ.coe_eq.mp hd.symm)

/-- A cleared square identity on a complete rectangle gives a genuine square in the
fraction field of the tensor, even when the displayed denominator only stays nonzero
on the diagonally selected matching labels. -/
theorem square_tensor_of_cleared (v : Ultrafilter I) (x : σ → I → k) (y : τ → I → k)
    (P Q d : MvPolynomial (σ ⊕ τ) k)
    (h : ∀ i j, MvPolynomial.eval (Sum.elim (fun a => x a i) (fun b => y b j)) (P^2 - d*Q^2) = 0)
    (hq : ∀ᶠ i in v, MvPolynomial.eval (Sum.elim (fun a => x a i) (fun b => y b i)) Q ≠ 0)
    {F : Type*} [Field F] [Algebra (Germ (v : Filter I) k ⊗[k] Germ (v : Filter I) k) F]
    [IsFractionRing (Germ (v : Filter I) k ⊗[k] Germ (v : Filter I) k) F] :
    IsSquare (algebraMap _ F (tensorEval (germHom (v : Filter I) ∘ x) (germHom (v : Filter I) ∘ y) d)) := by
  let f := tensorEval (k := k) (germHom (v : Filter I) ∘ x) (germHom (v : Filter I) ∘ y)
  let g := algebraMap (Germ (v : Filter I) k ⊗[k] Germ (v : Filter I) k) F
  have hf : f (P^2 - d*Q^2) = 0 := tensorEval_eq_zero_of_rectangle x y _ h ..
  have ht : g (f P)^2 = g (f d)*g (f Q)^2 := by
    simpa [sub_eq_zero] using congrArg g hf
  have hn : g (f Q) ≠ 0 := fun he => (tensorEval_ne_zero_of_diagonal v x y Q hq)
    (IsFractionRing.injective _ F (he.trans (map_zero g).symm))
  use g (f P) / g (f Q)
  change g (f d) = _
  field_simp [hn]
  linear_combination -ht

end Erdos104.ProductExtraction
