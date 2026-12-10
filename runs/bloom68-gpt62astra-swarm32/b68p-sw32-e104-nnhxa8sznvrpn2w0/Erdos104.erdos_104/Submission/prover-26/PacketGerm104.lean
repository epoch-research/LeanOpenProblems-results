import FormalConjecturesUtil

/-!
# Coefficient germs and coordinate polynomials

`K U C` is the ultrapower of a field `C` at `U`, with mathlib's field structure.
It inherits algebraic closedness and characteristic zero. A map tending to the
coefficient filter induces the scalar map `pullHom`; install its algebra locally
with `letI := pullAlgebra (C := C) π h`, since the algebra depends on `π`.

`polyRep p` represents an individual polynomial, not a ring homomorphism out of
the germ field. Evaluation of these representatives commutes with pullback and
passage to germs. The variable type need not be finite: each polynomial already
has finite support.
-/

namespace Erdos104.PacketGerm

open Filter

variable {I J ι C : Type*} {F : Filter I} {G : Filter J}

/-- The ultrapower used as a coefficient field when `C` is a field. -/
abbrev K (U : Ultrafilter I) (C : Type*) := (U : Filter I).Germ C

/-- Natural number casts are constant germs, so a nontrivial filter preserves
characteristic zero. -/
instance instCharZero [AddMonoidWithOne C] [CharZero C] [NeBot F] : CharZero (F.Germ C) where
  cast_injective := fun {m n} h => Nat.cast_injective (R := C)
    ((Germ.const_inj (l := F) (a := (m : C)) (b := (n : C))).mp h)

/-- Lift a monic polynomial to one of the same degree over `I → C`; the monic
lift has a root in every coordinate, and their germ is a root downstairs. -/
instance instIsAlgClosed (U : Ultrafilter I) [Field C] [IsAlgClosed C] : IsAlgClosed (K U C) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hp
  let g : (I → C) →+* K U C := Germ.coeRingHom (U : Filter I)
  have hs : Function.Surjective g := fun z => Germ.inductionOn z fun f => ⟨f, rfl⟩
  obtain ⟨q, hq, hd, hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective hs p) hm
  let ev (i : I) := Pi.evalRingHom (fun _ : I => C) i
  have hex (i : I) : ∃ x : C, (q.map (ev i)).eval x = 0 := by
    apply IsAlgClosed.exists_root
    rw [hmon.degree_map, hd]
    exact (Polynomial.degree_pos_of_irreducible hp).ne'
  choose x hx using hex
  have hx' : q.eval x = 0 := by
    funext i
    change ev i (q.eval x) = 0
    rw [← Polynomial.eval_map_apply]
    exact hx i
  exact ⟨g x, by rw [← hq, Polynomial.eval_map_apply, hx', map_zero]⟩

/-- Pull back scalar germs along a function tending to the coefficient filter. -/
def pullHom [Semiring C] (π : J → I) (h : Tendsto π G F) : F.Germ C →+* G.Germ C where
  toFun z := z.compTendsto π h
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := Germ.inductionOn₂ x y fun _ _ => rfl
  map_mul' x y := Germ.inductionOn₂ x y fun _ _ => rfl

@[simp] theorem pullHom_coe [Semiring C] (π : J → I) (h : Tendsto π G F) (f : I → C) :
    pullHom π h (f : F.Germ C) = ((fun j => f (π j)) : G.Germ C) := rfl

/-- Algebra associated with a chosen pullback. This is not a global instance. -/
abbrev pullAlgebra [CommSemiring C] (π : J → I) (h : Tendsto π G F) :
    Algebra (F.Germ C) (G.Germ C) := (pullHom (C := C) π h).toAlgebra

/-- The scalar extension of a represented coefficient is represented by composition. -/
theorem algebraMap_coe [CommSemiring C] (π : J → I) (h : Tendsto π G F) (f : I → C) :
    letI := pullAlgebra (C := C) π h
    algebraMap (F.Germ C) (G.Germ C) (f : F.Germ C) = ((fun j => f (π j)) : G.Germ C) := rfl

section PolynomialRepresentatives

open MvPolynomial

variable [CommSemiring C]

/-- Choose representatives only for the coefficients in the finite support. -/
private noncomputable def liftPoly (p : MvPolynomial ι (F.Germ C)) : MvPolynomial ι (I → C) :=
  ∑ d ∈ p.support, monomial d (Quotient.out (coeff (R := F.Germ C) d p))

private theorem map_liftPoly (p : MvPolynomial ι (F.Germ C)) :
    MvPolynomial.map (Germ.coeRingHom F) (liftPoly p) = p := by
  have ho (z : F.Germ C) : Germ.coeRingHom F (Quotient.out z) = z := Quotient.out_eq z
  simp only [liftPoly, map_sum, map_monomial, ho, support_sum_monomial_coeff]

/-- Polynomial in coordinate `i`, obtained by taking the `i`-th component of
our finite coefficient lift. In particular no ring section of germs is used. -/
noncomputable def polyRep (p : MvPolynomial ι (F.Germ C)) (i : I) : MvPolynomial ι C :=
  MvPolynomial.map (Pi.evalRingHom (fun _ : I => C) i) (liftPoly p)

/-- Each coefficient of the coordinate polynomial represents the original coefficient. -/
theorem germ_coeff_polyRep (p : MvPolynomial ι (F.Germ C)) (d : ι →₀ ℕ) :
    ((fun i => coeff d (polyRep p i)) : F.Germ C) = coeff d p := by
  simp only [polyRep, coeff_map, Pi.evalRingHom_apply]
  change Germ.coeRingHom F (coeff d (liftPoly p)) = coeff d p
  rw [← coeff_map, map_liftPoly]

/-- Specialization can lose monomials but cannot introduce a new one. -/
theorem support_polyRep_subset (p : MvPolynomial ι (F.Germ C)) (i : I) :
    (polyRep p i).support ⊆ p.support := by
  classical
  intro d hd
  have hd' : d ∈ (liftPoly p).support := support_map_subset _ _ hd
  by_contra h
  apply mem_support_iff.mp hd'
  simp [liftPoly, coeff_sum, coeff_monomial, Finset.sum_ite_eq', h]

/-- A single degree bound works everywhere, not merely eventually. -/
theorem totalDegree_polyRep_le (p : MvPolynomial ι (F.Germ C)) (i : I) :
    (polyRep p i).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_polyRep_subset p i)

/-- At an ultrafilter, representatives of a nonzero polynomial are eventually nonzero. -/
theorem eventually_polyRep_ne_zero {U : Ultrafilter I} {p : MvPolynomial ι (K U C)} (hp : p ≠ 0) :
    ∀ᶠ i in U, polyRep p i ≠ 0 := by
  refine Ultrafilter.eventually_not.mpr fun hz => hp ?_
  ext d
  rw [coeff_zero, ← germ_coeff_polyRep p d]
  apply Germ.coe_eq.mpr
  filter_upwards [hz] with i hi
  simp [hi]

/-- Polynomial evaluation at a packet of germs is represented by coordinatewise
polynomial evaluation, using `π` only to select the coefficients. -/
theorem aeval_polyRep (π : J → I) (h : Tendsto π G F) (p : MvPolynomial ι (F.Germ C))
    (a : J → ι → C) :
    letI := pullAlgebra (C := C) π h
    aeval (fun t => ((fun j => a j t) : G.Germ C)) p =
      ((fun j => eval (a j) (polyRep p (π j))) : G.Germ C) := by
  let base : (I → C) →+* (J → C) := RingHom.pi fun j => Pi.evalRingHom (fun _ : I => C) (π j)
  let y (t : ι) (j : J) := a j t
  let v : J → C := eval₂ base y (liftPoly p)
  have hv (j : J) : v j = eval (a j) (polyRep p (π j)) := by
    change Pi.evalRingHom (fun _ : J => C) j (eval₂ base y (liftPoly p)) =
      eval (a j) (MvPolynomial.map _ (liftPoly p))
    rw [hom_eval₂, eval_map]
    rfl
  calc
    _ = eval₂ ((pullHom π h).comp (Germ.coeRingHom F)) (fun t => ((fun j => a j t) : G.Germ C))
        (liftPoly p) := by
      change eval₂ (pullHom π h) _ p = _
      conv_lhs => rw [← map_liftPoly p, eval₂_map]
    _ = Germ.coeRingHom G v := (hom_eval₂ (liftPoly p) base (Germ.coeRingHom G) y).symm
    _ = _ := congrArg (Germ.coeRingHom G) (funext hv)

/-- Convert an equality with a represented germ to an eventual equality on `J`. -/
theorem aeval_eq_iff_eventually (π : J → I) (h : Tendsto π G F) (p : MvPolynomial ι (F.Germ C))
    (a : J → ι → C) (b : J → C) :
    letI := pullAlgebra (C := C) π h
    aeval (fun t => ((fun j => a j t) : G.Germ C)) p = (b : G.Germ C) ↔
      ∀ᶠ j in G, eval (a j) (polyRep p (π j)) = b j := by
  rw [aeval_polyRep π h p a]
  exact Germ.coe_eq

/-- Vanishing of an algebraic test is equivalent to coordinatewise eventual vanishing. -/
theorem aeval_eq_zero_iff (π : J → I) (h : Tendsto π G F) (p : MvPolynomial ι (F.Germ C))
    (a : J → ι → C) :
    letI := pullAlgebra (C := C) π h
    aeval (fun t => ((fun j => a j t) : G.Germ C)) p = 0 ↔
      ∀ᶠ j in G, eval (a j) (polyRep p (π j)) = 0 :=
  aeval_eq_iff_eventually π h p a (fun _ => 0)

end PolynomialRepresentatives

end Erdos104.PacketGerm
