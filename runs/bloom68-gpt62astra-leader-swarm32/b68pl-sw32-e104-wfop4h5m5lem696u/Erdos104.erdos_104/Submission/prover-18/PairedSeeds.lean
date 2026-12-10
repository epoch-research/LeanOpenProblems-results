import Submission.UnaryFlip

/-! # Both moving roles over one literal joint seed field

The row seeds depend on the original configuration parameter. The two unary label
spaces and their pushed ultrafilters may be different. On the actual mark scale the
seed field is *identical* for both roles, including the ordering issue caused by using
opposite rosters. The static site itself is supplied as an element of this same field.
-/

namespace Erdos104.PairedSeeds
open Filter SevenDegree SevenFiber StaticSeeds GermSeeds UnaryFlip

variable {I J N B C : Type*} {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Observe a row roster at one index scale. -/
def atRows (ν : I → N) (b : Fin 7 → N → K × K) : Fin 7 → I → K × K := fun j ↦ b j ∘ ν

/-- Literal seed subfield, with its original inclusion in the field of actual germs.
Using `toSubfield` removes scalar-tower casts from equalities between the two legs. -/
noncomputable def Sfield (V : Ultrafilter I) (f : F →+* K) (b c : Fin 7 → I → K × K) : Subfield (G V K) := by
  let _ := (rowHom V f).toAlgebra
  exact (seed V f b c).toSubfield

omit [Algebra F K] in
theorem Sfield_swap (V : Ultrafilter I) (f : F →+* K) (b c : Fin 7 → I → K × K) :
    Sfield V f c b = Sfield V f b c := by
  let _ := (rowHom V f).toAlgebra
  simp only [Sfield,seed,seedField,Set.union_comm]

/-- Actual static point as a pair of elements of the joint coefficient field. -/
noncomputable def staticPt (V : Ultrafilter I) (f : F →+* K) (b c : Fin 7 → I → K × K) (a : I → F × F) :
    Sfield V f b c × Sfield V f b c := by
  let _ := (rowHom V f).toAlgebra
  exact onPt (algebraMap (G V F) (seed V f b c)) (pt V a)

omit [Algebra F K] in
theorem staticPt_val (V : Ultrafilter I) (f : F →+* K) (b c : Fin 7 → I → K × K) (a : I → F × F) :
    onPt (algebraMap (Sfield V f b c) (G V K)) (staticPt V f b c a) = pt V (fun i ↦ onPt f (a i)) := rfl

/-- A unary witness list, with centers indexed only by this site occurrence. -/
structure Rows (V : Ultrafilter J) (π : J → I) (ν : I → N) (opp : Fin 7 → N → K × K)
    (t : StarOver F K) where
  p : I → K × K
  a : Fin 7 → I → F × F
  q : Fin 7 → I → K × K
  shape : ∀ᶠ i in V.map π, Shape SevenFiber.Circle (p i) (fun j ↦ onPt (algebraMap F K) (a j i))
    (fun j ↦ opp j (ν i)) (q · i)
  real : ∀ᶠ i in V.map π, t.amb (p i).1 = (p i).2

/-- Unary and joint ability for one site role. Both coordinate alternatives are
recovered in the unary site field. No finiteness or normality is asserted on the full
field of germs or on the compositum of many separate site fields. -/
structure Leg (V : Ultrafilter J) (π : J → I) (t : K →+* K) (Su : Subfield (G (V.map π) K))
    (S : Subfield (G V K)) (p : I → K × K) : Prop where
  unary_degree : QuadraticAtMost Su (pt (V.map π) p)
  joint_degree : QuadraticAtMost S (pt V (p ∘ π))
  other_compat :
    let x := pt (V.map π) p
    let y := pt V (p ∘ π)
    ∀ χ : Gal(fieldOf S y/S), χ ≠ 1 → ∃ σ : Gal(fieldOf Su x/Su), σ ≠ 1 ∧
      onPt (pull V π) (other x σ) = other y χ ∧
      (rowHom (V.map π) t) (other x σ).1 = (other x σ).2 ∧
      (other x σ).1 ≠ x.1 ∧ (other x σ).2 ≠ x.2

private theorem leg [CharZero F] (V : Ultrafilter J) (π : J → I) (ν : I → N) (η : J → N)
    (hπη : ν ∘ π = η) (t : StarOver F K) (b c : Fin 7 → N → K × K) (R : Rows V π ν c t)
    (hs : ∀ᶠ i in V.map π, ∀ j, t.amb (b j (ν i)).1 = (b j (ν i)).2 ∧ t.amb (c j (ν i)).1 = (c j (ν i)).2) :
    Leg V π t.amb (Sfield (V.map π) (algebraMap F K) (atRows ν b) (atRows ν c))
      (Sfield V (algebraMap F K) (atRows η b) (atRows η c)) R.p := by
  have h := actual V π t (atRows ν b) (atRows ν c) R.p R.a R.q R.shape (R.real.and hs)
  have pre (v : Fin 7 → N → K × K) : (fun j ↦ atRows ν v j ∘ π) = atRows η v := by
    subst η; rfl
  have H : Leg V π t.amb (Sfield (V.map π) (algebraMap F K) (atRows ν b) (atRows ν c))
      (Sfield V (algebraMap F K) (fun j ↦ atRows ν b j ∘ π) (fun j ↦ atRows ν c j ∘ π)) R.p :=
    ⟨h.1,h.2.1,h.2.2⟩
  simpa only [pre] using H

/-- Main paired endpoint, directly for arbitrary site-label projections on one family
of true marks. The joint base `S` is literally the same on both legs (not just isomorphic).
Common row information need agree only after projection from the actual mark roster. -/
theorem paired [CharZero F] (V : Ultrafilter J) (πB : J → B) (πC : J → C) (η : J → N)
    (νB : B → N) (νC : C → N) (hB : νB ∘ πB = η) (hC : νC ∘ πC = η)
    (t : StarOver F K) (b c : Fin 7 → N → K × K) (RB : Rows V πB νB c t) (RC : Rows V πC νC b t)
    (hs : ∀ᶠ e in V, ∀ j, t.amb (b j (η e)).1 = (b j (η e)).2 ∧ t.amb (c j (η e)).1 = (c j (η e)).2) :
    let f := algebraMap F K
    let S := Sfield V f (atRows η b) (atRows η c)
    Leg V πB t.amb (Sfield (V.map πB) f (atRows νB b) (atRows νB c)) S RB.p ∧
    Leg V πC t.amb (Sfield (V.map πC) f (atRows νC b) (atRows νC c)) S RC.p := by
  let f := algebraMap F K
  have htB : ∀ᶠ i in V.map πB, ∀ j, t.amb (b j (νB i)).1 = (b j (νB i)).2 ∧ t.amb (c j (νB i)).1 = (c j (νB i)).2 := by
    have e := hs; rw [← hB] at e; exact e
  have htC : ∀ᶠ i in V.map πC, ∀ j, t.amb (c j (νC i)).1 = (c j (νC i)).2 ∧ t.amb (b j (νC i)).1 = (b j (νC i)).2 := by
    have e : ∀ᶠ u in V, ∀ j, t.amb (c j (η u)).1 = (c j (η u)).2 ∧ t.amb (b j (η u)).1 = (b j (η u)).2 :=
      hs.mono fun _ he j ↦ (he j).symm
    rw [← hC] at e; exact e
  refine ⟨leg V πB νB η hB t b c RB htB,?_⟩
  have H := leg V πC νC η hC t c b RC htC
  rwa [Sfield_swap (V.map πC) f (atRows νC b) (atRows νC c),Sfield_swap V f (atRows η b) (atRows η c)] at H

end Erdos104.PairedSeeds
