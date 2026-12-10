import Mathlib

/-! # Constant-valued specializations of independent clocks

We only use the field of germs to choose *one common specialization* of finitely
many field identities. There is no homomorphism evaluating a rational function
field at an ordinary scalar in its constant field. -/
namespace Audit104.RectangleIncidence
namespace Germs
noncomputable section
open Filter Set Polynomial
variable {I A B : Type*} [Field A] [Field B]

abbrev seq (U : Ultrafilter I) (A : Type*) [Field A] := Germ.coeRingHom (R := A) U.toFilter
abbrev fixed (U : Ultrafilter I) (A : Type*) [Field A] := (seq U A).comp (Pi.constRingHom I A)

/-- Map representatives pointwise. -/
def map (U : Ultrafilter I) (f : A →+* B) : Germ U.toFilter A →+* Germ U.toFilter B where
  toFun := Germ.map f
  map_one' := Germ.coe_eq.mpr <| .of_forall fun _ ↦ map_one f
  map_zero' := Germ.coe_eq.mpr <| .of_forall fun _ ↦ map_zero f
  map_add' := fun a b ↦ Germ.inductionOn₂ a b fun a b ↦ Germ.coe_eq.mpr <| .of_forall fun i ↦ f.map_add (a i) (b i)
  map_mul' := fun a b ↦ Germ.inductionOn₂ a b fun a b ↦ Germ.coe_eq.mpr <| .of_forall fun i ↦ f.map_mul (a i) (b i)

/-- Root selection is pointwise on a single ultrafilter-large set on which a
positive-degree coefficient does not vanish. -/
theorem closed (U : Ultrafilter I) [IsAlgClosed A] : IsAlgClosed (Germ U.toFilter A) := by
  classical
  refine IsAlgClosed.of_exists_root _ fun p hp hi ↦ ?_
  obtain ⟨P,hP⟩ := Polynomial.map_surjective (seq U A) (fun _ ↦ Quotient.exists_rep _) p
  let ev (i : I) := Pi.evalRingHom (fun _ : I ↦ A) i
  let Q (i : I) := P.map (ev i)
  have hc : seq U A (P.coeff p.natDegree) = 1 := by rw [← Polynomial.coeff_map,hP,hp.coeff_natDegree]
  have hpos : ∀ᶠ i in U, 0 < (Q i).degree := (Germ.coe_eq.mp hc).mono fun i h ↦
    natDegree_pos_iff_degree_pos.mp (hi.natDegree_pos.trans_le (le_natDegree_of_ne_zero (by
      simp only [Q, Polynomial.coeff_map]; exact h.trans_ne one_ne_zero)))
  let a i := if h : 0 < (Q i).degree then (IsAlgClosed.exists_root (Q i) h.ne').choose else 0
  have ha : ∀ᶠ i in U, (Q i).eval (a i) = 0 := hpos.mono fun i h ↦ by
    dsimp only [a]; rw [dif_pos h]; exact (IsAlgClosed.exists_root (Q i) h.ne').choose_spec
  use seq U A a
  rw [← hP,eval_map,eval₂_at_apply]
  apply Germ.coe_eq.mpr; apply ha.mono; intro i h
  exact ((eval₂_at_apply (p := P) (ev i) a).symm.trans (eval_map ..).symm).trans h

variable {k L ι : Type*} [Field k] [Field L] [Algebra k L] [Infinite k]
open MvPolynomial in
/-- In an ultrapower, an independent tuple over the entire diagonal field
can be represented by tuples with values in the small infinite field `k`.
Even the index type of the tuple need not be finite. -/
theorem generic (k L ι : Type*) [Field k] [Field L] [Algebra k L] [Infinite k] :
    let I := Finset (MvPolynomial ι L)
    ∃ (U : Ultrafilter I) (v : ι → I → k),
      letI := (fixed U L).toAlgebra
      AlgebraicIndependent L (fun j ↦ seq U L (fun i ↦ algebraMap k L (v j i))) := by
  classical
  let I := Finset (MvPolynomial ι L)
  have pick (s : I) : ∃ x : ι → k, ∀ p ∈ s, p ≠ 0 → eval (algebraMap k L ∘ x) p ≠ 0 := by
    let P := ∏ p ∈ s.erase 0, p
    have hn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (Finset.mem_erase.mp hp).1
    obtain ⟨x,hx⟩ : ∃ x : ι → k, eval (algebraMap k L ∘ x) P ≠ 0 := by
      by_contra! h
      apply hn; refine MvPolynomial.funext_set (fun _ ↦ range (algebraMap k L))
        (fun _ ↦ infinite_range_of_injective (algebraMap k L).injective) fun v hv ↦ ?_
      choose x hx using fun j ↦ hv j (mem_univ j)
      rw [show v = algebraMap k L ∘ x from funext fun j ↦ (hx j).symm,map_zero,h]
    simp only [P,map_prod,Finset.prod_ne_zero_iff] at hx
    exact ⟨x,fun p h h' ↦ hx p (Finset.mem_erase.mpr ⟨h',h⟩)⟩
  choose v hv using pick
  let U := Ultrafilter.of (atTop : Filter I)
  refine ⟨U,fun j i ↦ v i j,?_⟩
  let := (fixed U L).toAlgebra
  let e := fun i ↦ algebraMap k L ∘ v i
  let c : (I → L) →ₐ[L] Germ U.toFilter L := ⟨seq U L,fun _ ↦ rfl⟩
  let V j i := e i j
  apply algebraicIndependent_iff.mpr; intro p hp; by_contra hn
  have hg : seq U L (fun i ↦ eval (e i) p) = 0 := by
    have h : (fun i ↦ eval (e i) p) = aeval V p := by
      funext i; exact (comp_aeval_apply V (Pi.evalAlgHom L (fun _ : I ↦ L) i) p).symm
    rw [h]; exact (comp_aeval_apply V c p).trans hp
  have hh : ∀ᶠ i : I in U, {p} ≤ i := (eventually_ge_atTop ({p} : I)).filter_mono (Ultrafilter.of_le _)
  obtain ⟨s,hs,he⟩ := (hh.and (Germ.coe_eq.mp hg)).exists
  exact hv s p (hs (Finset.mem_singleton_self _)) hn he

end
end Germs
end Audit104.RectangleIncidence
