import Submission.Lower.Base
import Submission.Lower.GridRows
import Submission.Lower.GridSolve
import Submission.Lower.GridCover

/-! # Generic parameters for interpolation grids -/

namespace RootPow571
namespace GridAux
open MvPolynomial
open scoped Classical Matrix
noncomputable section

variable {I O E V : Type} [Fintype I] [Fintype E] {t : ℕ}

/-- Original vertex variables, coefficients of the free columns, and an inverse determinant. -/
private abbrev IncVars (V O : Type) {E M : Type} (j : E ↪ M) := V ⊕ (O × Free j) ⊕ Unit

/-- One incidence chart for the given pattern and pivot. Applied to `X`, its outputs
are polynomials over the base field; applied to an assignment, they are their values. -/
private def incidence {R : Type} [CommRing R] (inp : E → I → V) (out : E → O → V)
    (proj : Fin t → V) (j : E ↪ Mon I (Fintype.card E)) (s : IncVars V O j → R) :
    Fin t ⊕ (O × Mon I (Fintype.card E)) → R :=
  let y v := s (.inl v)
  let A := evalMatrix fun e i ↦ y (inp e i)
  Sum.elim (fun i ↦ y (proj i)) (fun om ↦
    fill j A (fun e ↦ y (out e om.1)) (fun a ↦ s (.inr (.inl (om.1, a))))
      (s (.inr (.inr ()))) om.2)

private theorem incidence_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (inp : E → I → V) (out : E → O → V) (proj : Fin t → V) (j : E ↪ Mon I (Fintype.card E))
    (s : IncVars V O j → R) :
    (fun a ↦ φ (incidence inp out proj j s a)) = incidence inp out proj j (φ ∘ s) := by
  have hA (x : E → I → R) : (evalMatrix x).map φ = evalMatrix (fun e i ↦ φ (x e i)) := by
    ext e m
    simp [evalMatrix]
  funext a
  cases a with
  | inl i => rfl
  | inr om => simp only [incidence, Sum.elim_inr, map_fill, hA, Function.comp_def]

/-- Lift a genuine incidence witness to one of the charts over its field. -/
private theorem incidence_hit {k K : Type} [Field k] [Field K] [Algebra k K]
    (inp : E → I → V) (out : E → O → V) (proj : Fin t → V)
    (c : O × Mon I (Fintype.card E) → K) (z : Fin t → K) (y : V → K)
    (hz : ∀ i, y (proj i) = z i) (hx : Function.Injective (fun e i ↦ y (inp e i)))
    (hc : ∀ e o, coordEval (E := E) (fun o m ↦ c (o,m)) (fun i ↦ y (inp e i)) o = y (out e o)) :
    ∃ j : E ↪ Mon I (Fintype.card E), ∃ w : IncVars V O j → K,
      (fun a ↦ aeval w (incidence inp out proj j (X (R := k)) a)) = Sum.elim z c := by
  let A := evalMatrix fun e i ↦ y (inp e i)
  obtain ⟨j,hj⟩ := exists_pivot _ hx
  let w : IncVars V O j → K := Sum.elim y
    (Sum.elim (fun oa ↦ c (oa.1,oa.2.1)) (fun _ ↦ (A.submatrix id j).det⁻¹))
  refine ⟨j,w,?_⟩
  let φ : MvPolynomial (IncVars V O j) k →+* K := (aeval w).toRingHom
  have hφ : φ ∘ X = w := by funext i; exact aeval_X _ _
  change (fun a ↦ φ (incidence inp out proj j X a)) = _
  rw [incidence_map, hφ]
  funext a
  cases a with
  | inl i => exact hz i
  | inr om =>
    obtain ⟨o,m⟩ := om
    have h : A *ᵥ (fun m ↦ c (o,m)) = fun e ↦ y (out e o) := by
      funext e
      simpa only [A, Matrix.mulVec, dotProduct, evalMatrix, coordEval, mul_comm] using hc e o
    exact congrFun (fill_eq j A _ (fun m ↦ c (o,m)) h hj) m

end
end GridAux

open GridAux MvPolynomial
open scoped Classical

/-- Deterministic generic parameters for the incidence constraints of `GridPrinciple`. -/
theorem gridPrinciple : RootPow571.GridPrinciple := by
  intro t I O E V P _ _ _ _ _ hdim inp out proj
  let M := Mon I (Fintype.card E)
  let J := P × (E ↪ M)
  let D (q : J) := IncVars V O q.2
  let f (q : J) : (Fin t ⊕ (O × M)) → MvPolynomial (D q) (ZMod 2) :=
    incidence (inp q.1) (out q.1) (proj q.1) q.2 X
  have hd (q : J) : Fintype.card (D q) < t + Fintype.card (O × M) := by
    change Fintype.card (IncVars V O q.2) < _
    simp only [IncVars, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
    rw [← card_splitCols q.2, Nat.mul_add]
    omega
  obtain ⟨B,N,h⟩ := boundInjectiveCharts D hd f
  refine ⟨B,N,?_⟩
  intro K _ _ _ hK
  obtain ⟨c,hc⟩ := h K hK
  refine ⟨fun o m ↦ c (o,m), ?_⟩
  intro S hS
  apply hc S
  intro z hz hm
  obtain ⟨p,y,hz',hx,hout⟩ := hS z hz hm
  obtain ⟨j,w,hw⟩ := incidence_hit (k := ZMod 2) (inp p) (out p) (proj p) c z y hz' hx hout
  exact ⟨(p,j),w,hw⟩

end RootPow571
