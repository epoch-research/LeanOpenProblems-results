import Submission.LowPoly

/-! Finite Vandermonde charts for the edge constraints. -/
namespace E571.Low
noncomputable section
open Finset MvPolynomial Function Matrix

abbrev Coeff (K I O : Type) (m : ℕ) := (I → K) × O × Fin m

variable {K I O : Type} [Field K] [Fintype K] [Fintype I] {m : ℕ}

def block {R : Type} [CommRing R] [Algebra K R] (g : I → K) (x : I → R) (u : Fin m → R) : R :=
  ∑ k : Fin m, (proj g x) ^ (k : ℕ) * u k

omit [Fintype K] in
@[simp] theorem map_block {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (g : I → K) (x : I → R) (u : Fin m → R) :
    f (block g x u) = block g (fun d ↦ f (x d)) (fun k ↦ f (u k)) := by simp [block]

open scoped Classical in
def response {R : Type} [CommRing R] [Algebra K R] (c : Coeff K I O m → R)
    (x : I → R) (o : O) : R := ∑ g, block g x (fun k ↦ c (g,o,k))

open scoped Classical in
private theorem response_split {R : Type} [CommRing R] [Algebra K R] (c : Coeff K I O m → R)
    (x : I → R) (o : O) (g : I → K) :
    response c x o = block g x (fun k ↦ c (g,o,k)) +
      ∑ j : {j // j ≠ g}, block j.val x (fun k ↦ c (j.val,o,k)) := by
  let f (j : I → K) := block j x (fun k ↦ c (j,o,k))
  change ∑ j, f j = f g + _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ j = g) f]
  congr 1
  simp only [Fintype.sum_unique]
  exact congrArg f (default : {j // j = g}).property

omit [Fintype K] in
/-- Cramer's rule with the inverse determinant supplied as a separate parameter. -/
private theorem recover {R S : Type} [CommRing R] [Field S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (M : Matrix (Fin m) (Fin m) R) (N : Matrix (Fin m) (Fin m) S)
    (y : Fin m → R) (z : R) (v : Fin m → S) (hm : f.mapMatrix M = N)
    (hy : f ∘ y = N *ᵥ v) (hz : f z = N.det⁻¹) (hd : N.det ≠ 0) (k : Fin m) :
    f (z * (M.adjugate *ᵥ y) k) = v k := by
  have hh : M.adjugate.map f.toRingHom = N.adjugate := (f.map_adjugate M).trans (congrArg _ hm)
  rw [map_mul, hz, ← AlgHom.coe_toRingHom, RingHom.map_mulVec]
  change N.det⁻¹ * (M.adjugate.map f.toRingHom *ᵥ (f ∘ y)) k = v k
  rw [hh]
  rw [hy, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ hd]

variable {V T : Type} [Fintype V] [Fintype O] [Fintype T]

/-- Parameterizing on one specified projection chart. Vertex coordinates are labelled by `V`:
`xin`, `zout`, and `mark` merely select labels, and may all repeat labels. -/
private theorem chart_relation (hdim : Fintype.card V + 1 < Fintype.card O * m + Fintype.card T)
    (xin : Fin m → I → V) (zout : Fin m → O → V) (mark : T → V) (g : I → K) :
    ∃ R : MvPolynomial (T ⊕ Coeff K I O m) K, R ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (c : Coeff K I O m → F) (v : V → F),
        Injective (fun i ↦ proj g (v ∘ xin i)) →
        (∀ i o, response c (v ∘ xin i) o = v (zout i o)) →
        aeval (Sum.elim (v ∘ mark) c) R = 0 := by
  classical
  let J := I → K
  let H := {j : J // j ≠ g}
  let U := V ⊕ Unit ⊕ H × O × Fin m
  let Y := MvPolynomial U K
  have hcount : Fintype.card H + 1 = Fintype.card J := by
    have hn : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨g⟩
    dsimp [H]
    rw [Fintype.card_subtype_compl (· = g), Fintype.card_subtype_eq]
    change (Fintype.card J - 1) + 1 = Fintype.card J
    omega
  have hUV : Fintype.card U < Fintype.card (T ⊕ Coeff K I O m) := by
    simp only [U, Coeff, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    change _ < Fintype.card T + Fintype.card J * _
    rw [← hcount, Nat.add_mul, one_mul]
    omega
  let xv (i : Fin m) (d : I) : Y := X (.inl (xin i d))
  let M := vandermonde (fun i ↦ proj g (xv i))
  let free (j : H) (o : O) (k : Fin m) : Y := X (.inr (.inr (j,o,k)))
  let rhs (o : O) (i : Fin m) : Y := X (.inl (zout i o)) - ∑ j : H, block j.val (xv i) (free j o)
  let invD : Y := X (.inr (.inl ()))
  let cc (h : Coeff K I O m) : Y :=
    if he : h.1 = g then invD * (M.adjugate *ᵥ rhs h.2.1) h.2.2
    else free ⟨h.1,he⟩ h.2.1 h.2.2
  let yy := Sum.elim (fun i ↦ (X (.inl (mark i)) : Y)) cc
  obtain ⟨R,hn,hR⟩ := poly_relation hUV yy
  refine ⟨R,hn,fun F _ _ c v hsep hresp ↦ ?_⟩
  let N := vandermonde fun i ↦ proj g (v ∘ xin i)
  have hd : N.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hsep
  let u : U → F := Sum.elim v (Sum.elim (fun _ ↦ N.det⁻¹) (fun h ↦ c (h.1.val, h.2)))
  let f : Y →ₐ[K] F := aeval u
  have fx (i d) : f (xv i d) = v (xin i d) := MvPolynomial.aeval_X _ _
  have ff (j o k) : f (free j o k) = c (j.val,o,k) := MvPolynomial.aeval_X _ _
  have fm : f.mapMatrix M = N := by
    ext i k
    simp [AlgHom.mapMatrix_apply, M, N, Matrix.vandermonde_apply, fx, Function.comp_def]
  have fr (o : O) : f ∘ rhs o = N *ᵥ (fun k ↦ c (g,o,k)) := by
    funext i
    have h := (response_split c (v ∘ xin i) o g).symm.trans (hresp i o)
    change _ = block g (v ∘ xin i) (fun k ↦ c (g,o,k))
    simp only [Function.comp_apply, rhs, map_sub, map_sum, map_block, fx, ff]
    rw [show f (X (.inl (zout i o))) = v (zout i o) from MvPolynomial.aeval_X _ _]
    exact sub_eq_of_eq_add h.symm
  have fc (h : Coeff K I O m) : f (cc h) = c h := by
    rcases h with ⟨j,o,k⟩
    by_cases hj : j = g
    · subst j
      simpa [cc] using recover f M N (rhs o) invD (fun k ↦ c (g,o,k)) fm (fr o)
        (MvPolynomial.aeval_X _ _) hd k
    · simpa [cc,hj] using ff ⟨j,hj⟩ o k
  have fy : (fun i ↦ f (yy i)) = Sum.elim (v ∘ mark) c := by
    funext i
    cases i with
    | inl t => exact MvPolynomial.aeval_X _ _
    | inr h => exact fc h
  rw [← fy, ← comp_aeval_apply, hR, map_zero]

/-- A single polynomial works on the union of all the separating-direction charts. -/
theorem interpolation_relation (hK : m*m < Fintype.card K)
    (hdim : Fintype.card V + 1 < Fintype.card O * m + Fintype.card T)
    (xin : Fin m → I → V) (zout : Fin m → O → V) (mark : T → V) :
    ∃ R : MvPolynomial (T ⊕ Coeff K I O m) K, R ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (c : Coeff K I O m → F) (v : V → F),
        Injective (fun i ↦ v ∘ xin i) →
        (∀ i o, response c (v ∘ xin i) o = v (zout i o)) →
        aeval (Sum.elim (v ∘ mark) c) R = 0 := by
  classical
  choose R hn hv using chart_relation (K := K) hdim xin zout mark
  refine ⟨∏ g, R g, Finset.prod_ne_zero_iff.mpr (fun g _ ↦ hn g), fun F _ _ c v hx hz ↦ ?_⟩
  obtain ⟨g,hg⟩ := separating_direction hK _ hx
  rw [map_prod, Finset.prod_eq_zero_iff]
  exact ⟨g,mem_univ _,hv g F c v hg hz⟩

end
end E571.Low
