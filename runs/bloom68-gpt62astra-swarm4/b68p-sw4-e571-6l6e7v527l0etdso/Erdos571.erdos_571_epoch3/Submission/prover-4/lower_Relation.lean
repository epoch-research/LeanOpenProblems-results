import Submission.lower_Channels

/-!
# Algebraic elimination for a list of sampled edges

A family of edge labels depends polynomially on some variables `V`. If `m` such
labels are distinct, one coefficient channel can be recovered from all the other
channels by Cramer's rule. There are `a*m` recovered coefficients and only one
new parameter (the inverse determinant). More outputs than parameters forces a
nonzero polynomial relation between the coefficients and any additional specified
observables. Taking the product over all possible recovered channels removes the
need to know the separating linear form in advance.
-/

noncomputable section

namespace Erdos571.LowerRelation

open Erdos571.LowerSeparation Erdos571.LowerChannels MvPolynomial Finset

/-- A polynomial parametrization with more outputs than inputs has an algebraic relation. -/
theorem relation_of_more {I O k : Type*} [Field k] [Fintype I] [Fintype O]
    (params : O → MvPolynomial I k) (hmore : Fintype.card I < Fintype.card O) :
    ∃ P : MvPolynomial O k, P ≠ 0 ∧ aeval params P = 0 := by
  classical
  have dep : ¬ AlgebraicIndependent k params := by
    intro hi
    have := hi.lift_cardinalMk_le_trdeg
    simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.lift_natCast] at this
    exact hmore.not_ge (by exact_mod_cast this)
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  rcases dep with ⟨P, hP, hnP⟩
  exact ⟨P, hnP, hP⟩

/-- One inverse determinant is enough to polynomially solve for all coefficients. -/
private def recover {R : Type*} [CommRing R] {m : ℕ} (D : R) (t v : Fin m → R) (j : Fin m) : R :=
  D * ((Matrix.vandermonde t).updateCol j v).det

private theorem map_recover {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (D : R) (t v : Fin m → R) (j : Fin m) :
    f (recover D t v j) = recover (f D) (f ∘ t) (f ∘ v) j := by
  rw [recover, map_mul, RingHom.map_det, recover]
  congr 2
  ext i j'
  by_cases h : j' = j
  · subst j'; simp [Matrix.updateCol, RingHom.mapMatrix_apply, Matrix.map_apply, Function.update]
  · simp [Matrix.updateCol, RingHom.mapMatrix_apply, Matrix.map_apply, Function.update, h,
      Matrix.vandermonde_apply]

private theorem recover_eq {K : Type*} [Field K] {m : ℕ} (t : Fin m → K) (ht : Function.Injective t)
    (v c : Fin m → K) (hc : ∀ i, v i = lin (t i) c) (j : Fin m) :
    recover (Matrix.vandermonde t).det⁻¹ t v j = c j := by
  let A := Matrix.vandermonde t
  have hd : A.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr ht
  have hv : v = fun i ↦ ∑ h, c h • A i h := by funext i; simpa [A, lin_apply] using hc i
  rw [recover, hv, Matrix.det_updateCol_sum, smul_eq_mul]
  change A.det⁻¹ * (c j * A.det) = c j
  field_simp

variable {k V : Type} [Field k] [Fintype k] [Fintype V] {a d m t : ℕ}

private abbrev Others (k : Type) [Field k] (a m : ℕ) (η : k) :=
  (Fin a × {η' : k // η' ≠ η}) × Fin m

private abbrev W (k V : Type) [Field k] (a m : ℕ) (η : k) := V ⊕ Others k a m η ⊕ Unit

private theorem card_W_lt [DecidableEq k] (η : k) (hmore : Fintype.card V + 1 < a * m + t) :
    Fintype.card (W k V a m η) < Fintype.card (Coeff k a m ⊕ Fin t) := by
  have hs : Fintype.card {y : k // y ≠ η} + 1 = Fintype.card k := by
    have hs' := Fintype.card_subtype_compl (fun y : k ↦ y = η)
    have hp := Fintype.card_pos (α := k)
    have he : Fintype.card {x : k // x = η} = 1 := by
      rw [Fintype.card_eq_one_iff]; exact ⟨⟨η, rfl⟩, fun y ↦ Subtype.ext y.property⟩
    rw [he] at hs'
    change Fintype.card {x:k // ¬ x = η} + 1 = _
    rw [hs']
    omega
  simp only [W, Others, Coeff, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  rw [← hs, Nat.mul_add, Nat.mul_one, Nat.add_mul]
  omega

/-- Relations for a fixed separating channel. -/
private theorem relation_for_channel (Z : Fin m → Fin d → MvPolynomial V k)
    (obs : Fin t → MvPolynomial V k) (hmore : Fintype.card V + 1 < a*m + t) (η : k) :
    ∃ P : MvPolynomial (Coeff k a m ⊕ Fin t) k, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (x : V → K) (c : Coeff k a m → K),
      let zs := fun i j ↦ aeval x (Z i j)
      Function.Injective (fun i ↦ lin (algebraMap k K η) (zs i)) →
      (∀ i l, value (algebraMap k K) c (zs i) l = 0) →
      aeval (Sum.elim c (fun i ↦ aeval x (obs i))) P = 0 := by
  classical
  let W := W k V a m η
  let S := MvPolynomial W k
  let z (i : Fin m) (j : Fin d) : S := rename Sum.inl (Z i j)
  let pr (h : k) (i : Fin m) : S := lin (MvPolynomial.C h) (z i)
  let free (l : Fin a) (h : {u:k // u ≠ η}) (j : Fin m) : S := X (.inr (.inl ((l,h),j)))
  let rhs (l : Fin a) (i : Fin m) : S := -∑ h : {u:k // u ≠ η}, lin (pr h i) (free l h)
  let invD : S := X (.inr (.inr ()))
  let pars (u : Coeff k a m) : S := if h : u.1.2 = η then
    recover invD (pr η) (rhs u.1.1) u.2 else free u.1.1 ⟨_,h⟩ u.2
  let f : Coeff k a m ⊕ Fin t → S := Sum.elim pars (fun i ↦ rename Sum.inl (obs i))
  obtain ⟨P, hP, hPz⟩ := relation_of_more f (card_W_lt η hmore)
  refine ⟨P,hP,?_⟩
  intro K _ _ x c zs hsep hvan
  let z₀ (h : k) (i : Fin m) := lin (algebraMap k K h) (zs i)
  let A := Matrix.vandermonde (z₀ η)
  let θ : W → K := Sum.elim x (Sum.elim (fun ⟨⟨l,h⟩,j⟩ ↦ c ((l,h),j)) (fun _ ↦ A.det⁻¹))
  let ev : S →ₐ[k] K := aeval θ
  have ev_z (i : Fin m) (j : Fin d) : ev (z i j) = zs i j := by
    change aeval θ (rename Sum.inl (Z i j)) = _
    rw [aeval_rename]; rfl
  have ev_pr (h : k) (i : Fin m) : ev (pr h i) = z₀ h i := by
    change ev.toRingHom (lin (MvPolynomial.C h) (z i)) = _
    rw [map_lin]; simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev_z]
    change lin (aeval θ (MvPolynomial.C h)) (zs i) = _
    rw [aeval_C]
  have ev_free (l : Fin a) (h : {u:k // u ≠ η}) (j : Fin m) : ev (free l h j) = c ((l,h),j) := by
    change aeval θ (X _) = _; rw [aeval_X]; rfl
  have ev_rhs (l : Fin a) (i : Fin m) : ev (rhs l i) = lin (z₀ η i) (fun j ↦ c ((l,η),j)) := by
    change ev.toRingHom (-∑ h : {u:k // u ≠ η}, lin _ _) = _
    simp only [map_neg, map_sum, map_lin, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev_pr, ev_free]
    let g (h : k) := lin (z₀ h i) (fun j ↦ c ((l,h),j))
    change -(∑ h : {u:k // u ≠ η}, g h) = g η
    have hz : ∑ h : k, g h = 0 := hvan i l
    have hs : (∑ h : {u:k // u ≠ η}, g h) + g η = ∑ h : k, g h := by
      rw [← Finset.sum_erase_add univ g (Finset.mem_univ η)]
      congr 1
      exact Finset.sum_bij' (fun h _ ↦ h.val) (fun h hmem ↦ ⟨h,(mem_erase.mp hmem).1⟩)
        (fun h _ ↦ mem_erase.mpr ⟨h.property,mem_univ _⟩) (fun _ _ ↦ mem_univ _)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    exact neg_eq_iff_add_eq_zero.mpr (hs.trans hz)
  have ev_pars (u : Coeff k a m) : ev (pars u) = c u := by
    rcases u with ⟨⟨l,h⟩,j⟩
    by_cases hh : h = η
    · subst h
      simp only [pars, dif_pos rfl]
      change ev.toRingHom (recover invD _ _ _) = _
      rw [map_recover]
      have hD : ev.toRingHom invD = A.det⁻¹ := by change aeval θ (X _) = _; rw [aeval_X]; rfl
      rw [hD]
      have hp : ev.toRingHom ∘ pr η = z₀ η := funext (ev_pr η)
      rw [hp]
      exact recover_eq _ hsep _ _ (ev_rhs l) j
    · simpa [pars, hh] using ev_free l ⟨h,hh⟩ j
  have he : (fun i ↦ ev (f i)) = Sum.elim c (fun i ↦ aeval x (obs i)) := by
    funext i
    cases i with
    | inl u => exact ev_pars u
    | inr i => change aeval θ (rename Sum.inl _) = _; rw [aeval_rename]; rfl
  rw [← he, show (aeval (fun i ↦ ev (f i))) P = aeval θ (bind₁ f P) by rw [aeval_bind₁]]
  change aeval θ (aeval f P) = _
  rw [hPz, map_zero]

/-- Elimination with distinct edge labels but no specified separating channel. -/
theorem exists_universal_relation (k : Type) [Field k] [Fintype k] {V : Type} [Fintype V]
    {a d m t : ℕ} (Z : Fin m → Fin d → MvPolynomial V k) (obs : Fin t → MvPolynomial V k)
    (hsize : m ^ 2 * d < Fintype.card k) (hmore : Fintype.card V + 1 < a*m + t) :
    ∃ P : MvPolynomial (Coeff k a m ⊕ Fin t) k, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (x : V → K) (c : Coeff k a m → K),
      let zs := fun i j ↦ aeval x (Z i j)
      Function.Injective zs → (∀ i l, value (algebraMap k K) c (zs i) l = 0) →
      aeval (Sum.elim c (fun i ↦ aeval x (obs i))) P = 0 := by
  classical
  choose P hPn hPv using relation_for_channel Z obs hmore
  refine ⟨∏ η : k, P η, Finset.prod_ne_zero_iff.mpr (fun η _ ↦ hPn η),?_⟩
  intro K _ _ x c zs hz hvan
  obtain ⟨η,hη⟩ := exists_separating_parameter k zs hz hsize
  rw [map_prod, Finset.prod_eq_zero_iff]
  exact ⟨η,mem_univ _, hPv η K x c hη hvan⟩

end Erdos571.LowerRelation
