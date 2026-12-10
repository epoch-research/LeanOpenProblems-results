import Submission.ObstructPivot
import Submission.ObstructRational

/-! On a pivot chart the vertex scalars and the nonpivot coefficients are free.
Cramer's rule gives all remaining coefficients with the pivot determinant as denominator. -/

namespace T571.Alg.Obstruction

open MvPolynomial

private abbrev FreeCol (a b T : ℕ) := Fin (Fintype.card (Mon a b (b*T)) - b*T)
private abbrev Param (a b r T : ℕ) := Fin ((r+T*a)*b) ⊕ (Fin a × FreeCol a b T)

private theorem fewer_params {a b r T : ℕ} (ht : r*b < T) (s : Chart (Mon a b (b*T)) (b*T)) :
    Fintype.card (Param a b r T) < Fintype.card (Coeff a b (b*T) ⊕ Fin T) := by
  have hs := Fintype.card_congr s
  change Fintype.card (Fin (b*T) ⊕ FreeCol a b T) = Fintype.card (Mon a b (b*T)) at hs
  rw [Fintype.card_sum, Fintype.card_fin] at hs
  change Fintype.card (Fin ((r+T*a)*b) ⊕ (Fin a × FreeCol a b T)) <
    Fintype.card ((Fin a × Mon a b (b*T)) ⊕ Fin T)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hs ⊢
  nlinarith only [ht, congrArg (fun n : ℕ ↦ a*n) hs]

/-- One relation, valid at every solution lying on the given pivot chart. -/
theorem chart_relation {a b r T : ℕ} (ht : r*b < T) (w : Wiring a b r T)
    (s : Chart (Mon a b (b*T)) (b*T)) :
    ∃ P : Poly a b T, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (v : Fin ((r+T*a)*b) → K)
        (c : Coeff a b (b*T) → K),
        (pivotMatrix (fun e j ↦ v (w.inp e j)) s).det ≠ 0 →
        (∀ e i, peval c (fun j ↦ v (w.inp e j)) i = v (w.out e i)) →
        aeval (Sum.elim c (fun i ↦ v (w.sel i))) P = 0 := by
  classical
  let R := MvPolynomial (Param a b r T) (ZMod 2)
  let V (k : Fin ((r+T*a)*b)) : R := X (.inl k)
  let Cfree (i : Fin a) (q : FreeCol a b T) : R := X (.inr (i,q))
  let Xrow (e : Fin (b*T)) (j : Fin (Dim a b)) := V (w.inp e j)
  let A₀ := pivotMatrix Xrow s
  let u₀ (i : Fin a) (e : Fin (b*T)) := V (w.out e i) -
    ∑ q : FreeCol a b T, column Xrow (s (.inr q)) e * Cfree i q
  let numC (i : Fin a) (h : Mon a b (b*T)) : R :=
    Sum.elim (fun q ↦ A₀.cramer (u₀ i) q) (fun q ↦ A₀.det * Cfree i q) (s.symm h)
  let N : Coeff a b (b*T) ⊕ Fin T → R :=
    Sum.elim (fun p ↦ numC p.1 p.2) (fun i ↦ A₀.det * V (w.sel i))
  obtain ⟨P, hP, hrel⟩ := rational_relation (fewer_params ht s) A₀.det N
  refine ⟨P, hP, ?_⟩
  intro K _ _ v c hd hev
  let x (e : Fin (b*T)) (j : Fin (Dim a b)) := v (w.inp e j)
  let A := pivotMatrix x s
  let cp (i : Fin a) (q : Fin (b*T)) := c (i, s (.inl q))
  let cf (i : Fin a) (q : FreeCol a b T) := c (i, s (.inr q))
  let ev : Param a b r T → K := Sum.elim v (fun p ↦ cf p.1 p.2)
  let φ : R →ₐ[ZMod 2] K := aeval ev
  have hv (k) : φ (V k) = v k := aeval_X (R := ZMod 2) ev (.inl k)
  have hf (i q) : φ (Cfree i q) = cf i q := aeval_X (R := ZMod 2) ev (.inr (i,q))
  have hx (h : Mon a b (b*T)) (e) : φ (column Xrow h e) = column x h e := by
    simp only [column, map_prod, map_pow, Xrow, hv, x]
  have hA : A₀.map φ = A := Matrix.ext fun e q ↦ hx (s (.inl q)) e
  have hD : φ A₀.det = A.det := by rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hA]
  have hsys (i : Fin a) : φ ∘ u₀ i = A.mulVec (cp i) := by
    funext e
    change φ (V (w.out e i) - ∑ q, column Xrow (s (.inr q)) e * Cfree i q) = _
    simp only [map_sub, map_sum, hv, map_mul, hx, hf, sub_eq_iff_eq_add]
    have hsum : (∑ h, column x h e * c (i,h)) = v (w.out e i) := calc
      _ = ∑ h, c (i,h) * column x h e := Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
      _ = _ := hev e i
    rw [← s.sum_comp (fun h ↦ column x h e * c (i,h)), Fintype.sum_sum_type] at hsum
    exact hsum.symm
  have hcr (i : Fin a) (q : Fin (b*T)) : φ (A₀.cramer (u₀ i) q) = A.det * cp i q := calc
    _ = A.cramer (A.mulVec (cp i)) q := by
      rw [Matrix.cramer_apply, AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_updateCol,
        hA, hsys, Matrix.cramer_apply]
    _ = _ := by
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
  apply hrel K φ _ (hD ▸ hd)
  rintro (⟨i,h⟩ | t)
  · obtain ⟨z, rfl⟩ := s.surjective h
    cases z with
    | inl q => simp only [N, Sum.elim_inl, numC, Equiv.symm_apply_apply, hcr, hD, cp]
    | inr q => simp only [N, Sum.elim_inl, numC, Equiv.symm_apply_apply, Sum.elim_inr,
        map_mul, hf, cf]
  · simp only [N, Sum.elim_inr, map_mul, hv]

end T571.Alg.Obstruction
