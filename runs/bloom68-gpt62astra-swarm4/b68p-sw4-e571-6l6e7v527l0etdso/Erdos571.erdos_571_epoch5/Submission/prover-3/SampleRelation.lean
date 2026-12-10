import Submission.ParametricRelation
import Submission.PolyHost

/-!
# A polynomial relation for samples

For each layout of the coordinates and each separating parameter, Cramer's rule
recovers the coefficients at that parameter from the remaining coordinates.
The resulting rational parametrization has fewer parameters than outputs.
-/

namespace Erdos571.Lower

open Erdos571.PolyHost MvPolynomial Fintype Function

/-- Allow the open set where the denominator is nonzero to be empty. -/
private theorem relation_on_chart {I V K : Type} [Fintype I] [Fintype V] [Field K]
    (hcard : card V < card I) (p : I → MvPolynomial V K) (d : MvPolynomial V K) :
    ∃ P : MvPolynomial I K, P ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (y : V → F), aeval y d ≠ 0 →
        aeval (fun i ↦ aeval y (p i) / aeval y d) P = 0 := by
  by_cases hd : d = 0
  · subst d
    exact ⟨1, one_ne_zero, fun _ _ _ y hy ↦ (hy (map_zero (aeval y))).elim⟩
  · exact exists_parametric_relation hcard p d hd

/-- A relation for a fixed layout, valid whenever `t` separates its sample points. -/
private theorem exists_sample_chart_relation {J : Type} [Fintype J] {k E D a : ℕ}
    (hJ : card J < a * E + k) {K : Type} [Fintype K] [Field K]
    (ui : Fin E → Fin D → J) (wi : Fin a → Fin E → J) (zi : Fin k → J) (t : K) :
    ∃ P : MvPolynomial ((Fin a × K × Fin E) ⊕ Fin k) K, P ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (c : Fin a → K → Fin E → F) (z : J → F),
        Injective (fun e ↦ project (algebraMap K F t) (fun j ↦ z (ui e j))) →
        (∀ i e, sample (algebraMap K F) c (fun j ↦ z (ui e j)) i = z (wi i e)) →
        aeval (Sum.elim (fun idx : Fin a × K × Fin E ↦ c idx.1 idx.2.1 idx.2.2) (z ∘ zi)) P = 0 := by
  classical
  let V := J ⊕ (Fin a × {s : K // s ≠ t} × Fin E)
  let I := (Fin a × K × Fin E) ⊕ Fin k
  have hcard : card V < card I := by
    have hq : card K = card {s : K // s ≠ t} + 1 := by
      rw [card_subtype_compl (fun s : K ↦ s = t), card_subtype_eq]
      have := Fintype.card_pos (α := K)
      omega
    simp only [V, I, card_sum, card_prod, card_fin]
    rw [hq]
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega
  -- The parameters are all the z's and just the non-pivot c's.
  let zX (j : J) : MvPolynomial V K := X (.inl j)
  let cX (i : Fin a) (s : K) (m : Fin E) : MvPolynomial V K :=
    if h : s = t then 0 else X (.inr (i, ⟨s, h⟩, m))
  let projX (s : K) (e : Fin E) := project (C s) (fun j ↦ zX (ui e j))
  let M := Matrix.vandermonde (projX t)
  let rhs (i : Fin a) (e : Fin E) := zX (wi i e) -
    ∑ s ∈ Finset.univ.erase t, ∑ m, cX i s m * projX s e ^ (m : ℕ)
  let d := M.det
  let num : I → MvPolynomial V K := Sum.elim
    (fun (i, s, m) ↦ if s = t then M.cramer (rhs i) m else cX i s m * d)
    (fun j ↦ zX (zi j) * d)
  obtain ⟨P, hP, hrel⟩ := relation_on_chart hcard num d
  refine ⟨P, hP, ?_⟩
  intro F _ _ c z ht hc
  let y : V → F := Sum.elim z (fun (i, s, m) ↦ c i s.val m)
  let φ : MvPolynomial V K →ₐ[K] F := aeval y
  let projF (s : K) (e : Fin E) := project (algebraMap K F s) (fun j ↦ z (ui e j))
  let MF := Matrix.vandermonde (projF t)
  let rhsF (i : Fin a) (e : Fin E) := z (wi i e) -
    ∑ s ∈ Finset.univ.erase t, ∑ m, c i s m * projF s e ^ (m : ℕ)
  have hzX (j : J) : φ (zX j) = z j := by simp [φ, zX, y]
  have hcX (i : Fin a) (s : K) (m : Fin E) (h : s ≠ t) : φ (cX i s m) = c i s m := by
    simp [φ, cX, h, y]
  have hproj (s : K) (e : Fin E) : φ (projX s e) = projF s e := by
    change φ.toRingHom (project (C s) _) = _
    rw [project_hom]
    simp [φ, zX, y, projF]
  have hM : M.map φ = MF := by
    ext i j
    simp [M, MF, Matrix.vandermonde_apply, hproj]
  have hd : φ d = MF.det := (φ.map_det M).trans (congrArg Matrix.det hM)
  have hne : φ d ≠ 0 := hd ▸ Matrix.det_vandermonde_ne_zero_iff.mpr ht
  have hrhs (i : Fin a) : φ ∘ rhs i = rhsF i := by
    funext e
    simp only [comp_apply, rhs, rhsF, map_sub, map_sum, map_mul, map_pow, hzX, hproj]
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    simp only [hcX i s _ (Finset.ne_of_mem_erase hs)]
  -- Specialization commutes with each column-replacement determinant.
  have hcr (i : Fin a) (m : Fin E) : φ (M.cramer (rhs i) m) = MF.det * c i t m := calc
    _ = (M.map φ).cramer (φ ∘ rhs i) m := by
      simp only [Matrix.cramer_apply, AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_updateCol]
    _ = _ := by
      rw [hM, hrhs]
      exact congrFun (sample_cramer (algebraMap K F) c (u := fun e j ↦ z (ui e j)) t
        (fun i e ↦ z (wi i e)) hc i) m
  have hcoord : (fun l ↦ φ (num l) / φ d) =
      Sum.elim (fun idx : Fin a × K × Fin E ↦ c idx.1 idx.2.1 idx.2.2) (z ∘ zi) := by
    funext l
    rcases l with ⟨i, s, m⟩ | j
    · apply (div_eq_iff hne).2
      by_cases h : s = t
      · subst s
        simp only [num, Sum.elim_inl, ite_true, hcr, hd]
        exact mul_comm _ _
      · simp only [num, Sum.elim_inl, if_neg h, map_mul, hcX i s m h]
    · apply (div_eq_iff hne).2
      simp only [num, Sum.elim_inr, map_mul, hzX, comp_apply]
  have h := hrel F y hne
  change aeval (fun l ↦ φ (num l) / φ d) P = 0 at h
  rwa [hcoord] at h

/-- When the layout uses fewer than `a * E + k` coordinates, the coefficients and
selected coordinates satisfy one nonzero polynomial relation over `K`, independent
of both the layout and the extension field. -/
theorem exists_sample_relation {J : Type} [Fintype J] {k E D a : ℕ}
    (hJ : Fintype.card J < a * E + k) {K : Type} [Fintype K] [Field K]
    (hK : E * E * D < Fintype.card K) :
    ∃ P : MvPolynomial ((Fin a × K × Fin E) ⊕ Fin k) K, P ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (c : Fin a → K → Fin E → F) (z : J → F)
        (ui : Fin E → Fin D → J) (wi : Fin a → Fin E → J) (zi : Fin k → J),
        Function.Injective (fun e j ↦ z (ui e j)) →
        (∀ i e, sample (algebraMap K F) c (fun j ↦ z (ui e j)) i = z (wi i e)) →
        aeval (Sum.elim (fun idx : Fin a × K × Fin E ↦ c idx.1 idx.2.1 idx.2.2) (z ∘ zi)) P = 0 := by
  classical
  let L := (Fin E → Fin D → J) × (Fin a → Fin E → J) × (Fin k → J) × K
  have hL (l : L) := exists_sample_chart_relation hJ l.1 l.2.1 l.2.2.1 l.2.2.2
  choose Q hQ hzero using hL
  refine ⟨∏ l : L, Q l, Finset.prod_ne_zero_iff.mpr (fun l _ ↦ hQ l), ?_⟩
  intro F _ _ c z ui wi zi hinj hc
  obtain ⟨t, ht⟩ := exists_separating_parameter
    (⟨algebraMap K F, (algebraMap K F).injective⟩ : K ↪ F) hK hinj
  let l : L := (ui, wi, zi, t)
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ l) (hzero l F c z ht hc)

end Erdos571.Lower
