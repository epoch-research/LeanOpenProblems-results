import Submission.Erdos571Chart
import Submission.Erdos571Incidence

/-!
# All pivot charts of a polynomial incidence system

A `Layout` consists only of *indices*: which vertex slots appear in each
key, each requested output, and each scalar probe. In particular it is
independent of the field, the coefficients and the embedded vertices.
`Layout.relation` eliminates the vertex slots on the **union** of the
full-rank charts. It is a formal relation valid in extension fields.
-/

namespace Erdos571Clean

open Finset MvPolynomial
open Erdos571Incidence
noncomputable section

/-- Typed version of `chart_relation`. Since we work over a fixed base field,
the maximum degree of this finite list of formal polynomials suffices. -/
private theorem typed_relation {F I O : Type} [Field F] [Fintype I] [Fintype O]
    (hc : Fintype.card O = Fintype.card I + 1) (den : MvPolynomial I F)
    (num : O → MvPolynomial I F) : ∃ Q : MvPolynomial O F, Q ≠ 0 ∧
    ∀ (E : Type) [Field E] (emb : F →+* E) (x : I → E), eval₂Hom emb x den ≠ 0 →
      eval₂Hom emb (fun j => eval₂Hom emb x (num j) / eval₂Hom emb x den) Q = 0 := by
  classical
  let n := Fintype.card I
  let ei := Fintype.equivFin I
  let eo := Fintype.equivFinOfCardEq hc
  let d := rename ei den
  let u (i : Fin (n+1)) := rename ei (num (eo.symm i))
  let D := max d.totalDegree (univ.sup fun i => (u i).totalDegree)
  obtain ⟨p,hp,_,hr⟩ := Erdos571Chart.chart_relation d u (le_max_left .. : _ ≤ D)
    (fun i => (Finset.le_sup (s := univ) (f := fun j => (u j).totalDegree) (mem_univ i)).trans
      (le_max_right ..)) (Erdos571Chart.box_inequality n D)
  refine ⟨rename eo.symm p, fun h => hp ((rename_injective _ eo.symm.injective)
    (h.trans (map_zero _).symm)), ?_⟩
  intro E _ emb x hd
  have he (p' : MvPolynomial I F) :
      eval₂Hom emb (x ∘ ei.symm) (rename ei p') = eval₂Hom emb x p' := by
    rw [eval₂Hom_rename]; apply eval₂Hom_congr rfl _ rfl; funext i; simp
  rw [eval₂Hom_rename]
  have hh := hr E emb (x ∘ ei.symm) (by simpa only [d, he] using hd)
  simp only [u, d, he] at hh
  exact hh

abbrev Col (K : Type) (m : ℕ) := K → Fin m
abbrev Coeff (K : Type) (ell m : ℕ) := Fin ell × Col K m
abbrev Obs (K : Type) (ell m s : ℕ) := Fin s ⊕ Coeff K ell m

structure Layout (I K : Type) (ell m s : ℕ) where
  key : Fin m → K → I
  rhs : Fin m → Fin ell → I
  probe : Fin s → I

namespace Layout

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K] {ell m s : ℕ}

/-- Full polynomial incidence equations, including all coefficients. -/
def Fits (L : Layout I K ell m s) {E : Type} [Field E] (x : I → E) (c : Coeff K ell m → E) :=
  ∀ i l, ∑ e : Col K m, c (l,e) * ∏ j, x (L.key i j) ^ (e j).val = x (L.rhs i l)

def values (L : Layout I K ell m s) {E : Type} (x : I → E) (c : Coeff K ell m → E) :
    Obs K ell m s → E := Sum.elim (x ∘ L.probe) c

open scoped Classical in
/-- Split the column index *bijectively* into pivots and free columns. -/
private def splitCols (J : Fin m ↪ Col K m) :
    Fin m ⊕ {e : Col K m // e ∉ Set.range J} ≃ Col K m :=
  ((Equiv.ofInjective J J.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range J))

private theorem pivot_relation (F : Type) [Field F] (L : Layout I K ell m s)
    (hc : Fintype.card I + 1 = s + ell * m) (J : Fin m ↪ Col K m) :
    ∃ Q : MvPolynomial (Obs K ell m s) F, Q ≠ 0 ∧
    ∀ (E : Type) [Field E] (emb : F →+* E) (x : I → E) (c : Coeff K ell m → E),
      L.Fits x c →
      (Matrix.of (fun i j => monomialColumn (fun i k => x (L.key i k)) (J j) i)).det ≠ 0 →
      eval₂Hom emb (L.values x c) Q = 0 := by
  classical
  let Free := {e : Col K m // e ∉ Set.range J}
  let split : Fin m ⊕ Free ≃ Col K m := splitCols J
  have hs₁ (j : Fin m) : split (.inl j) = J j := rfl
  have hs₂ (v : Free) : split (.inr v) = v.val := rfl
  let Par := I ⊕ Fin ell × Free
  have hcf : m + Fintype.card Free = Fintype.card (Col K m) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr split
  have hc' : Fintype.card (Obs K ell m s) = Fintype.card Par + 1 := by
    simp only [Obs, Coeff, Par, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      ← hcf, Nat.mul_add]; omega
  let vx (i : I) : MvPolynomial Par F := X (.inl i)
  let u (l : Fin ell) (e : Free) : MvPolynomial Par F := X (.inr (l,e))
  let v (i : Fin m) (e : Col K m) := ∏ j, vx (L.key i j) ^ (e j).val
  let A := Matrix.of fun i j => v i (J j)
  let y (l : Fin ell) (i : Fin m) := vx (L.rhs i l) - ∑ e : Free, u l e * v i e.val
  let nc (l : Fin ell) : Fin m ⊕ Free → MvPolynomial Par F :=
    Sum.elim (A.cramer (y l)) (fun e => u l e * A.det)
  let num : Obs K ell m s → MvPolynomial Par F :=
    Sum.elim (fun i => vx (L.probe i) * A.det) (fun p => nc p.1 (split.symm p.2))
  obtain ⟨Q,hQ,hrel⟩ := typed_relation hc' A.det num
  refine ⟨Q,hQ,?_⟩
  intro E _ emb x c hfit hd
  let par : Par → E := Sum.elim x (fun p => c (p.1,p.2.val))
  let φ := eval₂Hom emb par
  let v' (i : Fin m) (e : Col K m) := monomialColumn (fun i k => x (L.key i k)) e i
  let A' := Matrix.of fun i j => v' i (J j)
  change A'.det ≠ 0 at hd
  have evx (i) : φ (vx i) = x i := eval₂Hom_X' ..
  have eu (l e) : φ (u l e) = c (l,e.val) := eval₂Hom_X' ..
  have ev (i e) : φ (v i e) = v' i e := by simp only [v, map_prod, map_pow, evx]; rfl
  have eA : A.map φ = A' := Matrix.ext fun i j => ev i (J j)
  have ed : φ A.det = A'.det := (φ.map_det A).trans (congrArg Matrix.det eA)
  have esys (l) : A'.mulVec (fun j => c (l,J j)) = φ ∘ y l := by
    funext i
    change (∑ j, v' i (J j) * c (l,J j)) = φ (y l i)
    simp only [y, map_sub, evx, map_sum, map_mul, eu, ev]
    apply eq_sub_of_add_eq
    have hh := split.sum_comp (fun e => c (l,e) * v' i e)
    rw [Fintype.sum_sum_type] at hh
    simpa only [hs₁, hs₂, mul_comm (v' i _) (c _)] using hh.trans (hfit i l)
  have ec (l j) : φ (A.cramer (y l) j) / φ A.det = c (l,J j) := by
    have hmap : φ (A.cramer (y l) j) = A'.cramer (φ ∘ y l) j := by
      rw [Matrix.cramer_apply, Matrix.cramer_apply, φ.map_det, RingHom.mapMatrix_apply,
        Matrix.map_updateCol, eA]
    rw [ed, hmap]; exact pivot_recovery A' _ _ (esys l) hd j
  have hden : φ A.det ≠ 0 := ed ▸ hd
  have outputs (o : Obs K ell m s) : φ (num o) / φ A.det = L.values x c o := by
    rcases o with i | ⟨l,e⟩
    · exact (congrArg (· / φ A.det) (map_mul φ _ _)).trans
        ((mul_div_cancel_right₀ _ hden).trans (evx _))
    · obtain ⟨z,rfl⟩ := split.surjective e
      change φ (nc l (split.symm (split z))) / φ A.det = c (l,split z)
      rw [split.symm_apply_apply]
      cases z with
      | inl j => exact ec l j
      | inr j => simp only [nc, Sum.elim_inr, map_mul, mul_div_cancel_right₀ _ hden, eu, hs₂]
  exact (congrArg (fun w => eval₂Hom emb w Q) (funext outputs)) ▸ hrel E emb par hden

/-- A single nonzero relation, covering whichever pivot list works at an
actual point. The polynomial is over `F`, not the field of the point. -/
theorem relation (F : Type) [Field F] (L : Layout I K ell m s) (hm : 0 < m)
    (hc : Fintype.card I + 1 = s + ell * m) :
    ∃ Q : MvPolynomial (Obs K ell m s) F, Q ≠ 0 ∧
    ∀ (E : Type) [Field E] (emb : F →+* E) (x : I → E) (c : Coeff K ell m → E),
      L.Fits x c → Function.Injective (fun i k => x (L.key i k)) →
      eval₂Hom emb (L.values x c) Q = 0 := by
  classical
  choose Q hQ hrel using pivot_relation F L hc
  refine ⟨∏ J, Q J, prod_ne_zero_iff.mpr (fun J _ => hQ J), ?_⟩
  intro E _ emb x c hf hi
  obtain ⟨J,hJ⟩ := pivot_exists hm _ hi
  rw [map_prod, prod_eq_zero_iff]
  exact ⟨J,mem_univ _,hrel J E emb x c hf hJ⟩

end Layout
end
end Erdos571Clean
