import Submission.Proof.MixedMinorInputs
import Mathlib.Data.Nat.Choose.Sum

/-! # Exactly the triangular number of actual rows
A non-carried finite set spans the full dual evaluation space. Choose a basis
from its actual row vectors and retain the determinant as a coordinate test.
The result concerns polynomials over the ambient field, not just over ℚ. -/
namespace MinorExtract
noncomputable section
open MixedMinor MvPolynomial Finset Matrix
open scoped Classical

abbrev Index (d : ℕ) := Fin ((d+2).choose 2)
private abbrev Triangle (d : ℕ) := Σ t : Fin (d+1), Fin (t.val+1)
private theorem triangle_card (d : ℕ) : Fintype.card (Triangle d) = (d+2).choose 2 := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  simpa using Nat.sum_range_add_choose d 1

private theorem degree_two (m : Fin 2 →₀ ℕ) : m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]

private def enumerate (d : ℕ) : Triangle d ≃ Mono d where
  toFun t := ⟨Finsupp.equivFunOnFinite.symm ![t.2.val,t.1.val-t.2.val],by
    rw [degree_two]; change t.2.val + (t.1.val-t.2.val) ≤ d; have := t.1.isLt; have := t.2.isLt; omega⟩
  invFun m := ⟨⟨m.1 0+m.1 1,Nat.lt_succ_of_le ((degree_two _).symm.trans_le m.2)⟩,⟨m.1 0,by change m.1 0 < m.1 0+m.1 1+1; omega⟩⟩
  left_inv t := by
    apply Sigma.ext
    · apply Fin.ext; change t.2.val+(t.1.val-t.2.val) = t.1.val; have := t.2.isLt; omega
    · exact Fin.heq_ext_iff (by change t.2.val+(t.1.val-t.2.val)+1=t.1.val+1; have := t.2.isLt; omega) |>.mpr rfl
  right_inv m := by
    apply Subtype.ext; ext i; fin_cases i
    · rfl
    · change (m.1 0+m.1 1)-m.1 0=m.1 1; omega

/-- Indexing of precisely all monomials of total degree at most `d`. -/
def mons (d : ℕ) : Index d ≃ Mono d := (Fintype.equivFinOfCardEq (triangle_card d)).symm.trans (enumerate d)

def vec {R : Type*} [CommSemiring R] (d : ℕ) (P : Pt R) (j : Index d) : R :=
  P.1^((mons d j).1 0)*P.2^((mons d j).1 1)

def evaluation {R : Type*} [CommSemiring R] {d : ℕ} (P : Index d → Pt R) : Matrix (Index d) (Index d) R :=
  Matrix.of fun i j => vec d (P i) j

private theorem read_monomial {K : Type*} [Field K] (d : ℕ) (P : Pt K) (j : Index d) (c : K) :
    atPt P (monomial (mons d j).1 c) = c * vec d P j := by simp [atPt,eval_monomial,Fin.prod_univ_two,vec]

theorem full_columns {K : Type*} [Field K] {d : ℕ} {P : Index d → Pt K}
    (nd : (evaluation P).det ≠ 0) : LinearIndependent K (monomialColumn P (d := d)) := by
  have li := (Matrix.linearIndependent_cols_of_det_ne_zero nd).comp (mons d).symm (mons d).symm.injective
  have eq : monomialColumn P (d := d) = (evaluation P).col ∘ (mons d).symm := by
    funext j i; change atPt (P i) (monomial j.1 1) = vec d (P i) ((mons d).symm j)
    rw [← one_mul (vec ..),← read_monomial,Equiv.apply_symm_apply]
  rw [eq]; exact li

/-- Select distinct row *labels* from `S`; arbitrary coefficients of a
vanishing polynomial are ruled out over `K`. -/
theorem basis_rows {I K : Type*} [Field K] (pos : I → Pt K) (S : Finset I) (d : ℕ)
    (free : ∀ p : Plane K, p.totalDegree ≤ d → (∀ i ∈ S, atPt (pos i) p = 0) → p = 0) :
    ∃ r : Index d → I, (∀ i, r i ∈ S) ∧ Function.Injective r ∧ (evaluation (pos ∘ r)).det ≠ 0 := by
  let f (i : I) := vec d (pos i)
  let V := f '' (S : Set I)
  let b := Pi.basisFun K (Index d)
  have full : ⊤ ≤ Submodule.span K V := by
    by_contra! h
    obtain ⟨l,ne,zero⟩ := (Submodule.span K V).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (by intro eq; simp [eq] at h))
    let c (j : Index d) := l (b j)
    let p : Plane K := ∑ j, monomial (mons d j).1 (c j)
    have v (u : Index d → K) : ∑ j, c j * u j = l u := by
      have e := congrArg l (b.sum_repr u); simpa [b,c,mul_comm] using e
    have pz : p = 0 := free p (totalDegree_finsetSum_le fun j _ => (totalDegree_monomial_le ..).trans (mons d j).2) (by
      intro i hi; simp only [p,map_sum,read_monomial]; exact (v (f i)).trans (zero (Submodule.subset_span (Set.mem_image_of_mem f hi))))
    have cz (j : Index d) : c j = 0 := by
      have e := congrArg (coeff (mons d j).1) pz
      have eq (u : Index d) : ((mons d u).1=(mons d j).1) ↔ u=j := Subtype.val_injective.eq_iff.trans (mons d).injective.eq_iff
      simpa [p,coeff_sum,coeff_monomial,eq,eq_comm (a := (mons d j).1)] using e
    apply ne; apply LinearMap.ext; intro u; change l u = 0; rw [← v]; simp [cz]
  let B := Module.Basis.ofSpan full; let e := b.indexEquiv B; let b' := B.reindex e.symm
  have br (i : Index d) : b' i ∈ V := Module.Basis.ofSpan_subset full ⟨e i,by simp [b',B]⟩
  choose r hr eq using br
  refine ⟨r,hr,fun i j h => b'.injective ((eq i).symm.trans ((congrArg f h).trans (eq j))),?_⟩
  have h := (b.isUnit_det b').ne_zero
  rw [Module.Basis.det_apply] at h
  have mat : (evaluation (pos ∘ r)).transpose = b.toMatrix b' := by
    ext i j; simp only [b,Module.Basis.toMatrix_apply,Pi.basisFun_repr]; exact congrFun (eq j) i
  rwa [← Matrix.det_transpose,mat]

end
end MinorExtract
