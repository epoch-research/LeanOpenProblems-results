import Submission.LowerKernel
import Mathlib.Data.Finsupp.Weight

/-! Monomial evaluation matrices and the polynomial formula solving their pivot columns. -/

namespace Ex571.Lower
open MvPolynomial
open scoped Matrix Classical
noncomputable section

/-- The same finite list of monomials is used over every extension field. -/
abbrev Mon (ν : Type) (d : ℕ) := {n : ν →₀ ℕ // n.degree ≤ d}
noncomputable instance {ν : Type} [Finite ν] {d : ℕ} : Fintype (Mon ν d) :=
  (Finsupp.finite_of_degree_le d).fintype

def monVal {ν A : Type} [Fintype ν] [CommSemiring A] {d : ℕ} (x : ν → A) (n : Mon ν d) : A :=
  ∏ i, x i ^ n.val i

lemma map_monVal {ν A B : Type} [Fintype ν] [CommSemiring A] [CommSemiring B] {d : ℕ}
    (ρ : A →+* B) (x : ν → A) (n : Mon ν d) : ρ (monVal x n) = monVal (ρ ∘ x) n := by
  simp [monVal]

lemma monMatrix_surjective {ν e K : Type} [Fintype ν] [Fintype e] [Field K] {d : ℕ}
    (x : e → ν → K) (hx : Function.Injective x) (hd : Fintype.card e - 1 ≤ d) :
    Function.Surjective (fun c : Mon ν d → K ↦ (fun r n ↦ monVal (x r) n : Matrix e _ K) *ᵥ c) := by
  classical
  intro v
  obtain ⟨P, hP, hv⟩ := interpolate_edges x hx v
  have hs (n) (hn : n ∈ P.support) : n.degree ≤ d :=
    (le_totalDegree hn).trans (hP.trans hd)
  refine ⟨fun n ↦ P.coeff n.val, funext fun r ↦ ?_⟩
  rw [← hv, eval_eq', ← Finset.sum_subtype_of_mem _ hs]
  simp only [Matrix.mulVec, dotProduct, monVal, mul_comm]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro n _ hn
  have hz : P.coeff n.val = 0 := notMem_support_iff.mp (fun h ↦ hn (Finset.mem_subtype.mpr h))
  simp [hz]

section Pivot
variable {e m : Type}

abbrev Off (p : e ↪ m) := {j : m // j ∉ Set.range p}

def pivotEquiv (p : e ↪ m) : e ⊕ Off p ≃ m :=
  ((Equiv.ofInjective p p.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)

@[simp] lemma pivotEquiv_inl (p : e ↪ m) (i : e) : pivotEquiv p (.inl i) = p i := rfl
@[simp] lemma pivotEquiv_inr (p : e ↪ m) (i : Off p) : pivotEquiv p (.inr i) = i.val := rfl

variable [Fintype e] [Fintype m]

/-- This formula is polynomial, including at inputs that do not represent genuine inverses. -/
def solveCols {A : Type} [CommRing A] [DecidableEq e] (p : e ↪ m) (M : Matrix e m A)
    (h : Off p → A) (l u : A) : m → A :=
  let P := M.submatrix id p
  let B := M.submatrix id (fun j : Off p ↦ j.val)
  Sum.elim (fun i ↦ u * (P.adjugate *ᵥ ((fun _ ↦ l) - B *ᵥ h)) i) h ∘ (pivotEquiv p).symm

lemma solveCols_correct {K : Type} [Field K] [DecidableEq e] (p : e ↪ m) (M : Matrix e m K)
    (w : m → K) (l : K) (hl : M *ᵥ w = fun _ ↦ l) (hd : (M.submatrix id p).det ≠ 0) :
    solveCols p M (fun j ↦ w j.val) l (M.submatrix id p).det⁻¹ = w := by
  let P := M.submatrix id p
  let B := M.submatrix id (fun j : Off p ↦ j.val)
  have hs : P *ᵥ (w ∘ p) + B *ᵥ (fun j ↦ w j.val) = fun _ ↦ l := by
    rw [← hl]; funext i
    have hh := (pivotEquiv p).sum_comp (fun j ↦ M i j * w j)
    rw [Fintype.sum_sum_type] at hh
    exact hh
  have hr := recover_pivots P B (w ∘ p) (fun _ ↦ l) (fun j ↦ w j.val) hs hd
  funext j
  obtain ⟨i, rfl⟩ := (pivotEquiv p).surjective j
  cases i with
  | inl i =>
    simp only [solveCols, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    exact congrFun hr i
  | inr j => simp only [solveCols, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]; rfl

lemma map_solveCols {A B : Type} [CommRing A] [CommRing B] [DecidableEq e]
    (ρ : A →+* B) (p : e ↪ m) (M : Matrix e m A) (h : Off p → A) (l u : A) (j : m) :
    ρ (solveCols p M h l u j) = solveCols p (M.map ρ) (ρ ∘ h) (ρ l) (ρ u) j := by
  obtain ⟨i, rfl⟩ := (pivotEquiv p).surjective j
  cases i with
  | inr j => simp only [solveCols, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
  | inl i =>
    simp only [solveCols, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, map_mul,
      RingHom.map_mulVec]
    have ha := ρ.map_adjugate (M.submatrix id p)
    simp only [RingHom.mapMatrix_apply] at ha
    rw [ha]
    congr 2
    funext k
    simp [RingHom.map_mulVec]
    rfl

end Pivot
end
end Ex571.Lower
