import Submission.TuranLower.Interpolation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Monomial-indexed coefficient vectors for total-degree bounded polynomials. -/

namespace TuranLower
open MvPolynomial Finset Fintype

/-- Exponents of monomials of total degree at most `d`. -/
def Mon (σ : Type*) (d : ℕ) := {m : σ →₀ ℕ // m.sum (fun _ e ↦ e) ≤ d}

noncomputable instance {σ : Type*} [Fintype σ] (d : ℕ) : Fintype (Mon σ d) := by
  classical
  have hle (m : Mon σ d) (i : σ) : m.1 i ≤ d := by
    apply le_trans _ m.2
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m.1 j)) (mem_univ i)
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.1 i, Nat.lt_succ_of_le (hle m i)⟩
  apply Fintype.ofInjective f
  intro x y h
  exact Subtype.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))

/-- The first `n` powers of one variable already give `n` columns. -/
theorem card_mon_ge {σ : Type*} [Fintype σ] (i : σ) {d n : ℕ} (h : n - 1 ≤ d) :
    n ≤ card (Mon σ d) := by
  classical
  let f (j : Fin n) : Mon σ d := ⟨Finsupp.single i j.val, by
    simpa [Finsupp.sum_single_index] using (show j.val ≤ d by have := j.isLt; omega)⟩
  simpa using Fintype.card_le_of_injective f (by
    intro j l he
    apply Fin.ext
    simpa [f] using congrArg (fun m : Mon σ d ↦ m.1 i) he)

/-- `atMon` reads one monomial at a point. -/
noncomputable def atMon {σ K : Type*} [CommRing K] {d : ℕ} (w : σ → K) (m : Mon σ d) : K :=
  m.1.prod fun i e ↦ w i ^ e

/-- Evaluation of a coefficient vector in the bounded monomial basis. -/
noncomputable def atPoint {σ K : Type*} [Fintype σ] [CommRing K] {d : ℕ}
    (c : Mon σ d → K) (w : σ → K) : K := ∑ m, atMon w m * c m

theorem atPoint_coeff {σ K : Type*} [Fintype σ] [Field K] {d : ℕ}
    {p : MvPolynomial σ K} (hp : p.totalDegree ≤ d) (w : σ → K) :
    atPoint (fun m : Mon σ d ↦ coeff m.1 p) w = eval w p := by
  classical
  let u (m : σ →₀ ℕ) := (m.prod fun i e ↦ w i ^ e) * coeff m p
  let s : Finset (Mon σ d) := Finset.subtype (fun m : σ →₀ ℕ ↦ m.sum (fun _ e ↦ e) ≤ d) p.support
  have hmem : ∀ m ∈ p.support, m.sum (fun _ e ↦ e) ≤ d := fun _ hm ↦ (le_totalDegree hm).trans hp
  calc atPoint (fun m : Mon σ d ↦ coeff m.1 p) w
      = ∑ m ∈ s, u m.1 := by
          symm
          apply Finset.sum_subset (s.subset_univ)
          intro m _ hm
          have hzero : coeff m.1 p = 0 := by
            by_contra hn
            exact hm (Finset.mem_subtype.mpr (mem_support_iff.mpr hn))
          simp [u, hzero]
    _ = ∑ m ∈ p.support, u m := (Finset.sum_subtype_of_mem u hmem)
    _ = eval w p := by
      conv_rhs => rw [p.as_sum, map_sum]
      simp only [u, eval_monomial, mul_comm]

/-- Full row rank of the actual matrix of all bounded-degree monomials at
pairwise distinct points, for a row type of any finite shape. -/
theorem monomial_matrix_onto {σ Row K : Type*} [Fintype σ] [Fintype Row] [Field K]
    {d : ℕ} (hd : card Row - 1 ≤ d) {w : Row → σ → K} (hw : Function.Injective w) :
    Function.Surjective (Matrix.mulVec (fun j m ↦ atMon (w j) m : Matrix Row (Mon σ d) K)) := by
  classical
  intro y
  let e := Fintype.equivFin Row
  obtain ⟨p, hp, he⟩ := interpolate (hw.comp e.symm.injective) (y ∘ e.symm)
  refine ⟨fun m ↦ coeff m.1 p, ?_⟩
  funext j
  exact (atPoint_coeff (hp.trans hd) (w j)).trans (by simpa [e] using he (e j))

end TuranLower
