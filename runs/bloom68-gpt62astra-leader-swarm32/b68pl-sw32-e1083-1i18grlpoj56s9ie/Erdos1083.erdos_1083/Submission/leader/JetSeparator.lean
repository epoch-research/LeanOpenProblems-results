import Submission.JetDeterminant
import Submission.Bezoutian
import Submission.IsolatedLocalizer
/-! # Bounded-degree separators from the local Bézoutian -/
namespace Erdos1083.Jets
open Matrix MvPolynomial
variable {ι k τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [Field k]
local notation "P" => MvPolynomial ι k
omit [Fintype τ] in
/-- A dual functional on the coefficients of the Bézoutian distinguishes the
origin from *every* other common zero of the equations (including any positive-
dimensional components). `F q` is the divided-difference matrix evaluated at
`X=q`; only the standard difference identity is required. -/
theorem exists_separator_functional_on (f : ι → P) (F : (ι → k) → Matrix ι ι P)
    (S : Set (ι → k)) (hS : 0 ∈ S)
    (hF : ∀ q ∈ S, F q *ᵥ (fun j => C (q j) - X j) = -f)
    (hisol : ∀ i, ∃ (e : ℕ) (u : P), constantCoeff u ≠ 0 ∧
      u * X i ^ (e+1) ∈ Ideal.span (Set.range f)) :
    ∃ L : P →ₗ[k] k, L (F 0).det = 1 ∧
      ∀ q ∈ S, q ≠ 0 → L (F q).det = 0 := by
  classical
  let I := Ideal.span (Set.range f)
  let J := originSaturation I
  have h0 : F 0 *ᵥ X = f := by
    have h0F := hF 0 hS
    have e : (fun j => C ((0 : ι → k) j) - X (R:=k) j) = -X := by ext1 j; simp
    rw [e, Matrix.mulVec_neg] at h0F
    exact neg_injective h0F
  have hn : (F 0).det ∉ J := by
    rintro ⟨u,hu,hi⟩
    exact transition_det_survives f (F 0) h0 hisol u hu hi
  let π := (Ideal.Quotient.mkₐ k J).toLinearMap
  have hp : π (F 0).det ≠ 0 := (Ideal.Quotient.eq_zero_iff_mem).not.mpr hn
  obtain ⟨ell,hell⟩ := Module.Projective.exists_dual_eq_one k hp
  refine ⟨ell.comp π, hell, ?_⟩
  intro q hz hq
  obtain ⟨j,hj⟩ : ∃ j, q j ≠ 0 := by contrapose! hq; exact funext hq
  let v : ι → P := fun i => C (q i) - X i
  have hIv (i : ι) : (F q *ᵥ v) i ∈ I := by
    have := congrFun (hF q hz) i
    change (F q *ᵥ (fun j => C (q j) - X j)) i ∈ I
    rw [this]; exact I.neg_mem (Ideal.subset_span (Set.mem_range_self _))
  have hj' : constantCoeff (v j) ≠ 0 := by simpa [v] using hj
  have hvan : (F q).det ∈ J :=
    ⟨v j, hj', by rw [mul_comm]; exact det_mul_entry_mem (F q) v I hIv j⟩
  have hp' : π (F q).det = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hvan
  simp [LinearMap.comp_apply, hp']


/-- The same construction at an arbitrary rational root of a rectangular system.
A row reduction over the *coefficient* polynomial ring does not cost degree
in the outer variables. -/
theorem exists_rectangular_functional
    (f : τ → P) (F : (ι → k) → Matrix τ ι P) (S : Set (ι → k)) (p : ι → k) (hp : p ∈ S)
    (hF : ∀ q ∈ S, F q *ᵥ (fun j => C (q j) - X j) = -f)
    (B : Matrix ι τ P) (m : ℕ) (u : P) (hu : eval p u ≠ 0)
    (hB : ∀ i, (B *ᵥ f) i = u * (X i - C (p i)) ^ (m + 1)) :
    ∃ L : P →ₗ[k] k, L (B * F p).det = 1 ∧ ∀ q ∈ S, q ≠ p → L (B * F q).det = 0 := by
  classical
  let φ : P →ₐ[k] P := aeval fun i => X i + C (p i)
  let ψ : P →+* P := φ.toRingHom
  have hφX (i : ι) : ψ (X i) = X i + C (p i) := aeval_X _ _
  have hφC (c : k) : ψ (C c) = C c := aeval_C _ _
  let f' : ι → P := fun i => ψ ((B *ᵥ f) i)
  have hclr (i : ι) : f' i = ψ u * X i ^ (m+1) := by
    simp only [f', hB, map_mul, map_pow, map_sub, hφX, hφC, add_sub_cancel_right]
  have hφu : constantCoeff (ψ u) ≠ 0 := by
    have hf : eval 0 (ψ u) = eval p u := by
      change aeval (R:=k) (0 : ι → k) (aeval (fun i => X (R:=k) i + C (p i)) u) = _
      rw [comp_aeval_apply]
      simp only [map_add, aeval_X, Pi.zero_apply, aeval_C, Algebra.algebraMap_self_apply, zero_add]
      rfl
    simpa only [eval_zero, RingHom.comp_apply] using hf.trans_ne hu
  let T : Set (ι → k) := {y | y + p ∈ S}
  let G (y : ι → k) : Matrix ι ι P := ψ.mapMatrix (B * F (y+p))
  have hg (y : ι → k) (hy : y ∈ T) : G y *ᵥ (fun j => C (y j) - X j) = -f' := by
    let z : ι → P := fun j => C ((y+p) j) - X j
    have hz : ψ ∘ z = fun j => C (y j) - X j := by
      ext1 j; simp only [Function.comp_apply,z,map_sub,hφX,hφC,Pi.add_apply,map_add]; ring
    have hh : (B * F (y+p)) *ᵥ z = -(B *ᵥ f) := by
      rw [← mulVec_mulVec, show F (y+p) *ᵥ z = -f from hF _ hy, mulVec_neg]
    rw [← hz]
    ext1 i
    rw [show G y = (B * F (y+p)).map ψ from ψ.mapMatrix_apply _, ← ψ.map_mulVec, hh]
    simp [f']
  have hpow (i : ι) : ∃ (e : ℕ) (v : P), constantCoeff v ≠ 0 ∧
      v * X i ^ (e+1) ∈ Ideal.span (Set.range f') :=
    ⟨m,ψ u,hφu,hclr i ▸ Ideal.subset_span (Set.mem_range_self i)⟩
  obtain ⟨L,hp',hs'⟩ := exists_separator_functional_on f' G T
    (show 0 ∈ T by change 0+p ∈ S; simpa using hp) hg hpow
  refine ⟨L.comp φ.toLinearMap, ?_, ?_⟩
  · change L (ψ _) = 1
    simpa only [G, zero_add, ← RingHom.map_det] using hp'
  · intro q hq hn
    have hT : q-p ∈ T := by change q-p+p ∈ S; simpa using hq
    change L (ψ _) = 0
    simpa only [G, sub_add_cancel, ← RingHom.map_det] using hs' _ hT (sub_ne_zero.mpr hn)

open Erdos1083.Bezoutian

/-- Any isolated rational point of a system of equations of degree `D` can be
isolated by a polynomial of degree at most `D` times the ambient dimension.
Positive-dimensional or nonreduced components elsewhere do not matter. -/
theorem bounded_separator_of_isolated (f : τ → P) (D : ℕ) (hD : ∀ i, (f i).totalDegree ≤ D)
    {p : ι → k} (hp : vanishingIdeal k {p} ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    ∃ g : P, g.totalDegree ≤ Fintype.card ι * D ∧ eval p g = 1 ∧
      ∀ q ∈ zeroLocus k (Ideal.span (Set.range f)), q ≠ p → eval q g = 0 := by
  classical
  obtain ⟨m,u,hm,hu,hpow⟩ := exists_cleared_coordinate_powers_of_minimalPrime hp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  choose B hB using fun i => Ideal.mem_span_range_iff_exists_fun.mp (hpow i)
  let BG : Matrix ι τ P := Matrix.of B
  let S := zeroLocus k (Ideal.span (Set.range f))
  have hS : p ∈ S := fun h hh => (mem_vanishingIdeal_singleton_iff p h).mp (hp.le hh)
  let A := MvPolynomial ι P
  choose H degH eqH using fun i => exists_dividedDifference (X : ι → P) (MvPolynomial.map C (f i))
  let F (q : ι → k) : Matrix τ ι P := Matrix.of fun i j => eval (C ∘ q) (H i j)
  have hF (q) (hq : q ∈ S) : F q *ᵥ (fun j => C (q j) - X j) = -f := by
    funext i
    have hq' : eval q (f i) = 0 := hq (f i) (Ideal.subset_span (Set.mem_range_self i))
    have hh := congrArg (eval (C ∘ q)) (eqH i)
    have hy : eval (X : ι → P) (MvPolynomial.map C (f i)) = f i := by
      rw [eval_map]; exact aeval_X_left_apply _
    change (∑ j, eval (C ∘ q) (H i j) * (C (q j) - X j)) = -(f i)
    simpa only [hy, map_sub, eval_C, ← map_eval, hq', map_zero, zero_sub, map_sum,
      map_mul, eval_X, Function.comp_apply] using hh.symm
  obtain ⟨L,hL,hq⟩ := exists_rectangular_functional f F S p hS hF BG m u hu (fun i => hB i)
  let M : Matrix ι ι A := (BG.map (C : P →+* A)) * (Matrix.of H)
  have hM (i j) : (M i j).totalDegree ≤ D := by
    change (∑ l, C (B i l) * H l j).totalDegree ≤ D
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (degH l j).trans ((Finset.sup_mono (MvPolynomial.support_map_subset C (f l))).trans (hD l))
  have heval (q : ι → k) : eval (algebraMap k P ∘ q) M.det = (BG * F q).det := by
    rw [RingHom.map_det]
    congr 1
    ext1 i j
    change eval (C ∘ q) (∑ l, C (B i l) * H l j) = ∑ l, B i l * eval (C ∘ q) (H l j)
    simp only [map_sum, map_mul, eval_C]
  refine ⟨coeffPost L M.det, (coeffPost_totalDegree_le _ _).trans (totalDegree_det_le _ D hM),?_,?_⟩
  · rw [eval_coeffPost, heval, hL]
  · intro q hqs hn
    rw [eval_coeffPost,heval,hq q hqs hn]

end Erdos1083.Jets
