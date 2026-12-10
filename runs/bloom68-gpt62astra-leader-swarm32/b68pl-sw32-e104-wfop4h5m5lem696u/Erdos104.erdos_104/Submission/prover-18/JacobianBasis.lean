import FormalConjecturesUtil
import Submission.FiberSeparator

/-!
# Bounded multidegree basis at a full-rank isolated root

A Jacobian separator gives a field-spanning set without a bound on the degree of
its ambient extension or on other components of the equations. Its coordinatewise
degree bound is useful for producing a pole-controlled coefficient space on a curve.
-/

namespace Erdos104.JacobianBasis

open scoped TensorProduct BigOperators
open Finset Algebra.TensorProduct

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private noncomputable def contract (f : K →ₗ[F] F) : K ⊗[F] K →ₗ[F] K :=
  (TensorProduct.rid F K).toLinearMap.comp (f.lTensor K)

@[simp] private theorem contract_tmul (f : K →ₗ[F] F) (x y : K) :
    contract f (x ⊗ₜ[F] y) = f y • x := by simp [contract]

private theorem exists_contract_ne {B : K ⊗[F] K} (h : B ≠ 0) :
    ∃ f : K→ₗ[F] F, contract f B ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis F K
  let e := TensorProduct.equivFinsuppOfBasisRight (M := K) b
  have he : e B ≠ 0 := by simpa using h
  obtain ⟨i,hi⟩ : ∃ i, e B i ≠ 0 := by contrapose! he; exact Finsupp.ext he
  refine ⟨b.coord i, ?_⟩
  suffices ∀ t : K⊗[F]K, contract (b.coord i) t = e t i from (this B).trans_ne hi
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp [e]
  | add a c ha hc => simp [ha,hc]

private theorem contract_left (f : K→ₗ[F]F) (a : K) (t : K⊗[F]K) :
    contract f ((a ⊗ₜ[F] 1) * t) = a * contract f t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [tmul_mul_tmul, Algebra.smul_def]; ring
  | add t s ht hs => simp [mul_add,ht,hs]

private theorem contract_right (f : K→ₗ[F]F) (a : K) (t : K⊗[F]K) :
    contract f ((1 ⊗ₜ[F] a) * t) = contract (f.comp (LinearMap.mulLeft F a)) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [tmul_mul_tmul]
  | add t s ht hs => simp [mul_add,ht,hs]

/-- Every nonzero centralizing tensor uses first factors spanning the whole field.
The conclusion also applies to extensions not assumed finite or separable. -/
theorem eq_top_of_separator {ι} (s : Finset ι) (l r : ι → K) (B : K ⊗[F] K)
    (hne : B ≠ 0) (hb : B=∑ i∈s, l i ⊗ₜ[F] r i)
    (hcomm : ∀ x : K, (x ⊗ₜ[F] 1)*B=(1 ⊗ₜ[F] x)*B)
    (U : Submodule F K) (hu : ∀ i∈s, l i∈U) : U=⊤ := by
  obtain ⟨f,hf⟩ := exists_contract_ne hne
  have hm (g : K →ₗ[F] F) : contract g B ∈ U := by
    rw [hb, map_sum]
    simpa only [contract_tmul] using U.sum_smul_mem (fun i ↦ g (r i)) hu
  rw [Submodule.eq_top_iff']
  intro y
  let a := y / contract f B
  have eq := congrArg (contract f) (hcomm a)
  rw [contract_left, contract_right] at eq
  have hy : a*contract f B = y := div_mul_cancel₀ _ hf
  rw [hy] at eq
  exact eq ▸ hm _


open MvPolynomial

private theorem comm_of_generators {ι} (x : ι→K) (hg : IntermediateField.adjoin F (Set.range x)=⊤)
    {B : K⊗[F]K} (h : ∀ i, (x i ⊗ₜ[F] 1)*B=(1 ⊗ₜ[F] x i)*B) :
    ∀ a:K, (a ⊗ₜ[F] 1)*B=(1 ⊗ₜ[F] a)*B := by
  let L : K →ₐ[F] K⊗[F]K := includeLeft
  let R : K →ₐ[F] K⊗[F]K := includeRight
  intro y
  change L y*B=R y*B
  have hy : y∈IntermediateField.adjoin F (Set.range x) := by simp [hg]
  induction hy using IntermediateField.adjoin_induction with
  | mem a ha => obtain ⟨i,rfl⟩ := ha; exact h i
  | algebraMap c => rw [L.commutes,R.commutes]
  | add a b _ _ ha hb => simp only [map_add,add_mul,ha,hb]
  | mul a b _ _ ha hb =>
    simp only [map_mul]
    calc
      _ = L b*(L a*B) := by ring
      _ = R a*(L b*B) := by rw [ha]; ring
      _ = _ := by rw [hb]; ring
  | inv a _ ha =>
    by_cases h0 : a=0
    · simp [h0]
    have hL : L a⁻¹*L a=1 := by rw [←map_mul]; simp [h0]
    have hR : R a⁻¹*R a=1 := by rw [←map_mul]; simp [h0]
    calc
      L a⁻¹*B = (L a⁻¹*R a⁻¹)*(R a*B) := by rw [mul_assoc,←mul_assoc (R a⁻¹),hR,one_mul]
      _ = (L a⁻¹*R a⁻¹)*(L a*B) := by rw [ha]
      _ = (L a⁻¹*L a)*(R a⁻¹*B) := by ring
      _ = _ := by rw [hL,one_mul]

private theorem det_degree_bound {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : Matrix σ σ (MvPolynomial σ K)) (m : σ→σ→ℕ)
    (hm : ∀ i j t, degreeOf t (d i j) ≤ m i t) (t : σ) :
    degreeOf t d.det ≤ ∑ i,m i t := by
  rw [Matrix.det_apply]
  apply (degreeOf_sum_le ..).trans
  apply Finset.sup_le
  intro e _
  have he : degreeOf t (∏ i,d (e i) i) ≤ ∑ i,m i t := by
    calc
      _ ≤ ∑ i,degreeOf t (d (e i) i) := degreeOf_prod_le ..
      _ ≤ ∑ i,m (e i) t := sum_le_sum (fun i _ ↦ hm ..)
      _ = _ := Equiv.sum_comp e (fun i ↦ m i t)
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hh|hh <;> simp [hh,he]

/-- A regular root of a square polynomial system generates a field spanned by the
monomials in the rowwise multidegree box. `d` supplies divided differences and
`hjac` checks their specialization (the Jacobian). No finite-degree assumption,
separability of the whole ideal, or global complete intersection is required. -/
theorem box_span_of_divided_rows {σ : Type*} [Fintype σ] [DecidableEq σ] (x : σ→K)
    (hg : IntermediateField.adjoin F (Set.range x)=⊤)
    (p : σ→MvPolynomial σ F) (d : Matrix σ σ (MvPolynomial σ K))
    (hzero : ∀i, aeval x (p i)=0)
    (hrow : ∀i, MvPolynomial.map (algebraMap F K) (p i) = ∑ j, d i j*(X j-C (x j)))
    (hjac : (d.map (eval x)).det≠0) (m : σ→σ→ℕ)
    (hdeg : ∀ i j t, degreeOf t (d i j) ≤ m i t) :
    Submodule.span F {a : K | ∃ e : σ→₀ℕ, (∀ t, e t≤∑ i,m i t) ∧
      e.prod (fun j l ↦ x j^l)=a}=⊤ := by
  classical
  let L : K →ₐ[F] K⊗[F]K := includeLeft
  let R : K →ₐ[F] K⊗[F]K := includeRight
  let mu : K⊗[F]K →ₐ[F] K := lmul' F
  let phi := eval₂Hom R.toRingHom (fun j ↦ L (x j))
  have hmu : mu.toRingHom.comp phi=eval x := by
    ext c <;> simp [mu,phi,L,R]
  have hbase : phi.comp (MvPolynomial.map (algebraMap F K)) = L.toRingHom.comp (aeval x).toRingHom := by
    ext c <;> simp [phi,L,R]
  let B := phi d.det
  have hB : B≠0 := by
    have hh := DFunLike.congr_fun hmu d.det
    change mu B = (eval x) d.det at hh
    intro hz
    rw [hz,map_zero] at hh
    exact hjac ((RingHom.map_det (eval x) d).symm.trans hh.symm)
  let M := phi.mapMatrix d
  let v := fun j ↦ L (x j)-R (x j)
  have hm : M.mulVec v=0 := by
    ext i
    have hh := DFunLike.congr_fun hbase (p i)
    have h2 := congrArg phi (hrow i)
    change phi (MvPolynomial.map _ (p i)) = L (aeval x (p i)) at hh
    rw [hh,hzero i,map_zero,map_sum] at h2
    simpa [M,v,phi,Matrix.mulVec,dotProduct] using h2.symm
  have hc : ∀ i, L (x i)*B=R (x i)*B := by
    intro i
    have hh := congrArg (fun h:σ→K⊗[F]K ↦ M.adjugate.mulVec h) hm
    simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.mulVec_zero,
      Matrix.smul_mulVec,Matrix.one_mulVec] at hh
    have hi := congrFun hh i
    change M.det*(L (x i)-R (x i))=0 at hi
    have hdet : B=M.det := RingHom.map_det phi d
    rw [hdet]
    linear_combination hi
  let mono (e : σ→₀ℕ) := e.prod (fun j l ↦ x j^l)
  have hbr : B=∑ e∈d.det.support, mono e ⊗ₜ[F] d.det.coeff e := by
    change phi d.det = _
    conv_lhs => rw [d.det.as_sum]
    rw [map_sum]
    apply sum_congr rfl
    intro e _
    change eval₂ R.toRingHom (fun j ↦ L (x j)) _ = _
    rw [eval₂_monomial]
    have he : e.prod (fun j l ↦ L (x j)^l) = L (mono e) := by
      simp [mono,Finsupp.prod]
    rw [he]
    simp [L,R,tmul_mul_tmul]
  apply eq_top_of_separator _ _ _ B hB hbr (comm_of_generators x hg hc)
  intro e he
  exact Submodule.subset_span ⟨e,fun t ↦ (monomial_le_degreeOf t he).trans
    (det_degree_bound d m hdeg t),rfl⟩


/-- Choose an actual basis of bounded-pole generators from a spanning catalog. -/
theorem basis_in_catalog [FiniteDimensional F K] (S : Set K) (hS : Submodule.span F S=⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank F K)) F K, ∀i, b i∈S := by
  classical
  obtain ⟨s,hs,hs',hi⟩ := exists_linearIndependent F S
  have hh : (⊤ : Submodule F K)≤Submodule.span F (Set.range ((↑):s→K)) := by
    simp [hs',hS]
  let b := Module.Basis.mk hi hh
  let := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  exact ⟨b.reindex e,fun i ↦ by simpa [b] using hs (e.symm i).property⟩

/-- The low-pole interpolation reservoir. Over a function field with a transcendental
base parameter `t`, multiplying a bounded-pole basis by the first N powers of `t`
gives N·[K:F] independent coefficients over the constant field. -/
theorem coefficient_reservoir {k : Type*} [Field k] [Algebra k F] [Algebra k K]
    [IsScalarTower k F K] [FiniteDimensional F K] (S : Set K) (hS : Submodule.span F S=⊤)
    (t : F) (ht : Transcendental k t) (N : ℕ) :
    ∃ b : Module.Basis (Fin (Module.finrank F K)) F K, (∀i, b i∈S) ∧
      LinearIndependent k (fun ij : Fin N × Fin (Module.finrank F K) ↦
        (t^(ij.1:ℕ)) • b ij.2) := by
  obtain ⟨b,hb⟩ := basis_in_catalog S hS
  have hp := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
  have ht' : LinearIndependent k (fun i:Fin N ↦ t^(i:ℕ)) := by
    simpa [Function.comp_def] using hp.comp ((↑):Fin N→ℕ) Fin.val_injective
  exact ⟨b,hb,linearIndependent_smul ht' b.linearIndependent⟩

/-- A Jacobian unit on an algebra-generating root yields a common bounded-multidegree
basis (no degree/separability assumptions on the extension). -/
theorem box_span_of_jacobian {σ : Type*} [Fintype σ] [DecidableEq σ] (x : σ→K)
    (hg : IntermediateField.adjoin F (Set.range x)=⊤)
    (p : σ→MvPolynomial σ F) (hz : ∀i, aeval x (p i)=0)
    (hj : Matrix.det (n := σ) (fun i j ↦ aeval x (pderiv j (p i))) ≠ 0) :
    Submodule.span F {a : K | ∃ e : σ→₀ℕ, (∀ t, e t≤∑ i,degreeOf t (p i)) ∧
      e.prod (fun j l ↦ x j^l)=a}=⊤ := by
  classical
  choose D hD hb hJ using fun i ↦ FiberSeparator.exists_divided_row_map (algebraMap F K) (p i) x
  refine box_span_of_divided_rows x hg p D hz (fun i ↦ ?_) ?_ _ hb
  · have h : eval₂ (algebraMap F K) x (p i)=0 := hz i
    simpa [h] using hD i
  · have he : Matrix.map D (eval x)=(fun i j ↦ aeval x (pderiv j (p i))) := Matrix.ext (fun i j ↦ hJ i j)
    rwa [he]

end Erdos104.JacobianBasis
