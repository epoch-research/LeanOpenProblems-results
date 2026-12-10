import Submission.JacobianBasis
import Submission.SocleMatrix

/-!
# Sparse coordinate bases at nonreduced isolated points

A Bézoutian polynomial evaluated at a generating root on one side and a nilpotent
thickening of that root on the other side gives a field-spanning set of monomials. The
proof works over arbitrary fields. Only existence of elementary local power certificates
is needed, not quantitative degree bounds on those certificates.
-/

namespace Erdos104.ArtinBasis
open Finset Algebra.TensorProduct MvPolynomial
open scoped BigOperators TensorProduct

variable {F K A : Type*} [Field F] [Field K] [Algebra F K] [CommRing A] [Algebra F A]

private noncomputable def slice (f : A →ₗ[F] F) : K ⊗[F] A →ₗ[F] K :=
  (TensorProduct.rid F K).toLinearMap.comp (f.lTensor K)

@[simp] private theorem slice_tmul (f : A →ₗ[F] F) (x : K) (y : A) :
    slice f (x ⊗ₜ[F] y) = f y • x := by simp [slice]

private theorem exists_slice_ne {B : K ⊗[F] A} (h : B ≠ 0) :
    ∃ f : A→ₗ[F] F, slice f B ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis F A
  let e := TensorProduct.equivFinsuppOfBasisRight (M := K) b
  have he : e B ≠ 0 := by simpa using h
  obtain ⟨i,hi⟩ : ∃ i, e B i ≠ 0 := by contrapose! he; exact Finsupp.ext he
  refine ⟨b.coord i, ?_⟩
  suffices ∀ t : K⊗[F]A, slice (b.coord i) t = e t i from (this B).trans_ne hi
  intro t; induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp [e]
  | add a c ha hc => simp [ha,hc]

private theorem slice_left (f : A→ₗ[F]F) (a : K) (t : K⊗[F]A) :
    slice f ((a ⊗ₜ[F] 1)*t) = a * slice f t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [tmul_mul_tmul,Algebra.smul_def]; ring
  | add t s ht hs => simp [mul_add,ht,hs]

private theorem slice_right (f : A→ₗ[F]F) (a : A) (t : K⊗[F]A) :
    slice f ((1 ⊗ₜ[F] a)*t)=slice (f.comp (LinearMap.mulLeft F a)) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [tmul_mul_tmul]
  | add t s ht hs => simp [mul_add,ht,hs]

/-- A tensor intertwining the action of algebra-generating field elements with
multiplications in any auxiliary algebra has maximal left support. -/
theorem span_of_intertwiner {ι σ} (x : σ→K) (y : σ→A)
    (hg : Algebra.adjoin F (Set.range x)=⊤)
    (s : Finset ι) (l : ι→K) (r : ι→A) (B : K⊗[F]A) (hne : B≠0)
    (hb : B=∑ i∈s, l i⊗ₜ[F]r i) (hxy : ∀i,(x i⊗ₜ[F]1)*B=(1⊗ₜ[F]y i)*B)
    (U : Submodule F K) (hU : ∀i∈s,l i∈U) : U=⊤ := by
  let L : K→ₐ[F]K⊗[F]A := includeLeft
  let R : A→ₐ[F]K⊗[F]A := includeRight
  have hc (t : K) : ∃ b : A, L t*B=R b*B := by
    have ht : t∈Algebra.adjoin F (Set.range x) := by simp [hg]
    induction ht using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; exact ⟨y i,hxy i⟩
    | algebraMap c => exact ⟨algebraMap F A c,by rw [L.commutes,R.commutes]⟩
    | add a b _ _ ih jh =>
      obtain ⟨c,h1⟩ := ih; obtain ⟨d,h2⟩ := jh
      exact ⟨c+d,by simp only [map_add,add_mul,h1,h2]⟩
    | mul a b _ _ ih jh =>
      obtain ⟨c,h1⟩ := ih; obtain ⟨d,h2⟩ := jh
      use c*d; simp only [map_mul]
      calc
        _ = L a*(L b*B) := by ring
        _ = R d*(L a*B) := by rw [h2]; ring
        _ = _ := by rw [h1]; ring
  obtain ⟨f,hf⟩ := exists_slice_ne hne
  have hm (g : A→ₗ[F]F) : slice g B∈U := by
    rw [hb,map_sum]; simpa only [slice_tmul] using U.sum_smul_mem (fun i ↦ g (r i)) hU
  rw [Submodule.eq_top_iff']; intro z
  obtain ⟨b,hb'⟩ := hc (z/slice f B)
  have hh := congrArg (slice f) hb'
  change slice f (((z/slice f B) ⊗ₜ[F] 1)*B) = slice f ((1⊗ₜ[F]b)*B) at hh
  rw [slice_left,slice_right,div_mul_cancel₀ _ hf] at hh
  exact hh ▸ hm _


section Thickened
variable [Algebra K A] [IsScalarTower F K A]

/-- The right-hand coefficients of the divided rows can lie in any algebra over the
root field, not necessarily a field. They need only yield a determinant nonzero
upon substitution of the left tuple. -/
theorem box_span_of_thickened_rows {σ : Type*} [Fintype σ] [DecidableEq σ]
    (x : σ→K) (y : σ→A) (hg : Algebra.adjoin F (Set.range x)=⊤)
    (p : σ→MvPolynomial σ F) (d : Matrix σ σ (MvPolynomial σ A))
    (hz : ∀i, aeval x (p i)=0)
    (hrow : ∀i,MvPolynomial.map (algebraMap F A) (p i) = ∑ j,d i j*(X j-C (y j)))
    (hdet : (eval (fun j ↦ algebraMap K A (x j))) d.det≠0) (m : σ→σ→ℕ)
    (hdeg : ∀i j t,degreeOf t (d i j)≤ m i t) :
    Submodule.span F {a : K | ∃ e : σ→₀ℕ, (∀t,e t≤∑i,m i t) ∧ e.prod (fun j l ↦ x j^l)=a}=⊤ := by
  classical
  let L : K→ₐ[F]K⊗[F]A := includeLeft
  let R : A→ₐ[F]K⊗[F]A := includeRight
  let mu : K⊗[F]A →ₐ[F] A := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom F K A)
    (AlgHom.id F A) (fun _ _ ↦ Commute.all _ _)
  let phi := eval₂Hom R.toRingHom (fun j ↦ L (x j))
  have hmu : mu.toRingHom.comp phi=eval (fun j ↦ algebraMap K A (x j)) := by
    ext c <;> simp [mu,phi,L,R]
  have hbase : phi.comp (MvPolynomial.map (algebraMap F A))=L.toRingHom.comp (aeval x).toRingHom := by
    ext c <;> simp [phi,L,R]
  let B := phi d.det
  have hB : B≠0 := by
    have hh := DFunLike.congr_fun hmu d.det
    change mu B = _ at hh
    intro h; rw [h,map_zero] at hh; exact hdet hh.symm
  let M := phi.mapMatrix d
  let v := fun j ↦ L (x j)-R (y j)
  have hm : M.mulVec v=0 := by
    ext i
    have hh := DFunLike.congr_fun hbase (p i)
    have h2 := congrArg phi (hrow i)
    change phi (MvPolynomial.map _ (p i)) = L (aeval x (p i)) at hh
    rw [hh,hz i,map_zero,map_sum] at h2
    simpa [M,v,phi,Matrix.mulVec,dotProduct] using h2.symm
  have hc : ∀ i,L (x i)*B=R (y i)*B := by
    intro i
    have hh := congrArg (fun h:σ→K⊗[F]A ↦ M.adjugate.mulVec h) hm
    simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.mulVec_zero,
      Matrix.smul_mulVec,Matrix.one_mulVec] at hh
    have hi := congrFun hh i
    change M.det*(L (x i)-R (y i))=0 at hi
    have hM : B=M.det := RingHom.map_det phi d
    rw [hM]; linear_combination hi
  let mono (e:σ→₀ℕ) := e.prod (fun j l ↦ x j^l)
  have hbr : B=∑e∈d.det.support,mono e ⊗ₜ[F] d.det.coeff e := by
    change phi d.det=_; conv_lhs => rw [d.det.as_sum]
    rw [map_sum]; apply sum_congr rfl; intro e _
    change eval₂ R.toRingHom (fun j ↦ L (x j)) _=_
    rw [eval₂_monomial]
    have he : e.prod (fun j l ↦ L (x j)^l)=L (mono e) := by simp [mono,Finsupp.prod]
    rw [he]; simp [L,R,tmul_mul_tmul]
  apply span_of_intertwiner x y hg _ _ _ B hB hbr hc
  intro e he
  exact Submodule.subset_span ⟨e,fun t ↦ (monomial_le_degreeOf t he).trans
    (FiberSeparator.det_degreeOf_le d t _ (fun i j ↦ hdeg i j t)),rfl⟩

end Thickened

private theorem eval_map_det {σ A B : Type*} [Fintype σ] [DecidableEq σ] [CommRing A] [CommRing B]
    (q : A→+*B) (d : Matrix σ σ (MvPolynomial σ A)) (v : σ → A) :
    q ((eval v) d.det) = eval (q ∘ v) (((MvPolynomial.map (σ:=σ) q).mapMatrix d).det) := by
  rw [←RingHom.map_det (MvPolynomial.map (σ:=σ) q) d]; exact map_eval q v _

section Isolated
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
local notation "P" => MvPolynomial σ K

/-- Base change to the translated coordinates around the chosen field-valued root. -/
noncomputable def atRoot (x : σ→K) (f : MvPolynomial σ F) : MvPolynomial σ K :=
  eval₂ ((C : K→+*P).comp (algebraMap F K)) (fun i ↦ C (x i)+X i) f

/-- A bounded multidegree monomial catalog spans the whole field generated by an
isolated root, including nonreduced components. The local power certificates allow
multipliers with arbitrary other zero sets and no degree/multiplicity bounds. -/
theorem box_span_of_power_certificate (x : σ→K) (hg : Algebra.adjoin F (Set.range x)=⊤)
    (p : σ→MvPolynomial σ F) (hz : ∀i, aeval x (p i)=0)
    (n : σ→ℕ) (g : σ→P) (T : Matrix σ σ P) (hgn : ∀ i, constantCoeff (g i)≠0)
    (hT : T.mulVec (fun i ↦ atRoot x (p i))=fun i ↦ g i*X i^(n i+1)) :
    Submodule.span F {a : K | ∃ e : σ→₀ℕ, (∀t,e t≤∑i,degreeOf t (p i)) ∧
      e.prod (fun j l ↦ x j^l)=a}=⊤ := by
  classical
  let kF := (C : K→+*P).comp (algebraMap F K)
  let y (j:σ) : P := C (x j)+X j
  let u (i:σ) := atRoot x (p i)
  choose d hrow hd _ using fun i ↦ FiberSeparator.exists_divided_row_map kF (p i) y
  let E := eval (fun j ↦ (C (x j) : P))
  let D : Matrix σ σ (MvPolynomial σ P) := d
  let A0 := E.mapMatrix D
  have hmap : E.comp (MvPolynomial.map kF) = (C : K→+*P).comp (aeval x).toRingHom := by
    ext c <;> simp [kF,E]
  have ha : A0.mulVec X=u := by
    ext1 i
    have hh := congrArg E (hrow i)
    have h := DFunLike.congr_fun hmap (p i)
    change E ((MvPolynomial.map kF) (p i))=C (aeval x (p i)) at h
    simp only [map_sub,h,hz,map_zero,zero_sub,map_sum,map_mul,E,eval_X,eval_C] at hh
    simp only [y,sub_add_cancel_left,mul_neg,sum_neg_distrib,neg_inj] at hh
    exact hh.symm
  let J := Socle.boxIdeal K n ⊔ Ideal.span (Set.range u)
  let q := Ideal.Quotient.mk J
  let P' := P ⧸ J
  let D' := (MvPolynomial.map q).mapMatrix D
  have hj : q A0.det≠0 := fun h ↦ Socle.det_not_mem_box_sup n u g A0 T hgn ha hT
    (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hqf (i) : q (u i)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (le_sup_right (α:=Ideal P) (Ideal.subset_span ⟨i,rfl⟩))
  refine box_span_of_thickened_rows x (q ∘ y) hg p D' hz (fun i ↦ ?_) ?_ _ (fun i j t ↦ ?_)
  · have hh := congrArg (MvPolynomial.map q) (hrow i)
    simp only [map_sub,map_C,map_sum,map_mul,map_X] at hh
    change _ - C (q (u i)) = _ at hh
    rw [hqf,map_zero,sub_zero,MvPolynomial.map_map] at hh
    exact hh
  · have he : q A0.det = eval (fun j ↦ algebraMap K P' (x j)) D'.det := by
      calc
        _ = q (E D.det) := by rw [RingHom.map_det E]
        _ = _ := eval_map_det q D (fun j ↦ C (x j))
    exact he ▸ hj
  · apply le_trans _ (hd i j t)
    simp only [degreeOf_eq_sup,D',D,RingHom.mapMatrix_apply]
    exact Finset.sup_mono (support_map_subset q _)

/-- Ideal-theoretic version: denominators are only required to be units at the
translated origin (checked by the constant coefficient). -/
theorem box_span_of_local_powers (x : σ→K) (hg : Algebra.adjoin F (Set.range x)=⊤)
    (p : σ→MvPolynomial σ F) (hz : ∀i, aeval x (p i)=0)
    (hi : ∀i,∃ (g:P) (n:ℕ), constantCoeff g≠0 ∧
      g*X i^(n+1) ∈ Ideal.span (Set.range fun j ↦ atRoot x (p j))) :
    Submodule.span F {a : K | ∃ e : σ→₀ℕ, (∀t,e t≤∑i,degreeOf t (p i)) ∧
      e.prod (fun j l ↦ x j^l)=a}=⊤ := by
  classical
  choose g n hgn hgm using hi
  choose T hT using fun i ↦ Ideal.mem_span_range_iff_exists_fun.mp (hgm i)
  exact box_span_of_power_certificate x hg p hz n g T hgn (_root_.funext hT)

end Isolated
end Erdos104.ArtinBasis
