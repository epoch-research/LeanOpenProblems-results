import Submission.Replica17.Radial.Radial1API

/-! A radial Gram kernel is a pure diagonal kernel if normalized averages of its
values on nonconstant positive squared-distance polynomials vanish. -/
noncomputable section
open scoped RealInnerProductSpace Polynomial
open Finset Set Real Polynomial
namespace Radial23

def leafPoly (r : ℝ) (i j : ℕ) : ℝ[X] :=
  Polynomial.C (2*r^2) * (1 - Polynomial.Chebyshev.T ℝ ((i : ℤ) - (j : ℤ)))

def leaf (r x : ℝ) (i : ℕ) : ℂ :=
  (r : ℂ) * Complex.exp ((((i:ℝ) * Real.arccos x : ℝ) : ℂ) * Complex.I)

@[simp] theorem norm_leaf {r x : ℝ} (hr : 0 ≤ r) (i : ℕ) : ‖leaf r x i‖ = r := by
  simp only [leaf, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem leafPoly_eval {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) (r : ℝ) (i j : ℕ) :
    (leafPoly r i j).eval x = ‖leaf r x i - leaf r x j‖ ^ 2 := by
  have he : (Polynomial.Chebyshev.T ℝ ((i : ℤ) - (j : ℤ))).eval x =
      Real.cos (((i : ℝ) - (j : ℝ))*Real.arccos x) := by
    nth_rw 1 [← Real.cos_arccos hx.1 hx.2]
    rw [Polynomial.Chebyshev.T_real_cos]
    push_cast
    rfl
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  simp only [leafPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one, he, sub_mul, Real.cos_sub, leaf, Complex.normSq_eq_norm_sq, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [mul_one, sq_abs]
  ring


theorem leafPoly_deg {r : ℝ} (hr : 0 < r) {i j : ℕ} (hij : i ≠ j) :
    0 < (leafPoly r i j).natDegree := by
  have hz : (i:ℤ) - (j:ℤ) ≠ 0 := by omega
  have h := Int.natAbs_pos.mpr hz
  rw [leafPoly, natDegree_C_mul (by positivity), natDegree_sub_eq_right_of_natDegree_lt,
    Chebyshev.natDegree_T]
  · exact h
  · simpa only [natDegree_one, Chebyshev.natDegree_T] using h

def off (F : ℝ → ℝ) (r x : ℝ) (i j : ℕ) : ℝ :=
  if i = j then 0 else F (Real.sqrt ((leafPoly r i j).eval x))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Gram estimate for a star of unit directions with common radius. -/
theorem gram_star (V : ℂ → H) (F : ℝ → ℝ) (hG : ∀ x y, inner ℝ (V x) (V y) = F ‖x-y‖)
    {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ Set.Icc (-1) 1) (n : ℕ) (a : ℝ) :
    0 ≤ n * F 0 + ∑ i : Fin n, ∑ j : Fin n, off F r x i j
        + a^2 * F 0 - 2*a*n*F r := by
  classical
  let W : Fin n → H := fun i => V (leaf r x i)
  let S := ∑ i : Fin n, W i
  have hg (i j : Fin n) : inner ℝ (W i) (W j) = (if i = j then F 0 else 0) + off F r x i j := by
    by_cases h : i=j
    · subst j; rw [show W i = V (leaf r x i) from rfl, hG]; simp [off]
    · have hne : i.val ≠ j.val := fun H => h (Fin.ext H)
      simp [W, hG, off, hne, h, leafPoly_eval hx]
  have hSS : inner ℝ S S = n*F 0 + ∑ i : Fin n, ∑ j : Fin n, off F r x i j := by
    simp only [S, sum_inner, inner_sum, hg, sum_add_distrib]; simp; rw [sum_comm]
  have hS0 : inner ℝ S (V 0) = n*F r := by simp [S, W, sum_inner, hG, norm_leaf hr]
  have h0 : inner ℝ (V 0) (V 0) = F 0 := by rw [hG]; simp
  have hs := real_inner_self_nonneg (x := S - a • V 0)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm S (V 0),
      hSS,hS0,h0] at hs
  linarith only [hs]

/-- It suffices to make the *sum*, rather than each absolute off-diagonal entry, small. -/
theorem radial_star_zero (V : ℂ → H) (F : ℝ → ℝ) (hG : ∀ x y, inner ℝ (V x) (V y) = F ‖x-y‖)
    {r : ℝ} (hr : 0 < r) (htest : ∀ n : ℕ, ∃ x ∈ Set.Icc (-1) 1,
      (∑ i : Fin n, ∑ j : Fin n, off F r x i j) ≤ 1) : F r = 0 := by
  by_contra hf
  let a := (F 0 + 1)/(2*F r)
  have ha : 2*a*F r = F 0 + 1 := by dsimp [a]; field_simp
  obtain ⟨n,hn⟩ := exists_nat_gt (1 + a^2 * F 0)
  obtain ⟨x,hx,hx'⟩ := htest n
  have hh := gram_star V F hG hr.le hx n a
  linarith only [hh,hx',hn, (congrArg ((n:ℝ)*·) ha)]

open Radial1 MeasureTheory Filter Topology

private theorem small_zero : Small 0 := ⟨0,0,by norm_num,by norm_num,by simp,by simp⟩
private theorem small_sum_add {f g : ℝ → ℝ} (hf : Small f) (hg : Small g) : Small (f+g) := by
  obtain ⟨R,M,hR,hM,hf,hfs⟩ := hf
  obtain ⟨S,N,hS,hN,hg,hgs⟩ := hg
  exact ⟨max R S,M+N,hR.trans (le_max_left ..),add_nonneg hM hN,
    fun x => (abs_add_le ..).trans (add_le_add (hf x) (hg x)),
    fun x hx=>by simp [hfs x (lt_of_le_of_lt (le_max_left ..) hx), hgs x (lt_of_le_of_lt (le_max_right ..) hx)]⟩
private theorem small_neg {f : ℝ→ℝ} (hf:Small f) : Small (-f) := by
  obtain ⟨R,M,hR,hM,hf,hfs⟩ := hf
  exact ⟨R,M,hR,hM,by simpa using hf, fun t h=>by simp [hfs t h]⟩
private theorem small_finsum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀i∈S,Small (f i)) :
    Small (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using small_zero
  | insert a S ha ih =>
    rw [sum_insert ha]
    exact small_sum_add (hf _ (mem_insert_self ..)) (ih (fun i hi => hf i (mem_insert_of_mem hi)))
private theorem mean_sum (L:Mean) {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀i∈S,Small (f i)) :
    L.app (∑ i ∈ S, f i) = ∑ i ∈ S,L.app (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => have hz := L.smul 0 small_zero; simpa only [sum_empty, zero_smul, zero_mul] using hz
  | insert a S ha ih =>
    have hS := fun i hi => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, L.add (hf _ (mem_insert_self ..)) (small_finsum S f hS), ih hS]

private theorem small_mono {f g : ℝ → ℝ} (hg : Small g) (hb : ∀x, |f x| ≤ |g x|) : Small f := by
  obtain ⟨R,M,hR,hM,h,h'⟩ := hg
  exact ⟨R,M,hR,hM,fun x=>(hb x).trans (h x),fun x hx=>by simpa [h' x hx] using hb x⟩

private theorem gram_bound (V : ℂ → H) (F : ℝ → ℝ) (hg : ∀ x y, inner ℝ (V x) (V y) = F ‖x-y‖)
    {s : ℝ} (hs : 0 ≤ s) : |F s| ≤ F 0 := by
  have hnorm (z:ℂ) : ‖V z‖^2 = F 0 := by rw [← real_inner_self_eq_norm_sq,hg]; simp
  have hh := abs_real_inner_le_norm (V (s:ℂ)) (V 0)
  rw [hg, sub_zero, Complex.norm_real, Real.norm_of_nonneg hs] at hh
  exact hh.trans (by nlinarith [sq_nonneg (‖V (s:ℂ)‖ - ‖V (0:ℂ)‖),hnorm s,hnorm 0])

private theorem has_window {r : ℝ} (hr : 0<r) (n : ℕ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ (∀t, 0≤φ t) ∧ (∫t,φ t)>0 ∧
    tsupport φ ⊆ Set.Ioo (-1) 1 ∧ ∀i j : Fin n, i≠j → ∀t∈tsupport φ, 0<(leafPoly r i j).eval t := by
  classical
  let D := {ij : Fin n × Fin n // ij.1 ≠ ij.2}
  let P : D → ℝ[X] := fun ij => leafPoly r ij.1.1 ij.1.2
  have hD (ij:D) : 0 < (P ij).natDegree := leafPoly_deg hr (fun h=>ij.2 (Fin.ext h))
  let bad : Set ℝ := ⋃ ij:D, {x | (P ij).eval x = 0}
  have hbad : bad.Finite := Set.finite_iUnion fun ij => finite_setOfPred_isRoot
    (ne_of_apply_ne natDegree (by simpa using (hD ij).ne'))
  obtain ⟨x,hx,hnot⟩ := (Set.Ioo_infinite (show (-1:ℝ)<1 by norm_num)).exists_notMem_finite hbad
  have hp (ij:D) : 0<(P ij).eval x := by
    apply lt_of_le_of_ne
    · dsimp [P]; rw [leafPoly_eval ⟨hx.1.le,hx.2.le⟩]; positivity
    · exact fun e=>hnot (Set.mem_iUnion.mpr ⟨ij,e.symm⟩)
  let U := Set.Ioo (-1:ℝ) 1 ∩ ⋂ ij:D, {t | 0 < (P ij).eval t}
  have hU : IsOpen U := isOpen_Ioo.inter (isOpen_iInter_of_finite fun ij=>isOpen_lt continuous_const (P ij).continuous)
  obtain ⟨φ,hsub,hcomp,hcont,hrange,hxone⟩ := exists_contDiff_tsupport_subset (n:=⊤)
    (hU.mem_nhds (show x∈U from ⟨hx,Set.mem_iInter.mpr hp⟩))
  have hnonneg (t) : 0 ≤ φ t := (hrange ⟨t,rfl⟩).1
  exact ⟨φ,hcont.continuous,hcomp,hnonneg,integral_pos_of_integrable_nonneg_nonzero hcont.continuous
    (hcont.continuous.integrable_of_hasCompactSupport hcomp) hnonneg (hxone.trans_ne one_ne_zero),
    fun t ht=>(hsub ht).1,fun i j hij t ht=>Set.mem_iInter.mp (hsub ht).2 (⟨(i,j),hij⟩:D)⟩

/-- Off the origin a radial Gram kernel with vanishing positive-polynomial tests is zero. -/
theorem radial_nugget_of_tests (L : Mean) (V : ℂ → H) (F : ℝ → ℝ)
    (hG : ∀ x y, inner ℝ (V x) (V y) = F ‖x-y‖)
    (ht : ∀ P : ℝ[X], 0<P.natDegree → ∀φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      (∀t∈tsupport φ, 0<P.eval t) → L.app (fun t=>φ t * F (Real.sqrt (P.eval t))) = 0)
    (r : ℝ) (hr : 0 < r) : F r = 0 := by
  classical
  apply radial_star_zero V F hG hr
  intro n
  obtain ⟨φ,hφ,hcs,hφ0,hpos,hsub,hvalid⟩ := has_window hr n
  obtain ⟨M,hM⟩ := hcs.exists_bound_of_continuous hφ
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hφs : Small φ := ⟨1,M,by norm_num,hM',fun t=>by simpa using hM t,fun t ht=>by
    by_contra hn; have := hsub (subset_tsupport φ hn); rw [lt_abs] at ht; grind⟩
  let g (i j : Fin n) (t : ℝ) := φ t * off F r t i j
  have hF0 : 0 ≤ F 0 := (abs_nonneg _).trans (gram_bound V F hG (s:=0) le_rfl)
  have hs (i j : Fin n) : Small (g i j) := by
    refine ⟨1,M*F 0,by norm_num,mul_nonneg hM' hF0,fun t => ?_,fun t ht=>?_⟩
    · simp only [g,abs_mul]; apply mul_le_mul (by simpa using hM t) _ (abs_nonneg _) hM'
      by_cases hij : i.val=j.val
      · simpa [off,hij] using hF0
      · simpa [off,hij] using gram_bound V F hG (Real.sqrt_nonneg ((leafPoly r i j).eval t))
    · suffices φ t=0 by simp [g,this]
      by_contra hn; have := hsub (subset_tsupport φ hn); rw [lt_abs] at ht; grind
  have hzg (i j : Fin n) : L.app (g i j)=0 := by
    by_cases hij:i=j
    · subst j; have hz:=L.smul 0 small_zero; simpa [g,off,Pi.zero_def] using hz
    · have hij' : i.val≠j.val := fun e=>hij (Fin.ext e)
      simpa [g,off,hij'] using ht _ (leafPoly_deg hr hij') φ hφ hcs (hvalid i j hij)
  let T := ∑ i : Fin n, ∑ j : Fin n, g i j
  have hsrow (i:Fin n) := small_finsum univ (g i) (fun j _=>hs i j)
  have hsT : Small T := small_finsum univ _ (fun i _=>hsrow i)
  have hzT : L.app T=0 := by
    simp only [T, mean_sum L univ _ (fun i _=>hsrow i)]
    simp only [mean_sum L univ _ (fun _ _=>hs _ _),hzg,sum_const_zero]
  have hφapp := L.regular hφs (hφ.integrable_of_hasCompactSupport hcs)
  by_contra! hcontra
  have hnon (t : ℝ) : 0 ≤ (T + -φ) t := by
    simp only [Pi.add_apply, Pi.neg_apply,T,Finset.sum_apply,g,←mul_sum]
    by_cases hn: φ t = 0
    · simp [hn]
    · have hq := hsub (subset_tsupport φ hn)
      have hh := hcontra t ⟨hq.1.le,hq.2.le⟩
      nlinarith [mul_le_mul_of_nonneg_left hh.le (hφ0 t)]
  have hlf := L.pos (small_sum_add hsT (small_neg hφs)) hnon
  have hneg : L.app (-φ) = -(L.app φ) := by simpa using L.smul (-1) hφs
  rw [L.add hsT (small_neg hφs),hzT,hneg,hφapp] at hlf
  linarith

end Radial23
