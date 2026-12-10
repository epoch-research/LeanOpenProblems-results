import Mathlib

/-! .                                

                                                                                 
                                                                                  
                                                                                   
                                                                                   
                                                                                   
-/

noncomputable section
namespace Erdos1083.QuadSec17
open MvPolynomial Module LinearMap

variable {K σ τ : Type*} [Field K]

section Coordinates
variable [Fintype σ]

/-- .                                                                        -/
def linPoly (l : Dual K (σ → K)) : MvPolynomial σ K :=
  ∑ i, C (l (Pi.basisFun K σ i)) * X i

lemma linPoly_homogeneous (l : Dual K (σ → K)) : (linPoly l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun _ _ ↦ isHomogeneous_C_mul_X ..)

@[simp] theorem eval_linPoly (x : σ → K) (l : Dual K (σ → K)) : eval x (linPoly l) = l x := by
  simpa [linPoly, Pi.basisFun_repr, mul_comm] using congrArg l ((Pi.basisFun K σ).sum_repr x)

lemma linPoly_ne_zero {l : Dual K (σ → K)} (h : l ≠ 0) : linPoly l ≠ 0 := by
  intro hz
  apply h
  ext x
  simpa using congrArg (eval x) hz

lemma irreducible_linPoly {l : Dual K (σ → K)} (h : l ≠ 0) : Irreducible (linPoly l) := by
  have hn := linPoly_ne_zero h
  apply irreducible_of_totalDegree_eq_one ((linPoly_homogeneous l).totalDegree hn)
  intro r hr
  apply isUnit_iff_ne_zero.mpr
  rintro rfl
  exact hn (eq_zero_iff.mpr fun d ↦ (zero_dvd_iff.mp (hr d)))

/-- .                                                                                   -/
def quadPoly (B : LinearMap.BilinForm K (σ → K)) : MvPolynomial σ K :=
  ∑ i, X i * linPoly (B (Pi.basisFun K σ i))

lemma quadPoly_homogeneous (B : LinearMap.BilinForm K (σ → K)) : (quadPoly B).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ (fun _ _ ↦ (isHomogeneous_X K _).mul (linPoly_homogeneous _))

@[simp] theorem eval_quadPoly (x : σ → K) (B : LinearMap.BilinForm K (σ → K)) :
    eval x (quadPoly B) = B x x := by
  simpa [quadPoly, Pi.basisFun_repr, LinearMap.sum_apply]
    using congrArg (fun y ↦ B y x) ((Pi.basisFun K σ).sum_repr x)

/-- .                                                                       -/
def pull (A : (σ → K) →ₗ[K] (τ → K)) : MvPolynomial τ K →ₐ[K] MvPolynomial σ K :=
  bind₁ fun i ↦ linPoly ((LinearMap.proj i).comp A)

@[simp] theorem eval_pull (A : (σ → K) →ₗ[K] (τ → K)) (f : MvPolynomial τ K) (x : σ → K) :
    eval x (pull A f) = eval (A x) f := by
  simpa only [pull, aeval_eq_eval, eval_linPoly, LinearMap.comp_apply, LinearMap.proj_apply]
    using aeval_bind₁ x (fun i ↦ linPoly ((LinearMap.proj i).comp A)) f

theorem totalDegree_pull_le (A : (σ → K) →ₗ[K] (τ → K)) (f : MvPolynomial τ K) :
    (pull A f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent f, map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  have h := (homogeneousComponent_isHomogeneous i f).aeval _ (fun j ↦
    linPoly_homogeneous ((LinearMap.proj j).comp A))
  exact h.totalDegree_le.trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))

end Coordinates

/-- .                                                                             
                                                                                        -/
private lemma clear_shift (l q : MvPolynomial σ K) (e : σ → K) (f : MvPolynomial σ K) :
    ∃ (n : ℕ) (g : MvPolynomial σ K), ∀ x, eval x l ≠ 0 →
      (eval x l)^n * (eval x f - eval (x - (eval x q / eval x l) • e) f) =
        eval x q * eval x g := by
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨0,0,by simp⟩
  | add f k ihf ihk =>
    obtain ⟨n,g,hg⟩ := ihf
    obtain ⟨m,j,hj⟩ := ihk
    refine ⟨n+m,l^m*g + l^n*j,fun x hx ↦ ?_⟩
    simp only [map_add, map_mul, map_pow, pow_add]
    linear_combination (eval x l)^m * hg x hx + (eval x l)^n * hj x hx
  | mul_X f i ih =>
    obtain ⟨n,g,hg⟩ := ih
    refine ⟨n+1,g * (l*X i - q*C (e i)) + l^n * f * C (e i),fun x hx ↦ ?_⟩
    simp only [map_mul,map_add,map_sub,map_pow,eval_C,eval_X,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul, pow_succ]
    have h := hg x hx
    generalize eval (x - (eval x q / eval x l) • e) f = a at *
    field_simp
    linear_combination (eval x l * x i - eval x q * e i) * h

private lemma dvd_pow_mul_of_shift_zero [Infinite K] (l q : MvPolynomial σ K) (e : σ → K)
    (f : MvPolynomial σ K)
    (hz : ∀ x, eval x l ≠ 0 → eval (x - (eval x q / eval x l) • e) f = 0) :
    ∃ n : ℕ, q ∣ l^n * f := by
  obtain ⟨n,g,hg⟩ := clear_shift l q e f
  refine ⟨n+1,l*g, MvPolynomial.funext fun x ↦ ?_⟩
  by_cases h : eval x l = 0
  · simp [h, pow_succ]
  · have he := hg x h
    rw [hz x h, sub_zero] at he
    simp only [map_mul,map_pow,pow_succ]
    linear_combination (eval x l) * he

/-- .                                                                                    -/
theorem linPoly_dvd_of_vanish [Fintype σ] [Infinite K] (l : Dual K (σ → K)) (e : σ → K)
    (he : l e = 1) (f : MvPolynomial σ K) (hz : ∀ x, l x = 0 → eval x f = 0) : linPoly l ∣ f := by
  obtain ⟨n,hn⟩ := dvd_pow_mul_of_shift_zero 1 (linPoly l) e f (fun x _ ↦ hz _ (by simp [he]))
  simpa using hn

/-- .                                                                               
                                                                                 
                                                                                        -/
structure SectionCondition {V : Type*} [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) : Prop where
  regular : ∃ e v : V, B e e = 0 ∧ B e v ≠ 0
  nonflat : ∀ l : Dual K V, l ≠ 0 → ∃ z, l z = 0 ∧ B z z ≠ 0

/-- .                                                                          
                                                                                -/
theorem quadric_dvd_of_vanish [Fintype σ] [Infinite K] [NeZero (2 : K)]
    (B : LinearMap.BilinForm K (σ → K)) (hs : B.IsSymm) (e v z : σ → K)
    (he : B e e = 0) (hv : B e v ≠ 0) (hez : B e z = 0) (hzz : B z z ≠ 0)
    (f : MvPolynomial σ K) (hz : ∀ x, B x x = 0 → eval x f = 0) : quadPoly B ∣ f := by
  let l : Dual K (σ → K) := (2 : K) • B e
  have hl (x) : l x = 2 * B e x := rfl
  have hn : l ≠ 0 := fun h ↦ mul_ne_zero (NeZero.ne 2) hv (DFunLike.congr_fun h v)
  have hnd : ¬linPoly l ∣ quadPoly B := by
    rintro ⟨g,hg⟩
    have h := congrArg (eval z) hg
    simp [hl,hez,hzz] at h
  obtain ⟨n,hn'⟩ := dvd_pow_mul_of_shift_zero (linPoly l) (quadPoly B) e f (by
    intro x hx
    apply hz
    simp only [eval_linPoly, eval_quadPoly, hl, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, he, hs.eq x e]
    simp only [eval_linPoly,hl] at hx
    have hne : B e x ≠ 0 := right_ne_zero_of_mul hx
    field_simp [hne]
    ring)
  exact ((irreducible_linPoly hn).isRelPrime_iff_not_dvd.mpr hnd).symm.pow_right.dvd_of_dvd_mul_left hn'

theorem SectionCondition.dvd_iff [Fintype σ] [Infinite K] [NeZero (2 : K)]
    {B : LinearMap.BilinForm K (σ → K)} (h : SectionCondition B) (hs : B.IsSymm) (f : MvPolynomial σ K) :
    quadPoly B ∣ f ↔ ∀ x, B x x = 0 → eval x f = 0 := by
  constructor
  · rintro ⟨g,rfl⟩ x hx
    simp [hx]
  · obtain ⟨e,v,he,hv⟩ := h.regular
    obtain ⟨z,hez,hzz⟩ := h.nonflat (B e) (fun hh ↦ hv (DFunLike.congr_fun hh v))
    exact quadric_dvd_of_vanish B hs e v z he hv hez hzz f

end Erdos1083.QuadSec17
