import Submission.TorusEqui
import Submission.TorusGrid
/-! # Error propagation for rounded torus factors and rectangular partial products. -/
namespace Torus97
open scoped ComplexConjugate BigOperators

lemma approx_fact (a u b v : ℂ) (hu : ‖u‖ = 1) (ha : ‖a-b‖ ≤ (1:ℝ)/10^245)
    (hv : ‖u-v‖ ≤ (1:ℝ)/10^245) (hb : ‖b‖ ≤ 3) :
    ‖(1-a/u) - (1-b*conj v)‖ ≤ 4/10^245 := by
  have h : conj u * u = 1 := by simpa [hu] using Complex.conj_mul' u
  have hz : u ≠ 0 := by intro hh; simp [hh] at hu
  have hrw : (1-a/u) - (1-b*conj v) = -((a-b)*conj u + b*conj (u-v)) := by
    have hi : u⁻¹ = conj u := by exact (eq_inv_of_mul_eq_one_left h).symm
    rw [div_eq_mul_inv,hi,map_sub];ring
  rw [hrw,norm_neg]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,hu,mul_one]
  apply (add_le_add ha (mul_le_mul hb hv (norm_nonneg _) (by norm_num))).trans
  norm_num

lemma pre_succ_simple (f : Fin 8 → ℂ) (j : Fin 7) : pre f j.succ = pre f j.castSucc * f j.castSucc := by
  have hd : Finset.univ.filter (fun v => v < j.succ) = insert j.castSucc (Finset.univ.filter (fun v => v < j.castSucc)) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    change v.val < j.val+1 ↔ v=j.castSucc ∨ v.val<j.val
    rw [Nat.lt_add_one_iff]
    constructor
    · intro hv
      rcases hv.eq_or_lt with h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr h
    · rintro (rfl|h)
      · exact le_refl _
      · exact h.le
  simp only [pre,hd,Finset.prod_insert (by simp : j.castSucc ∉ Finset.univ.filter (fun v => v < j.castSucc)),mul_comm]

lemma pre_tiny (f v p : Fin 8 → ℂ) (hp0 : p 0 = 1)
    (hf : ∀ j, ‖f j‖ ≤ 4) (hpn : ∀ j, ‖p j‖ ≤ 4)
    (he1 : ∀ j, ‖f j - v j‖ ≤ 1/10^243)
    (he2 : ∀ j : Fin 7, ‖p j.succ - p j.castSucc * v j.castSucc‖ ≤ 1/10^243) :
    ∀ k, ‖pre f k - p k‖ ≤ (1:ℝ)/10^237 := by
  have hh : ∀ k, ‖pre f k - p k‖ ≤ ((5:ℝ)^k.val-1)*2/10^243 := by
    intro k
    induction k using Fin.induction with
    | zero => simp [pre,hp0]
    | succ j ih =>
      rw [pre_succ_simple]
      have hnear := he1 j.castSucc
      have hnext := he2 j
      have h1 := mul_le_mul ih (hf j.castSucc) (norm_nonneg _) (le_trans (norm_nonneg _) ih)
      have h2 := mul_le_mul (hpn j.castSucc) hnear (norm_nonneg _) (by norm_num)
      have e : pre f j.castSucc * f j.castSucc - p j.succ =
          (pre f j.castSucc-p j.castSucc)*f j.castSucc+p j.castSucc*(f j.castSucc-v j.castSucc)
            - (p j.succ-p j.castSucc*v j.castSucc) := by ring
      rw [e]
      refine (norm_sub_le ..).trans ?_
      have ht := norm_add_le ((pre f j.castSucc - p j.castSucc) * f j.castSucc) (p j.castSucc*(f j.castSucc-v j.castSucc))
      rw [norm_mul,norm_mul] at ht
      have hadd := add_le_add (ht.trans (add_le_add h1 h2)) hnext
      refine hadd.trans ?_
      simp only [Fin.val_succ,Fin.val_castSucc, pow_succ (5:ℝ) j.val]
      have hh0 : (1:ℝ) ≤ 5^j.val := one_le_pow₀ (by norm_num)
      nlinarith
  intro k
  refine (hh k).trans ?_
  have hk : k.val ≤ 7 := by omega
  have hh2 : (5:ℝ)^k.val ≤ 5^7 := pow_le_pow_right₀ (by norm_num) hk
  norm_num at hh2 ⊢;linarith


/-- Evaluate the rounding error with general data tables (so no concrete entries need to unfold). -/
lemma torus_round_error
    (U : Fin 4 → Fin 8 → IP) (A C : Fin 3 → IP) (F P : Fin 3 → Fin 4 → Fin 8 → IP)
    (a : Fin 3 → ℂ) (u : Fin 4 → Fin 8 → ℂ)
    (hF : ∀ r l j, F r l j = ipSub ipOne (ipMul (A r) (ipConj (U l j))))
    (hP0 : ∀ r l, P r l 0 = ipOne)
    (hPS : ∀ r l (j : Fin 7), P r l j.succ = ipMul (P r l j.castSucc) (F r l j.castSucc))
    (hAu : ∀ r, ‖a r-cvt (A r)‖ ≤ (1:ℝ)/10^245)
    (hUu : ∀ l j, ‖u l j-cvt (U l j)‖ ≤ (1:ℝ)/10^245)
    (hu : ∀ l j, ‖u l j‖=1)
    (hA : ∀ r, ‖cvt (A r)‖ ≤ 3) (hC : ∀ r, ‖cvt (C r)‖ ≤ (10:ℝ)^9)
    (hF' : ∀ r l j, ‖cvt (F r l j)‖ ≤ 2) (hP : ∀ r l j, ‖cvt (P r l j)‖ ≤ 3) (x : Ix) :
    let term r := ipMul (C r) (ipMul (ipMul (ipMul (P r 0 (x 0)) (P r 1 (x 1))) (P r 2 (x 2))) (P r 3 (x 3)))
    ‖site (fun r => cvt (C r)) a u x - cvt (ipAdd (ipAdd (term 0) (term 1)) (term 2))‖ ≤ (1:ℝ)/10^212 := by
  let f r l j := 1 - a r / u l j
  have hsc : (scale:ℝ) = (10:ℝ)^250 := by norm_cast
  have dt (r l j) : ‖f r l j - cvt (F r l j)‖ ≤ 1/10^243 := by
    rw [hF,cvt_sub,cvt_one]
    have ht := approx_fact _ _ _ _ (hu l j) (hAu r) (hUu l j) (hA r)
    have hr := mulBound (A r) (ipConj (U l j))
    rw [cvt_conj,hsc] at hr
    have hq : ‖(1 - cvt (A r) * conj (cvt (U l j))) -
        (1 - cvt (ipMul (A r) (ipConj (U l j))))‖ ≤ 2/(10:ℝ)^250 := by
      simp only [sub_sub_sub_cancel_left, norm_sub_rev _ (cvt (A r) * conj (cvt (U l j)))]
      exact hr
    have hh := (norm_sub_le_norm_sub_add_norm_sub (f r l j)
      (1-cvt (A r)*conj (cvt (U l j))) (1-cvt (ipMul (A r) (ipConj (U l j))))).trans (add_le_add ht hq)
    exact hh.trans (by norm_num)
  have hf (r l j) : ‖f r l j‖ ≤ 4 := by
    have h0 := norm_sub_norm_le (f r l j) (cvt (F r l j))
    linarith [dt r l j, hF' r l j]
  have prefC (r l k) : ‖pre (f r l) k - cvt (P r l k)‖ ≤ (1:ℝ)/10^237 := by
    apply pre_tiny (f r l) (fun j => cvt (F r l j))
    · simp [hP0]
    · exact hf r l
    · intro j; linarith [hP r l j]
    · exact dt r l
    · intro j
      rw [hPS, norm_sub_rev]
      exact (mulBound _ _).trans (by rw [hsc]; norm_num)
  let term (r : Fin 3) := ipMul (C r) (ipMul (ipMul (ipMul (P r 0 (x 0)) (P r 1 (x 1))) (P r 2 (x 2))) (P r 3 (x 3)))
  have termC (r : Fin 3) : ‖cvt (C r) * (∏ l, pre (f r l) (x l)) - cvt (term r)‖ ≤ (1:ℝ)/10^224 := by
    let z (l : Fin 4) := pre (f r l) (x l)
    let b (l : Fin 4) := P r l (x l)
    have bE (l : Fin 4) := prefC r l (x l)
    have bn (l : Fin 4) := hP r l (x l)
    have zn (l : Fin 4) : ‖z l‖ ≤ 4 := by
      have h0 := norm_sub_norm_le (z l) (cvt (b l))
      have hev : ‖z l-cvt (b l)‖ ≤ (1:ℝ)/10^237 := bE l
      have hbn : ‖cvt (b l)‖ ≤ 3 := bn l
      linarith
    have hh1 := fixedMulError (z 0) (z 1) (b 0) (b 1) ((1:ℝ)/10^237) _ 3 4 (bE 0) (bE 1) (bn 0) (zn 1)
    rw [hsc] at hh1
    have hn01 := (norm_sub_le_norm_sub_add_norm_sub (cvt (ipMul (b 0) (b 1))) (cvt (b 0)*cvt (b 1)) 0)
    have mb := mulBound (b 0) (b 1)
    rw [hsc] at mb
    have n01 : ‖cvt (ipMul (b 0) (b 1))‖ ≤ 10 := by
      rw [sub_zero,sub_zero,norm_sub_rev _ (cvt (b 0)*cvt (b 1)),norm_mul] at hn01
      linarith [mul_le_mul (bn 0) (bn 1) (norm_nonneg _) (by norm_num)]
    have hh2 := fixedMulError (z 0*z 1) (z 2) (ipMul (b 0) (b 1)) (b 2) _ _ 10 4 hh1 (bE 2) n01 (zn 2)
    rw [hsc] at hh2
    have hn02 := (norm_sub_le_norm_sub_add_norm_sub (cvt (ipMul (ipMul (b 0) (b 1)) (b 2))) (cvt (ipMul (b 0) (b 1))*cvt (b 2)) 0)
    have mb' := mulBound (ipMul (b 0) (b 1)) (b 2)
    rw [hsc] at mb'
    have n02 : ‖cvt (ipMul (ipMul (b 0) (b 1)) (b 2))‖ ≤ 31 := by
      rw [sub_zero,sub_zero,norm_sub_rev _ (cvt (ipMul (b 0) (b 1))*cvt (b 2)),norm_mul] at hn02
      linarith [mul_le_mul n01 (bn 2) (norm_nonneg _) (by norm_num)]
    have hh3 := fixedMulError (z 0*z 1*z 2) (z 3) _ (b 3) _ _ 31 4 hh2 (bE 3) n02 (zn 3)
    rw [hsc] at hh3
    have hh4 := fixedMulError (cvt (C r)) (z 0*z 1*z 2*z 3) (C r) _ 0 _ (10^9) ((4*4)*(4*4)) (by simp) hh3 (hC r)
      (by grw [norm_mul,norm_mul,norm_mul,zn 0,zn 1,zn 2,zn 3];norm_num)
    rw [hsc] at hh4
    change ‖cvt (C r) * (∏ l, z l) - cvt (term r)‖ ≤ _
    rw [show (∏ l, z l) = z 0 * z 1 * z 2 * z 3 by simp [Fin.prod_univ_succ,mul_assoc]]
    exact hh4.trans (by norm_num)
  change ‖(∑ r : Fin 3, cvt (C r)* ∏ l, pre (f r l) (x l)) - cvt (ipAdd (ipAdd (term 0) (term 1)) (term 2))‖ ≤ _
  simp only [cvt_add]
  have H : cvt (term 0) + cvt (term 1) + cvt (term 2) = ∑ r, cvt (term r) := by simp [Fin.sum_univ_succ, add_assoc]
  rw [H,←Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun r _ => termC r)).trans ?_)
  norm_num
end Torus97
