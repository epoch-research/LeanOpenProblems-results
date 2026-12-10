import Submission.Pencil
import Submission.AugKernel
import Submission.NormalDet
import Submission.Stability

/-! # Realizing rational subspace lattices at a binary scale -/

namespace Erdos1Aux
open Matrix Finset Filter
open scoped Matrix Topology

private lemma clearDen {I J:Type*} [Fintype I] [Fintype J] (T:Matrix I J ℚ) :
    ∃ (g:ℕ) (A:Matrix I J ℤ), 0<g ∧ ∀ i j, (A i j:ℚ)=g * T i j := by
  classical
  let D (p : I×J) := (T p.1 p.2).den
  let g := ∏ p, D p
  have hg : 0 < g := prod_pos fun p _ => (T p.1 p.2).den_pos
  have he (i : I) (j : J) : ∃ m : ℤ, (m:ℚ) = (g:ℚ)*T i j := by
    obtain ⟨l,hl⟩ := dvd_prod_of_mem D (mem_univ (i,j))
    refine ⟨l * (T i j).num, ?_⟩
    change g = (T i j).den * l at hl
    simp only [hl, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num]
    ring
  choose A hA using he
  exact ⟨g,A,hg,hA⟩

private lemma aug_smul_det {d : ℕ} {R:Type*} [CommRing R] (s:R) (u:Fin (d+1)→R)
    (T:Matrix (Fin (d+1)) (Fin d) R) :
    (augment u (s • T)).det = s^d * (augment u T).det := by
  have m : augment u (s • T) = (s • augment u T).updateCol 0 u := by
    ext i j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [m, Matrix.det_updateCol_smul_left]
  have hj : (augment u T).updateCol 0 u = augment u T := by
    ext i j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
  simp [hj]

/-- With a matrix of common column sum, an injective separated image of the zero-sum
lattice gives separated integer linear forms of height asymptotically `det(Q)/λ`. -/
theorem alphabetFromMatrix' {d:ℕ} (Q:Matrix (Fin (d+1)) (Fin (d+1)) ℚ) (lam:ℚ) (ε:ℝ)
    (hdet:0<Q.det) (hbound:(Q.det:ℝ)<ε*(lam:ℝ)) (hlam:0<lam)
    (hcol:∀j,∑i,Q i j=lam)
    (hadm:∀z:Fin (d+1)→ℤ,(∑i,z i)=0→(∀i,|(Q *ᵥ fun k=>(z k:ℚ)) i|<1)→z=0) :
    ∃ (k:ℕ)(a:Fin (d+1)→ℤ),0<k ∧ (∀ i,|(a i:ℝ)|≤ε*(2:ℝ)^(d*k)) ∧
    (∀ z:Fin (d+1)→ℤ,(∀i,|z i|<(2:ℤ)^k)→(∑i,a i*z i)=0→z=0) := by
  classical
  let T : Matrix (Fin (d+1)) (Fin d) ℚ := of fun i j => Q i j.succ - Q i 0
  let L : Matrix (Fin d) (Fin (d+1)) ℚ := (Q⁻¹).submatrix Fin.succ id
  have hL : L*T=1 := by
    ext i j
    have h := Q.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet.ne')
    have h1 := congrArg (fun Y:Matrix (Fin (d+1)) (Fin (d+1)) ℚ => Y i.succ j.succ) h
    have h0 := congrArg (fun Y:Matrix (Fin (d+1)) (Fin (d+1)) ℚ => Y i.succ 0) h
    simp only [mul_apply, one_apply, Fin.succ_inj, Fin.succ_ne_zero, if_false] at h1 h0
    simp [L,T, mul_apply,mul_sub,sum_sub_distrib,h1,h0,one_apply]
  have hT (z:Fin d→ℤ) (hz:∀i,|(T *ᵥ fun j=>(z j:ℚ)) i|<1) : z=0 := by
    let u : Fin (d+1) → ℤ := Fin.cons (-(∑j,z j)) z
    have hu : (∑i,u i)=0 := by simp [u,Fin.sum_univ_succ]
    have hc (i) : (Q *ᵥ fun j=>(u j:ℚ)) i = (T *ᵥ fun j=>(z j:ℚ)) i := by
      simp [T,u,mulVec,dotProduct,Fin.sum_univ_succ,sub_mul,sum_sub_distrib,mul_sum]
      ring
    have hu0 := hadm u hu (fun i=>by rw [hc]; exact hz i)
    funext j; simpa [u] using congrFun hu0 j.succ
  obtain ⟨g,A,hg,hA⟩ := clearDen T
  obtain ⟨w,E,hprim⟩ := primitivePencil A
  let eQ : Matrix (Fin (d+1)) (Fin d) ℚ := E.map (Int.cast:ℤ→ℚ)
  obtain ⟨c,hc,hstab⟩ := noSmallStable T L eQ hL hT
  obtain ⟨H,hH⟩ : ∃ H : ℕ, c≤ (H:ℚ) := exists_nat_ge c
  let e (i:Fin (d+1)) : Fin (d+1)→ℚ := Pi.single i 1
  have hdetT (i) : (augment (e i) T).det = Q.det/lam := by
    apply (eq_div_iff hlam.ne').mpr
    simpa [e] using det_normalized Q (augment (e i) T) lam hcol (by simp [T])
  obtain ⟨ep,he1,he2⟩ := exists_rat_btwn ((div_lt_iff₀ (show (0:ℝ)<lam by exact_mod_cast hlam)).mpr hbound)
  have he1' : Q.det/lam < ep := by exact_mod_cast he1
  let X (i:Fin (d+1)) (t:Fin (H+g+1)) (s:ℚ) :=
    augment (e i) (T + s • ((t.val:ℚ) • T + eQ))
  have hopen (i t) : Continuous (fun y:ℚ => |(X i t y).det|) := by
    apply Continuous.abs
    apply Continuous.matrix_det
    apply continuous_pi; intro a; apply continuous_pi; intro b
    refine Fin.cases ?_ (fun j => ?_) b
    · simp [X]; fun_prop
    · simp [X]; fun_prop
  have hev : ∀ᶠ k : ℕ in atTop, ∀ i t, |(X i t ((1/2)^k)).det| < ep := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro t
    have h0 : Tendsto (fun k:ℕ=>(1/2:ℚ)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h := (hopen i t).continuousAt.tendsto.comp h0
    apply (tendsto_order.mp h).2
    simpa [X,hdetT,abs_of_pos (div_pos hdet hlam)] using he1'
  obtain ⟨k,hk,hs⟩ := ((eventually_gt_atTop (0:ℕ)).and hev).exists
  let B := 2^k
  let u := (B+H)/g + 1
  let p := g*u
  have hp : B+H ≤ p := by
    have hh := Nat.div_add_mod (B+H) g; have ht := Nat.mod_lt (B+H) hg
    dsimp [p,u]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hpc : p ≤ B+H+g := by
    have hh := Nat.div_add_mod (B+H) g; dsimp [p,u]; rw [Nat.mul_add,Nat.mul_one]; omega
  let t : Fin (H+g+1) := ⟨p-B,by omega⟩
  have hbp : B+t.val=p := by simp only [t]; omega
  let U : Matrix (Fin (d+1)) (Fin d) ℤ := (u:ℤ) • A + E
  have hUint i j : (U i j : ℚ) = (p:ℚ)*T i j + eQ i j := by
    simp [U,p,eQ,hA,mul_comm,mul_assoc,mul_left_comm]
  let a i := (augment (Pi.single i 1) U).det
  refine ⟨k,a,hk,?_,?_⟩
  · intro i
    let x := (1/2:ℚ)^k
    have hBx : (B:ℚ)*x=1 := by simp [B,x]
    have hUm : ((augment (Pi.single i 1) U).map (Int.cast:ℤ→ℚ)) =
        augment (e i) ((B:ℚ) • (T + x • ((t.val:ℚ) • T + eQ))) := by
      ext y j; refine Fin.cases ?_ (fun j=>?_) j
      · simp [e,Pi.single_apply]
      · have hb : (B:ℚ) + (t.val:ℚ) = p := by exact_mod_cast hbp
        simp only [Matrix.map_apply,augment_succ,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,hUint,← hb]
        rw [mul_add, ← mul_assoc,hBx]; ring
    have hAq : (a i : ℚ) = (B:ℚ)^d * (X i t x).det := by
      change (((augment (Pi.single i 1) U).det : ℤ) : ℚ) = _
      rw [Int.cast_det, hUm, aug_smul_det]
    have hBpos : 0<(B:ℚ) := by dsimp [B]; positivity
    have hmax : |(a i : ℚ)| ≤ ep * (B:ℚ)^d := by
      rw [hAq,abs_mul,abs_of_nonneg (pow_nonneg hBpos.le d),mul_comm ep]
      exact mul_le_mul_of_nonneg_left (hs i t).le (pow_nonneg hBpos.le d)
    have hm : |(a i : ℝ)| ≤ (ep:ℝ)*(B:ℝ)^d := by exact_mod_cast hmax
    refine hm.trans ?_
    rw [Nat.mul_comm d k, pow_mul]; simpa [B] using mul_le_mul_of_nonneg_right he2.le (by positivity : 0 ≤ (B:ℝ)^d)
  · intro z hz he
    obtain ⟨v,hv⟩ := kernel_of_zero_aug U w z (hprim u) he
    have hcut : (B:ℚ) + c ≤ (p:ℚ) := by
      have : (B:ℚ)+H ≤ p := by exact_mod_cast hp
      linarith
    have hv0 := hstab p B hcut (by dsimp [B]; positivity) v (fun i=>by
      have heq : (((p:ℚ) • T + eQ) *ᵥ (fun j=>(v j:ℚ))) i = (z i : ℚ) := by
        rw [hv]; simp [mulVec,dotProduct,hUint]
      rw [heq]; exact_mod_cast hz i)
    rw [hv,hv0]; simp

end Erdos1Aux
