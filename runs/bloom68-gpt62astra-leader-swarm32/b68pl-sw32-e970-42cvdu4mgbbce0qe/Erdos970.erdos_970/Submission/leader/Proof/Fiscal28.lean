import Submission.Proof.Ledger28

/-! # Arithmetic and fiscal bounds at small host period -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset Filter
open scoped Classical
namespace Erdos970.Ledger28

lemma factors (z : Row) : arm1 z*arm2 z = z 0 * ws z := by unfold arm1 arm2 ws;ring

/-- Upper and lower dyad volumes have the correct `g`-price. In particular the
small-period main-error scale is `Y/ws`, *not* `Y/(ws*g)`. -/
theorem volumes {L R : ℕ} {z : Row} (hg : 0<z 0) {i j : ℕ}
    (hi : i∈levels L R (arm1 z)) (hj : j∈levels L R (arm2 z)) :
    L^2 ≤ 4*z 0 * ws z *2^i*2^j ∧ ws z*2^i*2^j ≤ R^2 := by
  have A := (mem_filter.mp hi).2;have B := (mem_filter.mp hj).2
  have he : arm1 z * 2^i * (arm2 z*2^j)=z 0 * (ws z*2^i*2^j) := by unfold arm1 arm2 ws;ring
  have lo := Nat.mul_le_mul A.2 B.2
  have hu := Nat.mul_le_mul A.1 B.1
  constructor
  · rw [pow_succ,pow_succ] at lo
    calc _ ≤ arm1 z * (2^i*2) * (arm2 z*(2^j*2)) := by simpa [sq] using lo
         _ = 4*(arm1 z*2^i*(arm2 z*2^j)) := by ring
         _ = _ := by rw [he];ring
  · rw [he,←sq] at hu;exact (Nat.le_mul_of_pos_left _ hg).trans hu

/-- Short-AP theorem needs only a polylogarithmic height `K` after clipping. This
is the actual numerical cutoff implied by the two active dyads. -/
theorem clipped_k {z : Row} {L R i j : ℕ} (hg : 0<z 0)
    (hi : i∈levels L R (arm1 z)) (hj : j∈levels L R (arm2 z))
    {Y J G : ℝ} (v w s : ℕ) {A : ℤ} (hws : ws z=w*s)
    (hY : Y≤(L:ℝ)^2*J) (hJ : 0≤J) (hG : 0≤G)
    (height : (|A|:ℝ)+(v:ℝ)*Y ≤ v*Y*G) :
    (|A|:ℝ)+(v:ℝ)*Y ≤ ((s:ℝ) * 2^i * 2^j) * (4*z 0*(v*w:ℕ)*J*G) := by
  have lo := (volumes hg hi hj).1
  rw [hws] at lo; have lo' : (L:ℝ)^2 ≤ 4*z 0 * (w*s) * 2^i * 2^j := by exact_mod_cast lo
  push_cast
  calc _ ≤ v* Y * G := height
       _ ≤ (v:ℝ)*(4*z 0 * (w*s) * 2^i * 2^j * J) * G := by
            gcongr;exact hY.trans (mul_le_mul_of_nonneg_right lo' hJ)
       _ = _ := by ring
  
/-- Normalize the full clipped-AP estimate, including its additive floor errors
and the reciprocal model term. This permits choosing the AP shortening *after*
the outer binary power/frozen budgets are fixed. -/
theorem short_box {M N K Y WS Q D d α β α₁ β₁ : ℝ}
    (hm : 0 < M) (hn:0≤N) (_hk : 0≤K) (hy:0≤Y) (hw:0<WS) (hq:1≤Q) (hD : 0<D)
    (hd : 0≤d) (hα : α≤d) (hα₁ : α₁ ≤ d)
    (hβq : β ≤ d*M/(Q*D)) (hβ₁ : β₁≤d*M)
    (price : K*(M*N*WS) ≤ D*Y) (hK : 1≤K) {M' : ℝ} (hM' : M ≤ M') (hb : M'≤2*M) :
    (2*α*Y*(1+Real.log K)/WS+2*K*β*N) + Y/WS*((α₁*(M'-M)+β₁)/M) ≤
      d*Y/WS*(6+2*Real.log K) := by
  have hlog : 0≤Real.log K := Real.log_nonneg hK
  have qpos : 0<Q := by linarith
  have hq' : d*M/(Q*D) ≤ d*M/D := div_le_div_of_nonneg_left (mul_nonneg hd hm.le) hD (le_mul_of_one_le_left hD.le hq)
  have bb : K*β*N ≤ d*Y/WS := by
    rw [le_div_iff₀ hw]
    have Dβ := (le_div_iff₀ hD).mp (hβq.trans hq')
    have P : K*(β*D)*N*WS ≤ d*(D*Y) := by
      calc _ ≤ K*(d*M)*N*WS := by gcongr
           _ = d*(K*(M*N*WS)) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left price hd
    apply (le_of_mul_le_mul_right (a:=D) _ hD);nlinarith only [P]
  have R : (α₁*(M'-M)+β₁)/M ≤2*d := by
    rw [div_le_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_right hα₁ (sub_nonneg.mpr hM'),mul_le_mul_of_nonneg_left hb hd]
  have U := mul_le_mul_of_nonneg_left R (div_nonneg hy hw.le)
  have V := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα hy) (show 0≤(1+Real.log K)/WS by positivity)
  simp only [div_eq_mul_inv] at *;linarith only [U,V,bb]

private lemma logpow_budget (d e : ℝ) (n : ℕ) (hd : 0 < d) (he : 0 < e) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C*(1+Real.log L)^n ≤ e*L^d := by
  have h := (isLittleO_log_rpow_rpow_atTop (s:=d) (n:ℝ) hd).const_mul_left (|C| *2^n)
  filter_upwards [h.bound he, eventually_ge_atTop (Real.exp 1)] with L hL hL'
  have h1 := Real.exp_pos 1;have hP : 0<L := h1.trans_le hL'
  have hlog : 1≤Real.log L := (Real.le_log_iff_exp_le hP).mpr hL'
  simp only [Real.rpow_natCast,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hP _),abs_abs,
    abs_of_nonneg (show 0≤(2:ℝ)^n by positivity),abs_of_nonneg (pow_nonneg (by linarith only [hlog]:0≤Real.log L) _)] at hL
  calc _ ≤ |C| *(2*Real.log L)^n := by gcongr
                                       · exact le_abs_self _
                                       · linarith only [hlog]
       _ = _ := by rw [mul_pow];ring
       _ ≤ _ := hL

/-- The complete small-period summation consumes an arbitrary small fixed power
saving; the number of cofactors, and the values of the long tags, incur no `L^c`
loss. `L=log Y`, `Rlo`/`Rhi` are the actual lower and upper boundary cutoffs. -/
theorem small_eventually (T A : ℕ) (δ d c e : ℝ) (hδ : 0<δ) (hd : 0<d) (hc : 0≤c) (he:0<e) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1<Y → ∀ K L R : ℕ, 0<K → (K:ℝ) ≤ X^T → R≤L*K →
      ∀ P : Finset ℕ, (∀ p∈P, p.Prime ∧ Y^δ≤(p:ℝ) ∧ (p:ℝ) ≤ Y) →
      ∀ S : Finset Row, (∀ z∈S, ∀ k,z k∈allowed K P k) → ∀ Z : Row→Finset (ℕ×ℕ),
      (∀ z∈S, Z z ⊆ levels L R (arm1 z) ×ˢ levels L R (arm2 z)) →
      ∀ F : Row→ℕ×ℕ→ℝ, (∀ z∈S, ∀ i∈Z z,
        |F z i| ≤ (Y*c*(1+Real.log X)^A/X^d)*price z) →
      |∑ z∈S,∑ i∈Z z,F z i| ≤ e*Y := by
  let C := (3+(T:ℝ)/Real.log 2)^4 * (1+(T:ℝ))^6*(1+2/δ)^2
  filter_upwards [logpow_budget d e (A+10) hd he (C*c),eventually_ge_atTop (1:ℝ)] with X hx hx1
  intro Y hY K L R hK hKx hR P hP S hS Z hZ F hF
  have hz := Real.log_nonneg hx1
  have h2 : 0<Real.log 2 := by positivity
  have Kp : (0:ℝ)<K := Nat.cast_pos.mpr hK
  let b := Nat.log 2 K+1
  have hb : R ≤ L*2^b := hR.trans (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (b:=2) (by norm_num) K).le)
  have hp0 (p:ℕ) (h:p∈P) : 0<p := (hP p h).1.pos
  have U := frozen_sum hK hb P hp0 (power_tags hY hδ P hP) (U:=Y*c*(1+Real.log X)^A/X^d) (by positivity) S hS Z hZ F hF
  have hLK : Real.log (K:ℝ) ≤ T*Real.log X := by rw [←Real.log_pow];exact Real.log_le_log Kp hKx
  have hh : (Nat.log 2 K:ℝ)*Real.log 2 ≤ Real.log K := by
    rw [←Real.log_pow];apply Real.log_le_log (by positivity);exact_mod_cast Nat.pow_log_le_self 2 hK.ne'
  have bcap : (b:ℝ)+2 ≤ (3+(T:ℝ)/Real.log 2)*(1+Real.log X) := by
    dsimp only [b];push_cast;have h := hh.trans hLK
    have hh' := (le_div_iff₀ h2).mpr h
    have h3 : (0:ℝ)≤T/Real.log 2 := by positivity
    simp only [div_eq_mul_inv] at hh' h3 ⊢;linarith only [hh',h3,hz]
  have Kcap : 1+Real.log K ≤ (1+(T:ℝ))*(1+Real.log X) := by linarith only [hLK,hz,Nat.cast_nonneg (α:=ℝ) T]
  have Kcap' : 1+Real.log K/Real.log 2 ≤ (3+(T:ℝ)/Real.log 2)*(1+Real.log X) := by
    have h := div_le_div_of_nonneg_right hLK h2.le
    have h3 : (0:ℝ)≤T/Real.log 2 := by positivity
    simp only [div_eq_mul_inv] at h h3 ⊢;linarith only [h,h3,hz]
  apply U.trans
  have nonneg : 0≤Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  calc _ ≤ Y*c*(1+Real.log X)^A/X^d*((3+(T:ℝ)/Real.log 2)*(1+Real.log X))^2*
            ((1+(T:ℝ))*(1+Real.log X))^6*((3+(T:ℝ)/Real.log 2)*(1+Real.log X))^2*(1+2/δ)^2 := by gcongr
       _ = Y*((C*c*(1+Real.log X)^(A+10))/X^d) := by dsimp [C];rw [pow_add];ring
       _ ≤ _ := by rw [mul_comm e];gcongr;exact (div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr hx

end Erdos970.Ledger28
