import Submission.EDyadic

/-! # Joint choice of numerical parameters -/

namespace E138
open Finset Filter _root_.E138.Dyadic

theorem dyadic_param_bounds (C : ℕ) : ∃ U : ℕ, ∀ t : ℕ, 1 ≤ t →
    let m := 2^t; let k := 4^t; let B := 2^(C*m);
    sigBound B m k * (quadBound B m k+1) ≤ 2^(U*m*(t+1)) ∧
    quadBound B m k+1 ≤ 2^(U*m) := by
  refine ⟨12*C+830,?_⟩
  intro t ht
  let m := 2^t; let k := 4^t; let B := 2^(C*m)
  change sigBound B m k * (quadBound B m k+1) ≤ 2^((12*C+830)*m*(t+1)) ∧
      quadBound B m k+1 ≤ 2^((12*C+830)*m)
  have hm : 1 ≤ m := Nat.one_le_two_pow
  have hm' : t+1 ≤ m := Nat.lt_two_pow_self
  have H (n : ℕ) : 2^n+1 ≤ (2:ℕ)^(n+1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
  have hB : B+1 ≤ 2^((C+1)*m) := (H _).trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hk : k+1 ≤ 2^(2*(t+1)) := by
    dsimp [k]; rw [show (4:ℕ)=2^2 by decide,←pow_mul]
    exact (H _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hq : quadBound B m k ≤ 2^(t+1 + (2*(t+1))*4 + ((C+1)*m)*4) := by
    simpa only [quadBound,pow_add,pow_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul (H t) (Nat.pow_le_pow_left hk 4)) (Nat.pow_le_pow_left hB 4)
  have hq' : quadBound B m k+1 ≤ 2^((4*C+14)*m) := by
    apply (Nat.add_le_add_right hq 1).trans ((H _).trans ?_)
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hs : sigBound B m k ≤ 2^(((C+1)*m)*8 + 2*(t+1)*(200*(m+1))) := by
    simpa only [sigBound,pow_add,pow_mul] using
      Nat.mul_le_mul (Nat.pow_le_pow_left hB 8) (Nat.pow_le_pow_left hk (200*(m+1)))
  constructor
  · apply (Nat.mul_le_mul hs hq').trans
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have h1 := Nat.mul_le_mul_right (400*(t+1)) hm
    nlinarith [Nat.zero_le (C*m*t), Nat.zero_le (m*t)]
  · exact hq'.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))

theorem eventual_poly_lt_pow_nat (A n : ℕ) : ∀ᶠ t : ℕ in atTop, A * (t+1)^n < 2^t := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt n (r := (2:ℝ)) (by norm_num)).eventually_lt_const
      (show (0:ℝ) < 1 / ((A+1:ℕ):ℝ) / (2:ℝ)^n by positivity)
  filter_upwards [h, eventually_ge_atTop (1:ℕ)] with t ht ht1
  have ht' : (t:ℝ)^n * (((A+1:ℕ):ℝ) * 2^n) < 2^t := by
    have hD : (0:ℝ) < 2^t := by positivity
    have hK : (0:ℝ) < ((A+1:ℕ):ℝ) * 2^n := by positivity
    rw [div_div] at ht
    have := (div_lt_div_iff₀ hD hK).mp ht
    simpa using this
  have hnat : t^n * ((A+1) * 2^n) < 2^t := by exact_mod_cast ht'
  calc
    A * (t+1)^n ≤ (A+1) * (2*t)^n := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) n)
    _ = t^n * ((A+1) * 2^n) := by rw [mul_pow]; ac_rfl
    _ < 2^t := hnat

theorem badCost {S R k P m j u H K b : ℕ} (_hm0 : 0 < m) (hb0 : 0 < b) (hj0 : 0 < j)
    (hS : S ≤ 2^(u*m*b)) (hR : R ≤ 2^(3*b)) (hk : k ≤ 2^(2*b))
    (hP : 2^(K*b) ≤ P) (hm : m ≤ H*j) (hK : u*H+6 ≤ K) : S*k^j*R^j<P^j := by
  have e₁ : u*m*b ≤ u*(H*j)*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
  have e₂ : (u*H+6)*(b*j) ≤ K*(b*j) := Nat.mul_le_mul_right _ hK
  have bp : 0 < b*j := Nat.mul_pos hb0 hj0
  have e : u*m*b+(2*b)*j+(3*b)*j < (K*b)*j := by nlinarith only [e₁,e₂,bp]
  calc S*k^j*R^j ≤ 2^(u*m*b)*(2^(2*b))^j*(2^(3*b))^j := by gcongr
       _ = 2^(u*m*b+(2*b)*j+(3*b)*j) := by simp only [← pow_mul, ← pow_add]
       _ < 2^((K*b)*j) := Nat.pow_lt_pow_right (by decide) e
       _ = (2^(K*b))^j := pow_mul ..
       _ ≤ P^j := Nat.pow_le_pow_left hP _

/-- Numerical budgets for simultaneously avoiding all the undesirable events. -/
structure Params (B m k J₂ : ℕ) (J₃ : ℕ → ℕ) where
  q₂ : ℕ
  q₃ : ℕ
  pmax : ℕ
  pool : Finset ℕ
  T : ℕ
  H : ℕ
  r₂ : ℕ
  r₃ : ℕ
  q2large : 2 ≤ q₂
  q3large : 2 ≤ q₃
  hpool : ∀ p ∈ pool, p.Prime ∧ k < p ∧ p ≤ pmax
  hpool_pos : 0 < pool.card
  hT : 3 ≤ T
  hH : 3 ≤ H
  hTk : T ≤ k
  hHk : H ≤ k
  hRT : 0 < r₂
  hRH : 0 < r₃
  hRTk : 2*J₂*r₂ ≤ k
  hRHk : 2*(J₃ q₂)*r₃ ≤ k
  primeBudget : let j := k/(10*H)+1; sigBound B m k * (k^j*(Nat.log 2 (quadBound B m k))^j) < pool.card^j
  fairBudget : 2*(sigBound B m k : ℝ)*Real.exp (-(k:ℝ)/(32*(T:ℝ))) < 1
  localMed : 4*((k+1)*(pmax+1)^3:ℕ)*(2:ℝ)^(-((T/2 : ℕ):ℝ)/(4*q₂)) ≤ 1/2
  localBig : 2*((k+1)*((quadBound B m k+1)*((4*quadBound B m k+1)*(quadBound B m k+1))):ℕ)*(2:ℝ)^(-((H/2 : ℕ):ℝ)/q₃) ≤ 1/2
  globMed : (B^m)^2 * 2^(2*k) < q₂^r₂
  globBig : (B^m)^2 * 2^(2*k) < q₃^r₃

theorem absorb_small_coef {V U σ m : ℕ} (hm : 0 < m) (hV : V ≤ 2^(U*m)) :
    2^σ * V ≤ 2^((U+σ)*m) := by
  calc _ ≤ 2^σ * 2^(U*m) := Nat.mul_le_mul_left _ hV
       _ = 2^(σ + U*m) := by rw [pow_add]
       _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.mul_le_mul_left σ (show 1 ≤ m from hm)])

/-- Convert a negative real exponent into the desired local-event bound. -/
theorem local_rpow {V n L b : ℕ} (hV : V ≤ 2^n) (hb : 0<b) (hL : b*(n+1) ≤ L) :
    (V : ℝ)*(2:ℝ)^(-(L:ℝ)/(b:ℝ)) ≤ 1/2 := by
  have h : ((n+1 : ℕ):ℝ) ≤ (L:ℝ)/b := (le_div_iff₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast (Nat.mul_comm (n+1) b ▸ hL))
  rw [neg_div, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num), one_mul]
  calc
    (V:ℝ)*2 ≤ 2^n*2 := by exact mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by norm_num)
    _ = 2^((n+1 : ℕ):ℝ) := by rw [Real.rpow_natCast, pow_succ]
    _ ≤ (2:ℝ)^((L:ℝ)/b) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem k_shape (t : ℕ) : 4^t = 2^t * 2^t := by rw [← Nat.mul_pow]

/-- Splitting the local template bounds at half the tested length. -/
theorem med_cost {V U m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hV : V ≤ 2^(U*m)) :
    4*(V:ℝ)*(2:ℝ)^(-(((32*q*(U+5)*m)/2 : ℕ) : ℝ) /(4*q)) ≤ 1/2 := by
  have h : (4:ℕ)*V ≤ 2^((U+2)*m) := absorb_small_coef (σ:=2) hm hV
  have h' : 4*q*((U+2)*m+1) ≤ 32*q*(U+5)*m/2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    nlinarith only [Nat.mul_le_mul_left q (show 1 ≤ m from hm), Nat.zero_le (q*U*m)]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using local_rpow h (show 0 < 4*q by positivity) h'

theorem big_cost {V U m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hV : V ≤ 2^(U*m)) :
    2*(V:ℝ)*(2:ℝ)^(-(((32*q*(U+5)*m)/2 : ℕ) : ℝ) /q) ≤ 1/2 := by
  have h : (2:ℕ)*V ≤ 2^((U+1)*m) := dbl_bound hm hV
  have h' : q*((U+1)*m+1) ≤ 32*q*(U+5)*m/2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    nlinarith only [Nat.mul_le_mul_left q (show 1 ≤ m from hm), Nat.zero_le (q*U*m)]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using local_rpow h hq h'

private theorem hfair {S U M t m k : ℕ}
    (hcomp : S ≤ 2^(U*m*(t+1))) (hmk : k=m*m)
    (hpow : 64*M*(U+1)*(t+1)^2 ≤ m) (hM : 0 < M) :
    2*(S:ℝ)*Real.exp (-(k:ℝ)/(32*(M*(t+1):ℕ))) < 1 := by
  have hm : 1 ≤ m := by
    have hpos : 0 < 64*M*(U+1)*(t+1)^2 := by positivity
    omega
  have hV : 2*S ≤ 2^(U*m*(t+1)+1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_left 2 hcomp
  have hn : U*m*(t+1)+1 ≤ 2*((U+1)*m*(t+1)) := by
    have hm' : 0 < m := by omega
    have h1 : 0 < (U+1)*m*(t+1) := by positivity
    have h2 := Nat.mul_le_mul_right (m*(t+1)) (Nat.le_succ U)
    nlinarith only [h1,h2]
  have hd : 0 < 32*(M*(t+1)) := by positivity
  have hdn : 32*(M*(t+1))*(U*m*(t+1)+1) ≤ k := by
    calc _ ≤ 32*(M*(t+1)) * (2*((U+1)*m*(t+1))) := Nat.mul_le_mul_left _ hn
         _ = (64*M*(U+1)*(t+1)^2)*m := by ring
         _ ≤ k := hmk ▸ Nat.mul_le_mul_right _ hpow
  have h := exp_cost_lt (Nat.zero_lt_succ _) hV hd hdn
  push_cast at h ⊢
  exact h

private theorem m_le_j (m h : ℕ) (hm : 0 < m) (_hh : 0 < h) :
    m ≤ (10*h)*(m^2/(10*(h*m))+1) := by
  rw [pow_two, ← Nat.mul_assoc 10 h m, Nat.mul_div_mul_right m (10*h) hm]
  exact (Nat.lt_mul_div_succ m (by positivity : 0 < 10*h)).le

private theorem big_shape (R k : ℕ) :
    (k+1)*((R+1)*((4*R+1)*(R+1))) ≤ (k+1)*(2*R+2)^12 := by
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (R+1)*((4*(R+1))*(R+1)) := by gcongr <;> omega
    _ ≤ (2*R+2)^3 := by
      rw [show (R+1)*((4*(R+1))*(R+1)) = 4 * (R+1)^3 by ring,
          show (2*R+2)^3 = 8 * (R+1)^3 by ring]
      gcongr <;> norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

/-- Jointly choose parameters in the order of their dependencies: sparse biases, huge
block length, prime pool, medium block length, and finally the dyadic scale. -/
theorem eventually_params (C J₂ : ℕ) (J₃ : ℕ → ℕ)
    (hC : 0 < C) (hJ : 0 < J₂) (hJJ : ∀ q, 0 < J₃ q) :
    ∀ᶠ t : ℕ in atTop,
      let m := 2^t; let k := 4^t; let B := 2^(C*m)
      8*k^2+1 < B ∧ 3 ≤ k ∧ Nonempty (Params B m k J₂ J₃) := by
  obtain ⟨u, hu⟩ := dyadic_param_bounds C
  let e := 2*C+2
  let D₂ := (e+1)*(4*J₂)
  let q₂ := 2^D₂
  let D₃ := (e+1)*(4*(J₃ q₂))
  let q₃ := 2^D₃
  let Ubig := 3+12*(u+1)
  let h0 := 32*q₃*(Ubig+5)
  let K := u*(10*h0)+6
  let Umed := 3+3*(4*K+1)
  let M := 32*q₂*(Umed+5)
  have hq₂ : 2 ≤ q₂ := by
    change 2^1 ≤ 2^D₂
    apply Nat.pow_le_pow_right (by decide)
    change 0 < (e+1)*(4*J₂); positivity
  have hq₃ : 2 ≤ q₃ := by
    change 2^1 ≤ 2^D₃
    apply Nat.pow_le_pow_right (by decide)
    have h := hJJ q₂
    change 0 < (e+1)*(4*(J₃ q₂)); positivity
  have hh0 : 3 ≤ h0 := by dsimp only [h0]; nlinarith only [hq₃,Nat.zero_le (q₃*Ubig)]
  have hM : 3 ≤ M := by dsimp only [M]; nlinarith only [hq₂,Nat.zero_le (q₂*Umed)]
  have hK : 4 ≤ K := by dsimp only [K]; omega
  filter_upwards [eventually_ge_atTop (1:ℕ), eventual_poly_lt_pow_nat (64*M*(u+1)) 2,
    eventual_poly_lt_pow_nat (u+h0+M+4*J₂+4*J₃ q₂+16) 0,
    eventual_poly_lt_pow_nat 8 1] with t ht hmass hconst hsize
  let m := 2^t; let k := 4^t; let B := 2^(C*m)
  let R := quadBound B m k; let S := sigBound B m k
  let H := h0*m; let T := M*(t+1)
  let pmax := 2^(4*K*(t+1))
  let j := k/(10*H)+1
  have hm : 0 < m := Nat.pow_pos (by decide)
  have htm : t+1 ≤ m := Nat.lt_two_pow_self
  have hkm : k=m*m := k_shape t
  have hmk : m ≤ k := hkm ▸ Nat.le_mul_of_pos_left _ hm
  change 64*M*(u+1)*(t+1)^2 < m at hmass
  simp only [pow_zero, Nat.mul_one] at hconst
  change u+h0+M+4*J₂+4*J₃ q₂+16 < m at hconst
  simp only [pow_one] at hsize
  change 8*(t+1) < m at hsize
  change 8*k^2+1 < B ∧ 3 ≤ k ∧ Nonempty (Params B m k J₂ J₃)
  have hk2 : k = 2^(2*t) := by rw [pow_mul]; rfl
  have hhB : 8*k^2+1 < B := by
    have hh : 8*k^2 = 2^(4*t+3) := by
      rw [hk2,←pow_mul,pow_add,show 2*t*2=4*t by ring]; exact Nat.mul_comm _ _
    rw [hh]
    calc
      _ < 2^(4*t+4) := by
        rw [show 4*t+4=4*t+3+1 by omega,pow_succ 2 (4*t+3)]
        have hh : 2 ≤ 2^(4*t+3) := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ 4*t+3 by omega)
        omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (hsize.le.trans' (by omega) |>.trans (Nat.le_mul_of_pos_left _ hC))
  refine ⟨hhB,by omega,?_⟩
  obtain ⟨pool,hcnt,hpool⟩ := prime_pool hK (Nat.succ_pos t)
  have hp' : ∀ p ∈ pool, p.Prime ∧ k<p ∧ p≤pmax := by
    intro p hp
    obtain ⟨hpr,-,hl,hu'⟩ := hpool p hp
    exact ⟨hpr,(Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ t)).trans_lt hl,hu'⟩
  obtain ⟨hs,hr⟩ := hu t ht
  change S*(R+1) ≤ 2^(u*m*(t+1)) at hs
  change R+1 ≤ 2^(u*m) at hr
  have hs' : S ≤ 2^(u*m*(t+1)) := (Nat.le_mul_of_pos_right _ (Nat.succ_pos R)).trans hs
  have hRlog : Nat.log 2 R ≤ 2^(3*(t+1)) := calc
    Nat.log 2 R ≤ Nat.log 2 (2^(u*m)) := Nat.log_mono_right (by omega)
    _ = u*m := Nat.log_pow (by decide) _
    _ ≤ m*m := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2^(3*(t+1)) := hkm ▸ (Nat.le_succ (4^t)).trans (four_small t)
  have hklog : k ≤ 2^(2*(t+1)) := hk2 ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have hmj : m ≤ (10*h0)*j := by
    simpa only [j,H,hkm,pow_two] using m_le_j m h0 hm (by omega)
  have hpB : S*(k^j*(Nat.log 2 R)^j) < pool.card^j := by
    have hh := badCost hm (Nat.succ_pos t) (Nat.succ_pos _) hs' hRlog hklog (le_of_eq hcnt.symm) hmj (le_refl (u*(10*h0)+6))
    simpa only [Nat.mul_assoc] using hh
  have hfair' := hfair hs' hkm hmass.le (show 0 < M by omega)
  have hmed := med_cost (Nat.succ_pos t) (show 0 < q₂ by omega) (profiles_med (four_small t) (le_refl pmax))
  have hbig := big_cost hm (show 0 < q₃ by omega) ((big_shape R k).trans (profiles_big hm (four_small' t) hr))
  have hTk : T ≤ k := hkm ▸ Nat.mul_le_mul (by omega : M ≤ m) htm
  have hHk : H ≤ k := hkm ▸ Nat.mul_le_mul_right _ (by omega : h0 ≤ m)
  have hkJ : 4*J₂ ≤ k := by omega
  have hkJ' : 4*(J₃ q₂) ≤ k := by omega
  have hhost : (B^m)^2*2^(2*k) = 2^(e*k) := by
    rw [host_sq C t, ←pow_add]; congr 1; dsimp only [e]; ring
  let r₂ := k/(2*J₂); let r₃ := k/(2*(J₃ q₂))
  refine ⟨⟨q₂,q₃,pmax,pool,T,H,r₂,r₃,hq₂,hq₃,hp',?_,?_,?_,hTk,hHk,?_,?_,?_,?_,hpB,hfair',hmed,hbig,?_,?_⟩⟩
  · rw [hcnt]; positivity
  · exact hM.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · exact hh0.trans (Nat.le_mul_of_pos_right _ hm)
  · exact Nat.div_pos (by omega) (by positivity)
  · have := hJJ q₂; exact Nat.div_pos (by omega) (by positivity)
  · exact Nat.mul_div_le _ _
  · exact Nat.mul_div_le _ _
  · rw [hhost]; exact global_budget hJ hkJ
  · rw [hhost]; exact global_budget (hJJ q₂) hkJ'

end E138
