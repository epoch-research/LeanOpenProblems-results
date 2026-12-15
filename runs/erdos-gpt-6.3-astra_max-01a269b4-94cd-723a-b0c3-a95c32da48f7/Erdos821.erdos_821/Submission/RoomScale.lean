import Submission.Inputs
import Submission.BoxScales

/-! Room for the marked average and all short boxes at the dyadic scales. -/
namespace E821.Band
open Filter Real

private lemma room_absorb {k i j m : ℕ} (hk : 0 < k) (hij : i < j) (hm : m ≤ k) :
    k^i * m ≤ k^j := by
  refine le_trans ?_ (Nat.pow_le_pow_right hk hij)
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ hm

private lemma room_factorial {k i : ℕ} (hk : 0 < k) (hi : i ≤ k) :
    i.factorial * 2^i ≤ 2^(k^2) := by
  have h : k ≤ 2^(k-1) := by
    have := Nat.lt_two_pow_self (n := k-1)
    omega
  calc
    _ ≤ k^k * 2^k := Nat.mul_le_mul ((Nat.factorial_le hi).trans (Nat.factorial_le_pow _))
      (Nat.pow_le_pow_right (by decide) hi)
    _ = (k*2)^k := (mul_pow ..).symm
    _ ≤ (2^k)^k := Nat.pow_le_pow_left ((Nat.mul_le_mul_right 2 h).trans_eq (by
      rw [← pow_succ, Nat.sub_add_cancel hk])) _
    _ = _ := by rw [← pow_mul, pow_two]

private lemma room_ave (b : Band) {P : ℝ} {k i t Y : ℕ} (hk : 1000 ≤ k)
    (hkP : (k:ℝ) ≤ P) (hi : i ≤ k) (hf : (i.factorial:ℝ)*2^i ≤ P) (hl : b.L ≤ k)
    (he : (2:ℝ)^(k^4) ≤ P) (ht : P^200 ≤ (2:ℝ)^t) (hy : 2^t ≤ Y)
    (hmin : ∀ p ∈ b.P, Y ≤ p) : |b.ave i t - b.main| ≤ 1/P^100 := by
  have hp : 1000 ≤ P := (show (1000:ℝ) ≤ k by exact_mod_cast hk).trans hkP
  have hp1 : 1 ≤ P := by linarith
  have hp0 : 0 < P := by linarith
  have hiP : (i:ℝ) ≤ P := (Nat.cast_le.mpr hi).trans hkP
  have hexp : exp (2*b.L) ≤ P := by
    calc
      _ ≤ exp ((4*k : ℕ) * (1/2 : ℝ)) := by rw [exp_le_exp]; push_cast; linarith
      _ = exp (1/2) ^ (4*k) := exp_nat_mul _ _
      _ ≤ (2:ℝ)^(4*k) := pow_le_pow_left₀ (exp_pos _).le
        ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)) _
      _ ≤ _ := by
        refine le_trans (pow_le_pow_right₀ (by norm_num) ?_) he
        rw [mul_comm]
        simpa only [pow_one] using room_absorb (by omega : 0 < k) (by decide : 1 < 4) (by omega : 4 ≤ k)
  have hy' : 1/(Y:ℝ) ≤ 1/(2:ℝ)^t := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hy)
  refine (b.ave_error i t Y ((Nat.one_le_pow _ _ (by decide)).trans hy) hmin).trans ?_
  calc
    _ ≤ (2*P) * (2*P) * P * (1/(2:ℝ)^t + 1/(2:ℝ)^t) := by gcongr <;> linarith
    _ = 8 * P^3 / 2^t := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_assoc, ← pow_add]
      exact (mul_le_mul_of_nonneg_right (by linarith : 8 ≤ P) (by positivity)).trans
        (by rw [← pow_succ']; exact (pow_le_pow_right₀ hp1 (by decide)).trans ht)

private lemma room_rad {k R J p : ℕ} (hk : 1000 ≤ k) (hr : 1 ≤ R)
    (hj : J ≤ 2^(k^13)) (hp : 2^(k^19) ≤ p) (hpr : p ≤ 2*R) :
    (2^(k^4))^150 * J ≤ rad (2^(k^2)) R := by
  have hk0 : 0 < k := by omega
  have hR : 2^(k^18) ≤ R := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
    rw [← pow_succ, mul_comm R]
    exact (Nat.pow_le_pow_right (by decide)
      (Nat.pow_lt_pow_right (by omega : 1 < k) (by decide : 18 < 19))).trans (hp.trans hpr)
  rw [rad, Nat.le_div_iff_mul_le (by positivity)]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) ((Nat.le_log2 (by omega : R ≠ 0)).mpr hR))
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj)) ?_
  rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  have := Nat.pow_le_pow_right hk0 (by decide : 4 ≤ 13)
  have := Nat.pow_le_pow_right hk0 (by decide : 2 ≤ 13)
  have := room_absorb hk0 (by decide : 13 < 18) (by omega : 211 ≤ k)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem room_scale (g : ℕ) (hg : 2 ≤ g) : ∀ᶠ k : ℕ in Filter.atTop,
    let X : ℕ := 2^(k^200)
    let P : ℝ := 2^(k^4)
    let B : ℕ := 2^(k^2)
    let Y : ℕ := 2^(k^22)
    let t := k^8
    let L := k^202
    ∀ (b : Band) (l m Z J G : ℕ) (M : ℝ), l+m ≤ k → (∀ p ∈ b.P, 2^(k^19) ≤ p) →
      (∀ p ∈ b.P, p < Y) → b.L ≤ k → 2^(k^199) ≤ Z → Z ≤ X^2 →
      2^(k^11) ≤ J → J ≤ 2^(k^13) → X ≤ G^g → 2 ≤ M → M ≤ B →
      Moments M (16*Z^2) 500 → b.Room P M Z J G Y t l m L B := by
  filter_upwards [eventually_ge_atTop 1000, box_poly 202, box_u_pow g 200 (by omega),
    box_scales g hg] with k hk hpoly hu boxes
  intro X P B Y t L b l m Z J G M hlm hmin hmax hl hz hz' hj hj' hx hm hm' hmo
  let Q : ℕ := 2^(k^4)
  have hk0 : 0 < k := by omega
  have hkQ : k ≤ Q := (Nat.le_pow (by decide)).trans hpoly
  have hQP : (Q:ℝ) = P := by simp only [Q, P, Nat.cast_pow, Nat.cast_ofNat]
  have hp : 1000 ≤ P := by rw [← hQP]; exact_mod_cast hk.trans hkQ
  have hB : 1 < B := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by positivity : k^2 ≠ 0)
  have hfast : B^100 ≤ Q := by
    unfold B Q
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (room_absorb hk0 (by decide) (by omega))
  have hbq : B^20 < Q := (Nat.pow_lt_pow_right hB (by decide : 20 < 100)).trans_le hfast
  have hG : Q^200 ≤ G := (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right hk0 (by decide : 4 ≤ 197))) _).trans (hu G hx)
  have hG2 : 2 ≤ G := (show 2 ≤ k by omega).trans (hkQ.trans ((Nat.le_pow (by decide)).trans hG))
  have ht : Q^200 ≤ 2^t := by
    unfold Q t
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (room_absorb hk0 (by decide) (by omega))
  have hty : 2^t ≤ 2^(k^19) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hk0 (by decide))
  have hZ : 1 ≤ Z := (show 0 < 2^(k^199) by positivity).trans_le hz
  have hJ : 1 ≤ J := (show 0 < 2^(k^11) by positivity).trans_le hj
  have hfac (i : ℕ) (hi : i ≤ l+m) : (i.factorial:ℝ)*2^i ≤ B := by
    exact_mod_cast room_factorial hk0 (hi.trans hlm)
  have ht' : P^200 ≤ (2:ℝ)^t := by rw [← hQP]; exact_mod_cast ht
  refine ⟨hp, hm, hm', ?_, hZ, ?_, hJ, ?_, ht', hmo, ?_, fun p h => (hmax p h).le,
    hfac, ?_, ?_⟩
  · rw [← hQP]; exact_mod_cast hfast
  · exact Nat.one_le_pow _ _ (by decide)
  · rw [← hQP]; exact_mod_cast hG
  · intro p h
    exact hbq.trans_le ((Nat.le_pow (by decide)).trans (ht.trans (hty.trans (hmin p h))))
  · intro i hi
    have hBP : (B:ℝ) ≤ P := by
      rw [← hQP]; exact_mod_cast (Nat.le_pow (by decide)).trans hfast
    exact room_ave b hk ((Nat.cast_le.mpr hkQ).trans_eq hQP) (hi.trans hlm)
      ((hfac i hi).trans hBP) hl le_rfl ht' hty hmin
  · rintro R hr hrz ⟨p, h, hpr⟩
    have hX : 16 ≤ X := (show 16 ≤ k by omega).trans
      ((Nat.le_pow (by decide : 0 < 200)).trans Nat.lt_two_pow_self.le)
    have hv : 16*(R*Z) ≤ X^5 := by
      calc
        _ ≤ X*(X^2*X^2) := Nat.mul_le_mul hX (Nat.mul_le_mul (hrz.trans hz') hz')
        _ = _ := by rw [← pow_add, ← pow_succ']
    refine ⟨?_, hp, Nat.mul_pos hr hZ, hv.trans_lt ?_, ?_, hJ, hG2, ?_⟩
    · rw [← hQP]
      exact_mod_cast room_rad hk hr hj' (hmin p h) hpr
    · unfold X L
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) ((Nat.mul_lt_mul_of_pos_left
        (by omega : 5 < k) (by positivity)).trans_le (room_absorb hk0 (by decide) le_rfl))
    · rw [← hQP]; exact_mod_cast hpoly
    · intro r H q hR hH hsize hq hq'
      have hqP : (q:ℝ) ≤ P := (Nat.cast_le.mpr (hq'.trans hbq.le)).trans_eq hQP
      obtain ⟨a,c,d,e,f,i,j,n,o,u,v,w,x,y⟩ := boxes r H J q hR (hG2.trans hH) hq hqP hj hj'
        (hx.trans (Nat.pow_le_pow_left hH _)) (hsize.trans hv)
      exact ⟨k^190, 2^(k^197), a,c,d,e,f,i,j,n,o,u,v,w,x,y⟩

end E821.Band
