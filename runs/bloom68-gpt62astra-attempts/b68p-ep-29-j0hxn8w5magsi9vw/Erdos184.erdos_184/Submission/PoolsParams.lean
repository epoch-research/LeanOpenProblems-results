import Submission.Rich

/-! Integer budgets and a realization at every sufficiently large order. Clearing
positive powers keeps the estimates (including the ceiling in the quota) exact. -/

namespace EG184.Pools

/-- Search depth `k`, test size `2*m`, at most `ell` greedy phases of `b` points
per hit, and `q` hits in each of two pools. -/
structure Budget (n s m b ell q k : ℕ) : Prop where
  order : 2 ≤ n
  quota_pos : 0 < q
  test_pos : 0 < m
  batch_pos : 0 < b
  degree : 2*(2*m) ≤ s
  erosion : 4*n*(2*m) ≤ s^2
  depth : 4*n^2 < k*s^2
  batch : n ≤ b*m
  phases : n+n^2 < 2^ell
  room : 2*(q*(b*ell)) ≤ m

private theorem cube_majorant (n : ℕ) : ∃ q : ℕ, n^2 ≤ q^3 := ⟨n^2,Nat.le_pow (by decide)⟩

/-- The least `q` with `n² ≤ q³`, i.e. `⌈n^(2/3)⌉`. -/
noncomputable def quota (n : ℕ) : ℕ := Nat.find (cube_majorant n)

theorem quota_spec (n : ℕ) : n^2 ≤ (quota n)^3 := Nat.find_spec (cube_majorant n)

theorem quota_min {n t : ℕ} (h : n^2 ≤ t^3) : quota n ≤ t := Nat.find_min' _ h

/-- A strict dyadic bound for the number of neighborhood and predecessor tests. -/
def phases (n : ℕ) : ℕ := (n+n^2).log2+1

/-- At every large order choose the integer part of the hundredth root. A factor
of two on order, rather than an extra power of `d`, preserves the exact diameter exponent. -/
theorem exists_scale {n : ℕ} (hn : 10000^100 ≤ n) :
    ∃ d : ℕ, 10000 ≤ d ∧ d^100 ≤ n ∧ n ≤ 2*d^100 := by
  let P (j : ℕ) := n < (j+1)^100
  have ex : ∃ j, P j := ⟨n,(Nat.lt_succ_self n).trans_le (Nat.le_pow (by decide))⟩
  let d := Nat.find ex
  have hi : n < (d+1)^100 := Nat.find_spec ex
  have hd : 10000 ≤ d := by
    by_contra! hs
    exact (hi.trans_le (Nat.pow_le_pow_left (Nat.succ_le_of_lt hs) 100)).not_ge hn
  have lo : d^100 ≤ n := by
    have hprev : ¬ P (d-1) := Nat.find_min ex (show d-1 < d by omega)
    change ¬ n < (d-1+1)^100 at hprev
    rwa [show d-1+1 = d by omega,not_lt] at hprev
  have hf : (d+1)*1000 ≤ 1001*d := by omega
  have hmul : (d+1)^100 * 1000^100 ≤ (2*d^100)*1000^100 := calc
    _ = ((d+1)*1000)^100 := (mul_pow ..).symm
    _ ≤ (1001*d)^100 := Nat.pow_le_pow_left hf 100
    _ = 1001^100 * d^100 := mul_pow ..
    _ ≤ (2*1000^100) * d^100 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [Nat.mul_right_comm]
  exact ⟨d,hd,lo,hi.le.trans (Nat.le_of_mul_le_mul_right hmul (by positivity))⟩

/-- Standard choices at scale `d`. The two final inequalities bound the *joint*
size and the path length, including both end edges. -/
theorem standard_budget {n d : ℕ} (hd : 10000 ≤ d) (lo : d^100 ≤ n) (hi : n ≤ 2*d^100) :
    let m := d^90/32
    let b := 128*d^10
    let ell := phases n
    let q := quota n
    let k := 16*d^10+1
    Budget n (d^95) m b ell q k ∧ (2*(q*(b*ell)))^5 ≤ n^4 ∧ (k+2)^10 ≤ 19^10*n := by
  let m := d^90/32
  let b := 128*d^10
  let ell := phases n
  let q := quota n
  let k := 16*d^10+1
  change Budget n (d^95) m b ell q k ∧ _ ∧ _
  have dp : 0 < d := by omega
  have dn : d ≤ n := (Nat.le_pow (by decide)).trans lo
  have mpow := Nat.div_mul_le_self (d^90) 32
  change m*32 ≤ d^90 at mpow
  have hm : d^89 ≤ m := (Nat.le_div_iff_mul_le (by decide)).mpr (by
    rw [pow_succ d 89]; exact Nat.mul_le_mul_left _ (by omega))
  have mp : 0 < m := (Nat.pow_pos dp).trans_le hm
  have mlo : d^90 ≤ 64*m := by
    have h := Nat.lt_mul_div_succ (d^90) (by decide : 0 < 32)
    change d^90 < 32*(m+1) at h
    omega
  have qlo : 0 < q := by
    have hn' : 0 < n := dp.trans_le dn
    have h := quota_spec n
    change n^2 ≤ q^3 at h
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz,hn'.ne'] at h
  have qhi : q ≤ 2*d^67 := quota_min (calc
    n^2 ≤ (2*d^100)^2 := Nat.pow_le_pow_left hi 2
    _ = 4*d^200 := by ring
    _ ≤ 8*d^201 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right dp (by decide))
    _ = (2*d^67)^3 := by ring)
  have npos := dp.trans_le dn
  have testpos : n+n^2 ≠ 0 := by omega
  have countlt : n+n^2 < 2^(201*d) := calc
    _ ≤ 2*d^100+(2*d^100)^2 := Nat.add_le_add hi (Nat.pow_le_pow_left hi 2)
    _ ≤ 6*d^200 := by
      have h100 : d^100 ≤ d^200 := Nat.pow_le_pow_right dp (by decide)
      rw [show (2*d^100)^2 = 4*d^200 by ring]; omega
    _ ≤ d^201 := by rw [pow_succ d 200,Nat.mul_comm (d^200)]; exact Nat.mul_le_mul_right _ (by omega)
    _ < (2^d)^201 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
    _ = _ := by rw [← pow_mul,Nat.mul_comm d]
  have hell : ell ≤ 201*d := (Nat.log2_lt testpos).mpr countlt
  have len : k+2 ≤ 19*d^10 := by
    have h := Nat.one_le_pow 10 d dp
    dsimp [k]; omega
  have total : 2*(q*(b*ell)) ≤ d^80 := calc
    _ ≤ 2*((2*d^67)*(b*(201*d))) := by gcongr
    _ = 102912*d^78 := by dsimp [b]; ring
    _ ≤ d^2*d^78 := Nat.mul_le_mul_right _ ((by decide : 102912 ≤ 10000^2).trans (Nat.pow_le_pow_left hd 2))
    _ = _ := by ring
  refine ⟨⟨by omega,qlo,mp,by dsimp [b]; positivity,?_,?_,?_,?_,Nat.lt_log2_self,?_⟩,?_,?_⟩
  · have h := Nat.pow_le_pow_right (i := 90) (j := 95) dp (by decide)
    omega
  · calc
      4*n*(2*m) ≤ 4*(2*d^100)*(2*m) := by gcongr
      _ = (16*m)*d^100 := by ring
      _ ≤ d^90*d^100 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · calc
      4*n^2 ≤ 4*(2*d^100)^2 := by gcongr
      _ = (16*d^10)*(d^95)^2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
  · calc n ≤ 2*d^100 := hi
         _ = (2*d^10)*d^90 := by ring
         _ ≤ (2*d^10)*(64*m) := Nat.mul_le_mul_left _ mlo
         _ = _ := by dsimp [b]; ring
  · exact total.trans ((Nat.pow_le_pow_right dp (by decide : 80 ≤ 89)).trans hm)
  · calc _ ≤ (d^80)^5 := Nat.pow_le_pow_left total 5
         _ = (d^100)^4 := by ring
         _ ≤ _ := Nat.pow_le_pow_left lo 4
  · calc _ ≤ (19*d^10)^10 := Nat.pow_le_pow_left len 10
         _ = 19^10*d^100 := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ lo

end EG184.Pools
