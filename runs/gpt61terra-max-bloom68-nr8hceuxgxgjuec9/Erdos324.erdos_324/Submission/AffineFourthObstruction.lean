import Mathlib

/-!
A partial result for Erdős 324: every affine fourth power has strict-pair
collisions on every tail. This does not settle the conjecture for arbitrary
integer polynomials.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SidonQuarticCurve324

def D {R : Type*} [CommRing R] (z : R) : R :=
  z^6 - 4*z^5 - 12*z^4 - 2*z^3 - 12*z^2 - 4*z + 1

def T {R : Type*} [CommRing R] (z : R) : R :=
  z^15 - 10*z^14 + 9*z^13 + 101*z^12 - 64*z^11 - 28*z^10 + 282*z^9
    - 244*z^8 - 82*z^7 + 282*z^6 + 80*z^5 - 172*z^4 + 101*z^3 - 18*z^2 + 17*z + 1

def Tstar {R : Type*} [CommRing R] (z : R) : R :=
  z^15 + 17*z^14 - 18*z^13 + 101*z^12 - 172*z^11 + 80*z^10 + 282*z^9
    - 82*z^8 - 244*z^7 + 282*z^6 - 28*z^5 - 64*z^4 + 101*z^3 + 9*z^2 - 10*z + 1

def L {R : Type*} [CommRing R] (z : R) : R :=
  z^12 + 4*z^11 + 28*z^10 - 52*z^9 + 148*z^8 + 76*z^7 - 154*z^6
    + 76*z^5 + 148*z^4 - 52*z^3 + 28*z^2 + 4*z + 1

theorem T_difference (z : ℤ) :
    T z - Tstar z = -27*z*(z-1)^5*(z^2+z+1)^4 := by
  unfold T Tstar
  ring

theorem T_reciprocal (z : ℤ) :
    z^4*T z - Tstar z = (z-1)*(z^2-z+1)*(z^4-z^2+1)*(D z)^2 := by
  unfold T Tstar D
  ring

theorem T_norm (z : ℤ) :
    (T z)^2 + T z*Tstar z + (Tstar z)^2 =
      3*(z^2-z+1)*(z^4-z^2+1)*(L z)^2 := by
  unfold T Tstar L
  ring

def U {R : Type*} [CommRing R] (k : R) : R := D (k^2) * T (k^2)
def Ustar {R : Type*} [CommRing R] (k : R) : R := D (k^2) * Tstar (k^2)
def V0 {R : Type*} [CommRing R] (k : R) : R := 9*k^2*(k^2-1)^2*(k^4+k^2+1)^2 * L (k^2)
def V {R : Type*} [CommRing R] (k : R) : R := k^3 * V0 k

def pa {R : Type*} [CommRing R] (k : R) : R := U k + V k
def pb {R : Type*} [CommRing R] (k : R) : R := k * Ustar k - V0 k
def pc {R : Type*} [CommRing R] (k : R) : R := U k - V k
def pd {R : Type*} [CommRing R] (k : R) : R := k * Ustar k + V0 k

/-- Every value of this rational curve is an equality of two fourth-power sums. -/
theorem quartic_identity (k : ℤ) :
    (pa k)^4 + (pb k)^4 = (pc k)^4 + (pd k)^4 := by
  unfold pa pb pc pd U Ustar V V0 D T Tstar L
  ring

theorem diagonal_value : pa 1 = -8192 ∧ pb 1 = -8192 ∧
    pc 1 = -8192 ∧ pd 1 = -8192 := by
  norm_num [pa, pb, pc, pd, U, Ustar, V, V0, D, T, Tstar, L]

end SidonQuarticCurve324


namespace SidonQuarticCurve324

theorem positive_pc_shift (x : ℤ) (hx : 0 ≤ x) : 0 < pc (x+65537) := by
  unfold pc U V V0 D T L
  ring_nf
  positivity

theorem positive_pa_sub_pc_shift (x : ℤ) (hx : 0 ≤ x) : 0 < pa (x+65537) - pc (x+65537) := by
  unfold pa pc U V V0 D T L
  ring_nf
  positivity

theorem positive_pb_sub_pa_shift (x : ℤ) (hx : 0 ≤ x) : 0 < pb (x+65537) - pa (x+65537) := by
  unfold pa pb U Ustar V V0 D T Tstar L
  ring_nf
  positivity

theorem positive_pd_sub_pb_shift (x : ℤ) (hx : 0 ≤ x) : 0 < pd (x+65537) - pb (x+65537) := by
  unfold pb pd Ustar V0 D Tstar L
  ring_nf
  positivity

end SidonQuarticCurve324

open Polynomial
namespace SidonQuarticCurve324

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem eval_pa (k : ℤ) : eval k (pa (X : ℤ[X])) = pa k := by
  simp only [pa, U, V, V0, D, T, L, eval_add, eval_sub, eval_mul, eval_pow,
    eval_X, eval_ofNat, eval_one]

theorem eval_pb (k : ℤ) : eval k (pb (X : ℤ[X])) = pb k := by
  simp only [pb, Ustar, V0, D, Tstar, L, eval_add, eval_sub, eval_mul, eval_pow,
    eval_X, eval_ofNat, eval_one]

theorem eval_pc (k : ℤ) : eval k (pc (X : ℤ[X])) = pc k := by
  simp only [pc, U, V, V0, D, T, L, eval_add, eval_sub, eval_mul, eval_pow,
    eval_X, eval_ofNat, eval_one]

theorem eval_pd (k : ℤ) : eval k (pd (X : ℤ[X])) = pd k := by
  simp only [pd, Ustar, V0, D, Tstar, L, eval_add, eval_sub, eval_mul, eval_pow,
    eval_X, eval_ofNat, eval_one]

theorem pc_gt_shift (x : ℤ) (hx : 0 ≤ x) : 0 < pc (x+65537) - (x+65537) := by
  unfold pc U V V0 D T L
  ring_nf
  positivity

theorem raw_order (k : ℤ) (hk : 65537 ≤ k) :
    k < pc k ∧ pc k < pa k ∧ pa k < pb k ∧ pb k < pd k := by
  let x := k - 65537
  have hx : 0 ≤ x := by dsimp [x]; omega
  have he : x+65537 = k := by dsimp [x]; omega
  have h0 := pc_gt_shift x hx
  have h1 := positive_pa_sub_pc_shift x hx
  have h2 := positive_pb_sub_pa_shift x hx
  have h3 := positive_pd_sub_pb_shift x hx
  rw [he] at h0 h1 h2 h3
  omega

end SidonQuarticCurve324

namespace SidonQuarticCurve324

/-- The four curve coordinates have the same value at 1, hence remain
    congruent when the parameter is specialized in a residue class. -/
theorem congruent_coordinates (q k : ℤ) (hk : (8192*q) ∣ k-1) :
    (8192*q) ∣ pa k + 8192 ∧ (8192*q) ∣ pb k + 8192 ∧
    (8192*q) ∣ pc k + 8192 ∧ (8192*q) ∣ pd k + 8192 := by
  obtain ⟨ha,hb,hc,hd⟩ := diagonal_value
  have help (p : ℤ[X]) (hp : eval 1 p = -8192) : (8192*q) ∣ eval k p + 8192 := by
    have hv := Polynomial.sub_dvd_eval_sub k 1 p
    apply dvd_trans hk
    simpa only [hp, sub_neg_eq_add] using hv
  constructor
  · simpa only [eval_pa] using help (pa (X : ℤ[X])) (by simpa only [eval_pa] using ha)
  constructor
  · simpa only [eval_pb] using help (pb (X : ℤ[X])) (by simpa only [eval_pb] using hb)
  constructor
  · simpa only [eval_pc] using help (pc (X : ℤ[X])) (by simpa only [eval_pc] using hc)
  · simpa only [eval_pd] using help (pd (X : ℤ[X])) (by simpa only [eval_pd] using hd)

/-- A strict fourth-power collision exists in the class -1 modulo every
    positive integer modulus; all indices are at least 2. -/
theorem quartic_collision_mod_minus_one (q : ℤ) (hq : 0 < q) :
    ∃ a b c d : ℤ, 2 ≤ c ∧ c < a ∧ a < b ∧ b < d ∧
      (q*a-1)^4 + (q*b-1)^4 = (q*c-1)^4 + (q*d-1)^4 := by
  let k : ℤ := 1+65536*q
  have hk : 65537 ≤ k := by dsimp [k]; omega
  have hkdiv : (8192*q) ∣ k-1 := by
    refine ⟨8, ?_⟩
    dsimp [k]
    ring
  obtain ⟨ha,hb,hc,hd⟩ := congruent_coordinates q k hkdiv
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hd
  have ha' : pa k = 8192*(q*a-1) := by nlinarith [ha]
  have hb' : pb k = 8192*(q*b-1) := by nlinarith [hb]
  have hc' : pc k = 8192*(q*c-1) := by nlinarith [hc]
  have hd' : pd k = 8192*(q*d-1) := by nlinarith [hd]
  have ho := raw_order k hk
  have hc2 : 2 ≤ c := by
    by_contra! hh
    have hle : c ≤ 1 := by omega
    have hqc : q*c ≤ q*1 := mul_le_mul_of_nonneg_left hle hq.le
    dsimp [k] at ho
    nlinarith [hqc]
  have hca : c < a := by
    have hh : q*c < q*a := by nlinarith [ho.2.1,ha',hc']
    exact (Int.mul_lt_mul_left hq).mp hh
  have hab : a < b := by
    have hh : q*a < q*b := by nlinarith [ho.2.2.1,ha',hb']
    exact (Int.mul_lt_mul_left hq).mp hh
  have hbd : b < d := by
    have hh : q*b < q*d := by nlinarith [ho.2.2.2,hb',hd']
    exact (Int.mul_lt_mul_left hq).mp hh
  have hi := quartic_identity k
  rw [ha',hb',hc',hd'] at hi
  have hs : (8192:ℤ)^4 * ((q*a-1)^4 + (q*b-1)^4) =
      (8192:ℤ)^4 * ((q*c-1)^4 + (q*d-1)^4) := by
    calc
      _ = (8192*(q*a-1))^4 + (8192*(q*b-1))^4 := by ring
      _ = (8192*(q*c-1))^4 + (8192*(q*d-1))^4 := hi
      _ = _ := by ring
  refine ⟨a,b,c,d,hc2,hca,hab,hbd,?_⟩
  exact (mul_left_cancel₀ (by norm_num : (8192:ℤ)^4 ≠ 0)) hs

end SidonQuarticCurve324


namespace SidonQuarticCurve324

/-- For every positive affine slope and every translate, strict collisions
    occur on each prescribed nonnegative tail. -/
theorem affine_fourth_collision_tail (q r L : ℤ) (hq : 0 < q) (hL : 0 ≤ L) :
    ∃ a b c d : ℤ, L ≤ c ∧ c < a ∧ a < b ∧ b < d ∧
      (q*a+r)^4 + (q*b+r)^4 = (q*c+r)^4 + (q*d+r)^4 := by
  obtain ⟨a,b,c,d,hc,hca,hab,hbd,heq⟩ := quartic_collision_mod_minus_one q hq
  let J : ℤ := r^2 + L + 1
  let m : ℤ := q*J-r
  have hJ : 0 ≤ J := by dsimp [J]; nlinarith [sq_nonneg r]
  have hqJ : 0 ≤ (q-1)*J := mul_nonneg (by omega) hJ
  have hm : 0 < m := by
    dsimp [m,J] at *
    nlinarith [sq_nonneg (r-1)]
  have hmc : 0 ≤ m*(c-2) := mul_nonneg hm.le (by omega)
  have hc' : L ≤ m*c-J := by
    dsimp [m,J] at *
    nlinarith [sq_nonneg (r-1)]
  have hca' : m*c-J < m*a-J := by
    have := mul_lt_mul_of_pos_left hca hm
    omega
  have hab' : m*a-J < m*b-J := by
    have := mul_lt_mul_of_pos_left hab hm
    omega
  have hbd' : m*b-J < m*d-J := by
    have := mul_lt_mul_of_pos_left hbd hm
    omega
  have hid (n : ℤ) : q*(m*n-J)+r = m*(q*n-1) := by
    dsimp [m]
    ring
  refine ⟨m*a-J,m*b-J,m*c-J,m*d-J,hc',hca',hab',hbd',?_⟩
  simp only [hid]
  calc
    (m*(q*a-1))^4 + (m*(q*b-1))^4 =
        m^4*((q*a-1)^4 + (q*b-1)^4) := by ring
    _ = m^4*((q*c-1)^4 + (q*d-1)^4) := by rw [heq]
    _ = (m*(q*c-1))^4 + (m*(q*d-1))^4 := by ring

end SidonQuarticCurve324


namespace SidonQuarticCurve324

/-- All integer affine slopes, including zero and negative ones. -/
theorem affine_fourth_collision_tail_all (q r L : ℤ) (hL : 0 ≤ L) :
    ∃ a b c d : ℤ, L ≤ c ∧ c < a ∧ a < b ∧ b < d ∧
      (q*a+r)^4 + (q*b+r)^4 = (q*c+r)^4 + (q*d+r)^4 := by
  by_cases hq : 0 < q
  · exact affine_fourth_collision_tail q r L hq hL
  by_cases hq0 : q = 0
  · subst q
    refine ⟨L+1, L+2, L, L+3, le_refl L, ?_, ?_, ?_, ?_⟩
    all_goals simp
  · have hneg : 0 < -q := by omega
    obtain ⟨a,b,c,d,hc,hca,hab,hbd,heq⟩ :=
      affine_fourth_collision_tail (-q) (-r) L hneg hL
    have hn (n : ℤ) : ((-q)*n + (-r))^4 = (q*n+r)^4 := by ring
    exact ⟨a,b,c,d,hc,hca,hab,hbd,by simpa only [hn] using heq⟩

/-- Strict, nonnegative-index collisions for an arbitrary affine fourth power. -/
theorem affine_fourth_nat_collision (q r : ℤ) :
    ∃ a b c d : ℕ, c < a ∧ a < b ∧ b < d ∧
      (q*(a:ℤ)+r)^4 + (q*(b:ℤ)+r)^4 =
      (q*(c:ℤ)+r)^4 + (q*(d:ℤ)+r)^4 := by
  obtain ⟨a,b,c,d,hc,hca,hab,hbd,heq⟩ :=
    affine_fourth_collision_tail_all q r 0 (le_refl 0)
  have ha : 0 ≤ a := by omega
  have hb : 0 ≤ b := by omega
  have hd : 0 ≤ d := by omega
  have hea : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
  have heb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
  have hec : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc
  have hed : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
  have hca' : c.toNat < a.toNat := by
    exact_mod_cast (show (c.toNat : ℤ) < (a.toNat : ℤ) by simpa only [hec,hea] using hca)
  have hab' : a.toNat < b.toNat := by
    exact_mod_cast (show (a.toNat : ℤ) < (b.toNat : ℤ) by simpa only [hea,heb] using hab)
  have hbd' : b.toNat < d.toNat := by
    exact_mod_cast (show (b.toNat : ℤ) < (d.toNat : ℤ) by simpa only [heb,hed] using hbd)
  refine ⟨a.toNat,b.toNat,c.toNat,d.toNat,hca',hab',hbd',?_⟩
  simpa only [hea,heb,hec,hed] using heq

/-- Every integer scalar and translate of every affine fourth power fails the
    exact `Set.InjOn` strict-pair condition in Erdős 324. -/
theorem affine_fourth_polynomial_not_injective (q r A B : ℤ) :
    ¬ {(a,b) : ℕ × ℕ | a < b}.InjOn
      (fun (a,b) =>
        (C A * (C q * X + C r)^4 + C B : ℤ[X]).eval (a:ℤ) +
        (C A * (C q * X + C r)^4 + C B : ℤ[X]).eval (b:ℤ)) := by
  obtain ⟨a,b,c,d,hca,hab,hbd,heq⟩ := affine_fourth_nat_collision q r
  have hcd : c < d := by omega
  have hsum :
      (C A * (C q * X + C r)^4 + C B : ℤ[X]).eval (a:ℤ) +
      (C A * (C q * X + C r)^4 + C B : ℤ[X]).eval (b:ℤ) =
      (C A * (C q * X + C r)^4 + C B : ℤ[X]).eval (c:ℤ) +
      (C A * (C q * X + C r)^4 + C B : ℤ[X]).eval (d:ℤ) := by
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    calc
      _ = A*((q*(a:ℤ)+r)^4 + (q*(b:ℤ)+r)^4) + 2*B := by ring
      _ = A*((q*(c:ℤ)+r)^4 + (q*(d:ℤ)+r)^4) + 2*B := by rw [heq]
      _ = _ := by ring
  intro hinj
  have hp : (a,b) = (c,d) := hinj hab hcd hsum
  have h := congrArg Prod.fst hp
  omega

end SidonQuarticCurve324

