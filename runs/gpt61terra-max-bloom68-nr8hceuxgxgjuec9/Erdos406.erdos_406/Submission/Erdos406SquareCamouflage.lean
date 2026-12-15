import Erdos406PairedBarriers
import Erdos406NineGenerator
import Mathlib

/-!
# Square, ternary-digit, and two-adic camouflage

This is an obstruction result, not a proof or disproof of Erdős 406.
The ordinary Cantor integers constructed below are squares with exactly 38
ternary ones; their square roots have a nontrivial factor 5.  Thus none is a
power of two.  The construction is uniform in the desired 2-adic precision.
-/

namespace Erdos406SquareCamouflage

open Erdos406Partial Erdos406PairedBarriers Erdos406NineGenerator

set_option maxRecDepth 16384
set_option maxHeartbeats 0
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def root (k : ℕ) : ℕ := 8035 * 3^k + 11645
def word (k : ℕ) : ℕ := (root k)^2

lemma low_cantor : Cantor 135606025 := by decide
lemma middle_cantor : Cantor 187135150 := by decide
lemma high_cantor : Cantor 64561225 := by decide

lemma root_positive (k : ℕ) : 0 < root k := by
  dsimp [root]; positivity

lemma word_split (k : ℕ) :
    word k = 135606025 + 3^k * (187135150 + 3^k * 64561225) := by
  dsimp [word, root]
  ring

lemma block_lt (k : ℕ) (hk : 18 ≤ k) :
    135606025 < 3^k ∧ 187135150 < 3^k ∧ 64561225 < 3^k := by
  have hp : (3:ℕ)^18 ≤ 3^k := Nat.pow_le_pow_right (by decide) hk
  have h1 : 135606025 < (3:ℕ)^18 := by decide
  have h2 : 187135150 < (3:ℕ)^18 := by decide
  have h3 : 64561225 < (3:ℕ)^18 := by decide
  exact ⟨h1.trans_le hp, h2.trans_le hp, h3.trans_le hp⟩

/-- All three blocks are fully good ternary words, with no carries. -/
theorem word_cantor (k : ℕ) (hk : 18 ≤ k) : Cantor (word k) := by
  obtain ⟨hlo, hmid, _⟩ := block_lt k hk
  have hc := cantor_concat k 187135150 64561225 hmid middle_cantor high_cantor
  have hc' := cantor_concat k 135606025 (187135150 + 3^k * 64561225)
    hlo low_cantor hc
  simpa only [word_split] using hc'

/-- Appending an arbitrarily zero-padded block preserves its digit sum. -/
lemma concat_digit_sum (k a b : ℕ) (ha : (Nat.digits 3 a).length ≤ k)
    (hb : 0 < b) :
    (Nat.digits 3 (a + 3^k*b)).sum =
      (Nat.digits 3 a).sum + (Nat.digits 3 b).sum := by
  have hh := Nat.digits_append_zeroes_append_digits (b := 3)
    (k := k - (Nat.digits 3 a).length) (m := b) (n := a) (by decide) hb
  have he : (Nat.digits 3 a).length + (k - (Nat.digits 3 a).length) = k :=
    Nat.add_sub_of_le ha
  rw [he] at hh
  rw [← hh]
  simp

/-- The number of 1-trits does not grow as the valuation parameter grows. -/
theorem word_digit_sum (k : ℕ) (hk : 18 ≤ k) :
    (Nat.digits 3 (word k)).sum = 38 := by
  have hlow : (Nat.digits 3 135606025).length ≤ k := by
    have h : (Nat.digits 3 135606025).length = 18 := by decide
    omega
  have hmid : (Nat.digits 3 187135150).length ≤ k := by
    have h : (Nat.digits 3 187135150).length = 18 := by decide
    omega
  have hp : 0 < 187135150 + 3^k*64561225 := by positivity
  rw [word_split, concat_digit_sum k _ _ hlow hp,
    concat_digit_sum k _ _ hmid (by decide : 0 < 64561225)]
  decide

/-- Exact ordinary ternary length, not just a bound. -/
theorem word_length (k : ℕ) (hk : 18 ≤ k) :
    (Nat.digits 3 (word k)).length = 2*k+17 := by
  obtain ⟨hlo, hmid, _⟩ := block_lt k hk
  have htop : 64561225 < (3:ℕ)^17 := by decide
  have htoplo : (3:ℕ)^16 ≤ 64561225 := by decide
  have hmidlo : 187135150 + 3^k * 64561225 < 3^(k+17) := by
    calc
      187135150 + 3^k * 64561225 < 3^k + 3^k * 64561225 :=
        Nat.add_lt_add_right hmid _
      _ = 3^k * (64561225+1) := by ring
      _ ≤ 3^k * 3^17 := Nat.mul_le_mul_left _ (by omega)
      _ = 3^(k+17) := by rw [pow_add]
  have hupper : word k < 3^(2*k+17) := by
    rw [word_split]
    calc
      135606025 + 3^k * (187135150 + 3^k * 64561225) <
          3^k + 3^k * (187135150 + 3^k * 64561225) :=
            Nat.add_lt_add_right hlo _
      _ = 3^k * ((187135150 + 3^k * 64561225)+1) := by ring
      _ ≤ 3^k * 3^(k+17) := Nat.mul_le_mul_left _ (by omega)
      _ = 3^(2*k+17) := by rw [← pow_add]; congr 1; omega
  have hlower : 3^(2*k+16) ≤ word k := by
    have hh := Nat.mul_le_mul_left (3^(2*k)) htoplo
    have he : 3^(2*k+16) = 3^(2*k) * 3^16 := by rw [pow_add]
    have hp : 3^(2*k) = (3^k)^2 := by rw [← pow_mul]; congr 1; omega
    rw [hp] at hh
    rw [he, hp, word_split]
    nlinarith
  have hh1 := (Nat.digits_length_le_iff (by decide : 1 < 3) (word k)).mpr hupper
  have hh2 := (Nat.lt_digits_length_iff (by decide : 1 < 3) (word k)).mpr hlower
  omega


/-- Every residue divisible by eight is hit by the square-root family at
an even exponent, with an explicit bound on the logarithm. -/
lemma root_hits_eight_multiples (t target : ℕ) (ht : 3 ≤ t)
    (h8 : target % 8 = 0) :
    ∃ j < 2^(t-3), root (2*j) ≡ target [MOD 2^t] := by
  let K := t-3
  have hK : K+3 = t := by dsimp [K]; omega
  let M := 2^t
  let au : (ZMod M)ˣ := ZMod.unitOfCoprime 8035
    ((by decide : Nat.Coprime 8035 2).pow_right t)
  let z : ZMod M := (↑(au⁻¹) : ZMod M) * ((target : ZMod M) - 11645)
  have hau : (au : ZMod M) = (8035 : ZMod M) := by simp [au]
  have hz : (8035 : ZMod M) * z + 11645 = (target : ZMod M) := by
    rw [← hau]
    dsimp [z]
    calc
      (au : ZMod M) * ((↑(au⁻¹) : ZMod M) * ((target : ZMod M) - 11645)) + 11645 =
          ((au : ZMod M) * (↑(au⁻¹) : ZMod M)) * ((target : ZMod M) - 11645) + 11645 := by ring
      _ = (target : ZMod M) := by simp
  have hzmod : 8035*z.val + 11645 ≡ target [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hz
  have h8M : 8 ∣ M := by
    dsimp [M]
    exact Nat.pow_dvd_pow 2 ht
  have hz8 := hzmod.of_dvd h8M
  have hzval8 : z.val % 8 = 1 := by
    change (8035*z.val+11645)%8 = target%8 at hz8
    rw [h8] at hz8
    rw [Nat.add_mod, Nat.mul_mod] at hz8
    norm_num at hz8
    omega
  obtain ⟨j, hj, hpow⟩ := nine_reaches_one_mod_eight K z.val hzval8
  have hm : 3^(2*j) ≡ z.val [MOD M] := by
    change (3^(2*j)) % M = z.val % M
    rw [show 3^(2*j) = (9:ℕ)^j by rw [pow_mul]; norm_num]
    simpa [M, hK] using hpow
  refine ⟨j, ?_, ?_⟩
  · simpa [K] using hj
  · change 8035*3^(2*j)+11645 ≡ target [MOD M]
    exact (hm.mul_left 8035 |>.add_right 11645).trans hzmod


/-- The root can be put in any desired multiple-of-eight residue class,
with exponent bounded by one complete period plus 18. -/
lemma bounded_root_congruence (n s r : ℕ) (hn : 6 ≤ n) (hs : 1 ≤ s) :
    ∃ k, 18 ≤ k ∧ k < 18 + 2*2^(n+s-3) ∧
      root k ≡ 2^n*r [MOD 2^(n+s)] := by
  let t := n+s
  let T := 2*2^(t-3)
  change ∃ k, 18 ≤ k ∧ k < 18+T ∧ root k ≡ 2^n*r [MOD 2^t]
  have ht : 7 ≤ t := by dsimp [t]; omega
  have h8div : 8 ∣ (2:ℕ)^n := by
    exact Nat.pow_dvd_pow 2 (show 3 ≤ n by omega)
  have htarget : (2^n*r)%8 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h8div r)
  obtain ⟨j, hj, hroot⟩ := root_hits_eight_multiples t (2^n*r) (by omega) htarget
  have hTlarge : 32 ≤ T := by
    have hh : (2:ℕ)^4 ≤ 2^(t-3) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [T]; norm_num at hh; omega
  have hjT : 2*j < T := by dsimp [T]; omega
  have ht3 : t-3+3 = t := by omega
  have hone : 1 < (2:ℕ)^t := one_lt_pow₀ (by decide) (by omega)
  have hper : 3^T ≡ 1 [MOD 2^t] := by
    change 3^T % 2^t = 1 % 2^t
    rw [Nat.mod_eq_of_lt hone]
    simpa [T, ht3] using three_period (t-3)
  have hrootper (e : ℕ) : root (e+T) ≡ root e [MOD 2^t] := by
    have hp : 3^(e+T) ≡ 3^e [MOD 2^t] := by
      simpa only [pow_add, mul_one] using hper.mul_left (3^e)
    change 8035*3^(e+T)+11645 ≡ 8035*3^e+11645 [MOD 2^t]
    exact (hp.mul_left 8035).add_right 11645
  by_cases hsmall : 2*j < 18
  · refine ⟨2*j+T, by omega, by omega, ?_⟩
    exact (hrootper (2*j)).trans hroot
  · refine ⟨2*j, by omega, by omega, ?_⟩
    exact hroot


lemma five_dvd_root (k : ℕ) : 5 ∣ root k := by
  dsimp [root]
  exact dvd_add (dvd_mul_of_dvd_left (by decide : 5 ∣ 8035) _) (by decide)

/-- The permitted words are never powers of two. -/
theorem word_not_power_two (k : ℕ) : ¬ (word k).isPowerOfTwo := by
  have h5 : 5 ∣ word k := by
    dsimp [word]
    exact dvd_pow (five_dvd_root k) (by decide)
  rintro ⟨e, he⟩
  rw [he] at h5
  have h : 5 ∣ (2:ℕ) := Nat.Prime.dvd_of_dvd_pow (by decide) h5
  norm_num at h

lemma word_mod_three (k : ℕ) (hk : 18 ≤ k) : word k % 3 = 1 := by
  have hd : 3 ∣ 3^k := dvd_pow_self 3 (by omega)
  simp [word_split, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hd]

/-- Exact 2-adic order and any prescribed odd root residue; the odd
cofactor still contains a fixed factor 5. -/
theorem root_factorization (n s r : ℕ) (hn : 6 ≤ n) (hs : 1 ≤ s)
    (hr : r % 2 = 1) :
    ∃ k u, 18 ≤ k ∧ k < 18 + 2*2^(n+s-3) ∧
      root k = 2^n*u ∧ u ≡ r [MOD 2^s] ∧ 0 < u ∧ ¬ 2 ∣ u ∧ 5 ∣ u := by
  obtain ⟨k, hk, hkbound, hcong⟩ := bounded_root_congruence n s r hn hs
  have hdiv : 2^n ∣ root k := by
    have hsmall := hcong.of_dvd (Nat.pow_dvd_pow 2 (by omega : n ≤ n+s))
    have htarget : 2^n*r ≡ 0 [MOD 2^n] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    exact Nat.modEq_zero_iff_dvd.mp (hsmall.trans htarget)
  obtain ⟨u, hu⟩ := hdiv
  have hupos : 0 < u := by
    have hp := root_positive k
    rw [hu] at hp
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at hp
  have humod : u ≡ r [MOD 2^s] := by
    have hh : 2^n*u ≡ 2^n*r [MOD 2^n*2^s] := by
      simpa only [← pow_add, ← hu] using hcong
    exact Nat.ModEq.mul_left_cancel' (by positivity) hh
  have htwo : 2 ∣ 2^s := by
    exact Nat.pow_dvd_pow 2 (show 1 ≤ s by omega)
  have hu2 : u % 2 = 1 := by
    have hh := humod.of_dvd htwo
    change u%2 = r%2 at hh
    omega
  have huodd : ¬ 2 ∣ u := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  have h5root := five_dvd_root k
  rw [hu] at h5root
  have hcop : Nat.Coprime 5 (2^n) := (by decide : Nat.Coprime 5 2).pow_right n
  have h5u : 5 ∣ u := hcop.dvd_of_dvd_mul_left h5root
  exact ⟨k, u, hk, hkbound, hu, humod, hupos, huodd, h5u⟩


/-- Global square camouflage with controlled real height.  The root residue
`r` can be any odd class modulo `2^s`.  These are deliberately not pure powers. -/
theorem square_camouflage (n s r : ℕ) (hn : 6 ≤ n) (hs : 1 ≤ s)
    (hr : r % 2 = 1) :
    ∃ k u, Cantor (word k) ∧ (Nat.digits 3 (word k)).sum = 38 ∧
      (Nat.digits 3 (word k)).length ≤ 2^(n+s) ∧
      word k = 4^n*u^2 ∧ u ≡ r [MOD 2^s] ∧ 0 < u ∧ ¬ 2 ∣ u ∧ 5 ∣ u ∧
      padicValNat 2 (word k) = 2*n ∧ word k % 3 = 1 ∧
      ¬ (word k).isPowerOfTwo ∧
      (Nat.digits 3 (word k)).length^2 ≤ 4^s*4^n := by
  obtain ⟨k, u, hk, hkbound, hu, humod, hupos, huodd, h5u⟩ :=
    root_factorization n s r hn hs hr
  have hlarge : 51 ≤ (2:ℕ)^(n+s-1) := by
    calc
      51 ≤ (2:ℕ)^6 := by decide
      _ ≤ 2^(n+s-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hperiod : 2*(2*2^(n+s-3)) = (2:ℕ)^(n+s-1) := by
    calc
      2*(2*2^(n+s-3)) = (2:ℕ)^2*2^(n+s-3) := by norm_num; ring
      _ = 2^(2+(n+s-3)) := by rw [pow_add]
      _ = 2^(n+s-1) := by congr 1; omega
  have hnext : 2*(2:ℕ)^(n+s-1) = 2^(n+s) := by
    calc
      2*(2:ℕ)^(n+s-1) = 2^(1+(n+s-1)) := by rw [pow_add]; norm_num
      _ = 2^(n+s) := by congr 1; omega
  have hlength : (Nat.digits 3 (word k)).length ≤ 2^(n+s) := by
    rw [word_length k hk]
    omega
  have hpow2 : word k = 2^(2*n)*u^2 := by
    dsimp [word]
    rw [hu, mul_pow, ← pow_mul, Nat.mul_comm n 2]
  have hpow4 : word k = 4^n*u^2 := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]
    exact hpow2
  have hodd2 : ¬ 2 ∣ u^2 := by
    intro hd
    exact huodd (Nat.Prime.dvd_of_dvd_pow (by decide) hd)
  have hv : padicValNat 2 (word k) = 2*n := by
    rw [hpow2, padicValNat.mul (by positivity) (by positivity),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hodd2, add_zero]
  have hsqpow : ((2:ℕ)^(n+s))^2 = 4^s*4^n := by
    have aux (x : ℕ) : ((2:ℕ)^x)^2 = 4^x := by
      rw [← pow_mul, show x*2=2*x by omega, pow_mul]
      norm_num
    rw [pow_add, mul_pow, aux, aux, mul_comm]
  have hsquare : (Nat.digits 3 (word k)).length^2 ≤ 4^s*4^n := by
    simpa only [hsqpow] using Nat.pow_le_pow_left hlength 2
  exact ⟨k, u, word_cantor k hk, word_digit_sum k hk, hlength, hpow4,
    humod, hupos, huodd, h5u, hv, word_mod_three k hk, word_not_power_two k,
    hsquare⟩


/-- An unbounded family in the unit-one, even-valuation, perfect-square
sector, with exactly 38 ones and a quadratic two-part/length obstruction. -/
theorem arbitrarily_large_quadratic_square_obstruction (cutoff : ℕ) :
    ∃ x n u : ℕ, cutoff < x ∧ Cantor x ∧ (Nat.digits 3 x).sum = 38 ∧
      x = 4^n*u^2 ∧ 0 < u ∧ ¬ 2 ∣ u ∧ 5 ∣ u ∧
      padicValNat 2 x = 2*n ∧ x % 3 = 1 ∧ ¬ x.isPowerOfTwo ∧
      (Nat.digits 3 x).length^2 ≤ 4*4^n := by
  let n := cutoff+6
  obtain ⟨k, u, hc, hsum, hlen, heq, humod, hupos, huodd, h5,
    hv, hthree, hnot, hsquare⟩ := square_camouflage n 1 1 (by dsimp [n]; omega)
      (by decide) (by decide)
  have hlt : cutoff < 4^n := by
    have hh : n < (4:ℕ)^n := Nat.lt_pow_self (by decide)
    dsimp [n] at hh ⊢
    omega
  have hlower : 4^n ≤ word k := by
    rw [heq]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨word k, n, u, hlt.trans_le hlower, hc, hsum, heq,
    hupos, huodd, h5, hv, hthree, hnot, ?_⟩
  simpa using hsquare

#print axioms word_cantor
#print axioms word_digit_sum
#print axioms word_length
#print axioms root_factorization
#print axioms square_camouflage
#print axioms arbitrarily_large_quadratic_square_obstruction

end Erdos406SquareCamouflage
