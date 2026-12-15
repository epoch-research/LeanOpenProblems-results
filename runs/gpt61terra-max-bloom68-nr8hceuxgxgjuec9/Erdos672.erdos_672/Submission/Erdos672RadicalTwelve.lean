import Submission.Erdos672SecondNormalized
import Submission.ConcordantDescent
import Mathlib.Tactic

/-!
# Sparse reciprocal obstructions under a radical-times-12 anchor

Only offsets dividing 12 are needed.  If an anchor is divisible by 8, 9,
and every prime below the length, their normalized off-center terms are
perfect powers whenever the whole product is.  This is much weaker than
requiring the anchor to be divisible by the lcm of *all* index gaps.

The even-power endpoint obstruction uses the kernel-checked four-squares
result in `ConcordantDescent`.  For odd powers the no-three-powers input is
stated as an explicit hypothesis, never installed as an axiom.
-/

open scoped BigOperators
namespace Erdos672RadicalTwelve

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem val_two_twelve : padicValNat 2 12 = 2 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num)
  · norm_num [Nat.dvd_iff_mod_eq_zero]
  · norm_num [Nat.dvd_iff_mod_eq_zero]

theorem val_three_twelve : padicValNat 3 12 = 1 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num)
  · norm_num [Nat.dvd_iff_mod_eq_zero]
  · norm_num [Nat.dvd_iff_mod_eq_zero]

/-- The valuation of every nonzero divisor of 12 is dominated at a
radical-times-12 anchor. -/
theorem valuation_distance_lt_anchor {n d p i j : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpA : p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d)
    (hij : i ≠ j) (hs : Nat.dist i j ∣ 12) :
    padicValNat p (Nat.dist i j) < padicValNat p (n+j*d) := by
  let : Fact p.Prime := ⟨hp⟩
  have hdist : 0 < Nat.dist i j := Nat.dist_pos_of_ne hij
  have hA : n+j*d ≠ 0 := by omega
  have hvpos : 1 ≤ padicValNat p (n+j*d) := one_le_padicValNat_of_dvd hA hpA
  have hvle : padicValNat p (Nat.dist i j) ≤ padicValNat p 12 := by
    have hh := ((Nat.factorization_le_iff_dvd hdist.ne' (by norm_num : 12 ≠ 0)).mpr hs) p
    simpa only [Nat.factorization_def _ hp] using hh
  by_cases h2 : p=2
  · subst p
    have hvA : 3 ≤ padicValNat 2 (n+j*d) :=
      (padicValNat_dvd_iff_le hA).mp (by simpa using h8 : (2 : ℕ)^3 ∣ n+j*d)
    rw [val_two_twelve] at hvle
    omega
  by_cases h3 : p=3
  · subst p
    have hvA : 2 ≤ padicValNat 3 (n+j*d) :=
      (padicValNat_dvd_iff_le hA).mp (by simpa using h9 : (3 : ℕ)^2 ∣ n+j*d)
    rw [val_three_twelve] at hvle
    omega
  · have hnot : ¬p ∣ 12 := by
      intro hdv
      have hple : p ≤ 12 := Nat.le_of_dvd (by norm_num) hdv
      interval_cases p
      all_goals try { norm_num at hp }
      all_goals norm_num at *
    have hv12 : padicValNat p 12 = 0 := padicValNat.eq_zero_of_not_dvd hnot
    rw [hv12] at hvle
    omega

/-- An offset dividing 12 has a normalized factor which is a perfect power
if the full product is one. -/
theorem normalized_divisor_twelve_is_power {n d k l z i j m : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 0 < k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = z^l)
    (hi : i < k) (hj : j < k) (hij : i ≠ j) (hs : Nat.dist i j ∣ 12)
    (hm : 0 < m) (hfactor : n+i*d = Nat.dist i j*m) : ∃ r : ℕ, m = r^l := by
  apply Erdos672FactorialSecond.exists_power_of_prime_valuations hm.ne'
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  have hdist : 0 < Nat.dist i j := Nat.dist_pos_of_ne hij
  by_cases hpk : p < k
  · have hpA := hprime p hp hpk
    have hpnd := Erdos672AnchorCut.prime_not_step_of_term hcop hp hpA
    have hvlt := valuation_distance_lt_anchor hn hp hpA h8 h9 hij hs
    have hrow := Erdos672FactorialSecond.off_center_of_distance_lt hn hd hp hpnd hij hvlt
    rw [hfactor, padicValNat.mul hdist.ne' hm.ne'] at hrow
    have hv : padicValNat p m = 0 := by omega
    rw [hv]
    exact dvd_zero l
  · have hdistlt : Nat.dist i j < p := by unfold Nat.dist; omega
    have hvdist : padicValNat p (Nat.dist i j) = 0 :=
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hdist hdistlt)
    have h := Erdos672PrimeRows.large_prime_exponent_dvd_of_power
      hn hk hcop hp (by omega : k ≤ p) hprod hi
    rw [hfactor, padicValNat.mul hdist.ne' hm.ne', hvdist, Nat.zero_add] at h
    exact h

/-- Divisibility of an anchor propagates to an offset whose distance is the
divisor. -/
theorem distance_dvd_term {n d i j s : ℕ}
    (hsA : s ∣ n+j*d) (hdist : Nat.dist i j = s) : s ∣ n+i*d := by
  have hcast : (i : ZMod s) = (j : ZMod s) :=
    Erdos672SecondNormalized.cast_eq_of_dist i j s hdist
  have hzero : ((n+j*d : ℕ) : ZMod s) = 0 :=
    (ZMod.natCast_eq_zero_iff (n+j*d) s).mpr hsA
  apply (ZMod.natCast_eq_zero_iff (n+i*d) s).mp
  simp only [Nat.cast_add, Nat.cast_mul] at hzero ⊢
  rw [hcast]
  exact hzero

/-- Convenient root-extraction form for any nonzero offset dividing 12. -/
theorem offset_power {n d k l z i j s : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 0 < k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = z^l)
    (hi : i < k) (hj : j < k) (hspos : 0 < s)
    (hdist : Nat.dist i j = s) (hs12 : s ∣ 12) (hsA : s ∣ n+j*d) :
    ∃ r : ℕ, n+i*d = s*r^l := by
  have hij : i ≠ j := by
    intro heq
    subst i
    simp at hdist
    omega
  have hdiv : s ∣ n+i*d := distance_dvd_term hsA hdist
  let m := (n+i*d)/s
  have hfactor : n+i*d = s*m := by
    dsimp [m]
    exact (Nat.mul_div_cancel' hdiv).symm
  have hm : 0 < m := Nat.pos_of_mul_pos_left (by rw [← hfactor]; omega)
  have hfactor' : n+i*d = Nat.dist i j*m := by rw [hdist]; exact hfactor
  have hsdist : Nat.dist i j ∣ 12 := by rw [hdist]; exact hs12
  obtain ⟨r, hr⟩ := normalized_divisor_twelve_is_power hn hd hcop hk hprime h8 h9
    hprod hi hj hij hsdist hm hfactor'
  exact ⟨r, by rw [hfactor, hr]⟩

theorem anchor_twelve_dvd {n d j : ℕ} (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d) :
    12 ∣ n+j*d := by
  have h4 : 4 ∣ n+j*d := dvd_trans (by norm_num : 4 ∣ 8) h8
  have h3 : 3 ∣ n+j*d := dvd_trans (by norm_num : 3 ∣ 9) h9
  have hh := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3) h4 h3
  norm_num at hh ⊢
  exact hh

/-- An available positive offset dividing 12 has an exact reciprocal-power
representation. -/
theorem right_offset_power {n d k j l z s : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 0 < k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = z^l)
    (hspos : 0 < s) (hs12 : s ∣ 12) (hroom : j+s < k) :
    ∃ r : ℕ, (n+j*d)+s*d = s*r^l := by
  have hj : j < k := by omega
  have hdist : Nat.dist (j+s) j = s := by unfold Nat.dist; omega
  have hsA : s ∣ n+j*d := dvd_trans hs12 (anchor_twelve_dvd h8 h9)
  obtain ⟨r, hr⟩ := offset_power hn hd hcop hk hprime h8 h9 hprod
    (i:=j+s) (j:=j) (s:=s) hroom hj hspos hdist hs12 hsA
  refine ⟨r, ?_⟩
  calc
    (n+j*d)+s*d = n+(j+s)*d := by ring
    _ = s*r^l := hr

/-- The corresponding exact representation on the negative side. -/
theorem left_offset_power {n d k j l z s : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 0 < k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d)
    (hprod : (∏ t ∈ Finset.range k, (n+t*d)) = z^l)
    (hj : j < k) (hspos : 0 < s) (hs12 : s ∣ 12) (hroom : s ≤ j) :
    ∃ r : ℕ, s*r^l+s*d = n+j*d := by
  have hi : j-s < k := by omega
  have hdist : Nat.dist (j-s) j = s := by unfold Nat.dist; omega
  have hsA : s ∣ n+j*d := dvd_trans hs12 (anchor_twelve_dvd h8 h9)
  obtain ⟨r, hr⟩ := offset_power hn hd hcop hk hprime h8 h9 hprod
    (i:=j-s) (j:=j) (s:=s) hi hj hspos hdist hs12 hsA
  have hidx : j-s+s = j := by omega
  refine ⟨r, ?_⟩
  calc
    s*r^l+s*d = (n+(j-s)*d)+s*d := by rw [hr]
    _ = n+(j-s+s)*d := by ring
    _ = n+j*d := by rw [hidx]

/-- Four reciprocal squares on the right force a contradiction by Fermat's
four-squares theorem. -/
theorem right_side_twelve_not_square {n d k j z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 0 < k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d) (hroom : j+12 < k) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^2 := by
  intro hprod
  obtain ⟨a, ha⟩ := right_offset_power hn hd hcop hk hprime h8 h9 hprod
    (s:=12) (by norm_num) (by norm_num) hroom
  obtain ⟨b, hb⟩ := right_offset_power hn hd hcop hk hprime h8 h9 hprod
    (s:=6) (by norm_num) (by norm_num) (by omega)
  obtain ⟨c, hc⟩ := right_offset_power hn hd hcop hk hprime h8 h9 hprod
    (s:=4) (by norm_num) (by norm_num) (by omega)
  obtain ⟨e, he⟩ := right_offset_power hn hd hcop hk hprime h8 h9 hprod
    (s:=3) (by norm_num) (by norm_num) (by omega)
  have hAP1 : a^2+c^2 = 2*b^2 := by nlinarith [ha, hb, hc]
  have hAP2 : b^2+e^2 = 2*c^2 := by nlinarith [hb, hc, he]
  have heq := ConcordantDescent.fermat_four_squares a b c e hAP1 hAP2
  nlinarith [ha, hb, heq]

/-- The same four-square obstruction on the left. -/
theorem left_side_twelve_not_square {n d k j z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 0 < k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d) (hj : j < k) (hroom : 12 ≤ j) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^2 := by
  intro hprod
  obtain ⟨a, ha⟩ := left_offset_power hn hd hcop hk hprime h8 h9 hprod hj
    (s:=12) (by norm_num) (by norm_num) hroom
  obtain ⟨b, hb⟩ := left_offset_power hn hd hcop hk hprime h8 h9 hprod hj
    (s:=6) (by norm_num) (by norm_num) (by omega)
  obtain ⟨c, hc⟩ := left_offset_power hn hd hcop hk hprime h8 h9 hprod hj
    (s:=4) (by norm_num) (by norm_num) (by omega)
  obtain ⟨e, he⟩ := left_offset_power hn hd hcop hk hprime h8 h9 hprod hj
    (s:=3) (by norm_num) (by norm_num) (by omega)
  have hAP1 : a^2+c^2 = 2*b^2 := by nlinarith [ha, hb, hc]
  have hAP2 : b^2+e^2 = 2*c^2 := by nlinarith [hb, hc, he]
  have heq := ConcordantDescent.fermat_four_squares a b c e hAP1 hAP2
  nlinarith [ha, hb, heq]

/-- At length at least 13, the radical-times-12 anchor excludes squares at
all indices, including the endpoints. -/
theorem radical_twelve_not_square {n d k j z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 13 ≤ k)
    (hj : j < k) (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^2 := by
  by_cases hfirst : j=0
  · apply right_side_twelve_not_square hn hd hcop (by omega) hprime h8 h9
    omega
  · by_cases hinterior : j+1 < k
    · apply Erdos672SecondNormalized.interior_radical_not_square hn hd hcop (by omega)
        (j:=j) (by omega) hinterior hprime
      exact dvd_trans (by norm_num : 4 ∣ 8) h8
    · apply left_side_twelve_not_square hn hd hcop (by omega) hprime h8 h9 hj
      omega

theorem radical_twelve_not_even_power {n d k j l z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 13 ≤ k)
    (hj : j < k) (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d) (heven : 2 ∣ l) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  obtain ⟨r, hr⟩ := heven
  apply radical_twelve_not_square hn hd hcop hk hj hprime h8 h9 (z:=z^r)
  have hpows : z^l = (z^r)^2 := by rw [hr, Nat.mul_comm 2 r, pow_mul]
  exact hprod.trans hpows

/-- Three reciprocal powers on a sufficiently long right side. -/
theorem right_side_six_no_power_of_no_three {n d k j l z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 0 < k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d) (hroom : j+6 < k)
    (hno : ∀ a b c : ℕ, 0 < a^l → a^l < b^l → a^l+c^l = 2*b^l → False) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  obtain ⟨a, ha⟩ := right_offset_power hn hd hcop hk hprime h8 h9 hprod
    (s:=6) (by norm_num) (by norm_num) hroom
  obtain ⟨b, hb⟩ := right_offset_power hn hd hcop hk hprime h8 h9 hprod
    (s:=3) (by norm_num) (by norm_num) (by omega)
  obtain ⟨c, hc⟩ := right_offset_power hn hd hcop hk hprime h8 h9 hprod
    (s:=2) (by norm_num) (by norm_num) (by omega)
  apply hno a b c
  · nlinarith [ha]
  · nlinarith [ha, hb]
  · nlinarith [ha, hb, hc]

/-- Three reciprocal powers on a sufficiently long left side. -/
theorem left_side_six_no_power_of_no_three {n d k j l z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 0 < k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d) (hj : j < k) (hroom : 6 ≤ j)
    (hno : ∀ a b c : ℕ, 0 < a^l → a^l < b^l → a^l+c^l = 2*b^l → False) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  obtain ⟨a, ha⟩ := left_offset_power hn hd hcop hk hprime h8 h9 hprod hj
    (s:=6) (by norm_num) (by norm_num) hroom
  obtain ⟨b, hb⟩ := left_offset_power hn hd hcop hk hprime h8 h9 hprod hj
    (s:=3) (by norm_num) (by norm_num) (by omega)
  obtain ⟨c, hc⟩ := left_offset_power hn hd hcop hk hprime h8 h9 hprod hj
    (s:=2) (by norm_num) (by norm_num) (by omega)
  have hidx : j-6+6 = j := by omega
  have hterm : (n+(j-6)*d)+6*d = n+j*d := by
    calc
      (n+(j-6)*d)+6*d = n+(j-6+6)*d := by ring
      _ = n+j*d := by rw [hidx]
  have hpos : 0 < n+(j-6)*d := by omega
  apply hno a b c
  · nlinarith [ha, hterm]
  · nlinarith [ha, hb]
  · nlinarith [ha, hb, hc]

/-- When both sides have four offsets, six normalized terms combine into
three positive powers in strict arithmetic progression. -/
theorem opposed_sides_four_no_power_of_no_three {n d k j l z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 0 < k)
    (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d) (hj : j < k)
    (hleft : 4 ≤ j) (hright : j+4 < k)
    (hno : ∀ a b c : ℕ, 0 < a^l → a^l < b^l → a^l+c^l = 2*b^l → False) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  obtain ⟨a, ha⟩ := left_offset_power hn hd hcop hk hprime h8 h9 hprod hj
    (s:=4) (by norm_num) (by norm_num) hleft
  obtain ⟨b, hb⟩ := left_offset_power hn hd hcop hk hprime h8 h9 hprod hj
    (s:=2) (by norm_num) (by norm_num) (by omega)
  obtain ⟨c, hc⟩ := left_offset_power hn hd hcop hk hprime h8 h9 hprod hj
    (s:=1) (by norm_num) (by norm_num) (by omega)
  obtain ⟨x, hx⟩ := right_offset_power hn hd hcop hk hprime h8 h9 hprod
    (s:=1) (by norm_num) (by norm_num) (by omega)
  obtain ⟨y, hy⟩ := right_offset_power hn hd hcop hk hprime h8 h9 hprod
    (s:=2) (by norm_num) (by norm_num) (by omega)
  obtain ⟨w, hw⟩ := right_offset_power hn hd hcop hk hprime h8 h9 hprod
    (s:=4) (by norm_num) (by norm_num) hright
  have hidx : j-4+4 = j := by omega
  have hterm : (n+(j-4)*d)+4*d = n+j*d := by
    calc
      (n+(j-4)*d)+4*d = n+(j-4+4)*d := by ring
      _ = n+j*d := by rw [hidx]
  have htermpos : 0 < n+(j-4)*d := by omega
  have hapos : 0 < a^l := by nlinarith [ha, hterm]
  have hxpos : 0 < x^l := by nlinarith [hx]
  let A : ℚ := ((n+j*d : ℕ) : ℚ)
  have hA : 0 < A := by
    dsimp [A]
    exact_mod_cast (show 0 < n+j*d by omega)
  have hdQ : 0 < (d : ℚ) := by exact_mod_cast hd
  have haQ : (a : ℚ)^l = A/4-(d : ℚ) := by
    have hh := congrArg (fun t : ℕ => (t : ℚ)) ha
    push_cast at hh
    dsimp [A]
    push_cast
    linarith
  have hbQ : (b : ℚ)^l = A/2-(d : ℚ) := by
    have hh := congrArg (fun t : ℕ => (t : ℚ)) hb
    push_cast at hh
    dsimp [A]
    push_cast
    linarith
  have hcQ : (c : ℚ)^l = A-(d : ℚ) := by
    have hh := congrArg (fun t : ℕ => (t : ℚ)) hc
    push_cast at hh
    dsimp [A]
    push_cast
    linarith
  have hxQ : (x : ℚ)^l = A+(d : ℚ) := by
    have hh := congrArg (fun t : ℕ => (t : ℚ)) hx
    push_cast at hh
    dsimp [A]
    push_cast
    linarith
  have hyQ : (y : ℚ)^l = A/2+(d : ℚ) := by
    have hh := congrArg (fun t : ℕ => (t : ℚ)) hy
    push_cast at hh
    dsimp [A]
    push_cast
    linarith
  have hwQ : (w : ℚ)^l = A/4+(d : ℚ) := by
    have hh := congrArg (fun t : ℕ => (t : ℚ)) hw
    push_cast at hh
    dsimp [A]
    push_cast
    linarith
  have hdiff : (a : ℚ)^l*(x : ℚ)^l+3*A*(d : ℚ)/4 =
      (b : ℚ)^l*(y : ℚ)^l := by
    rw [haQ, hxQ, hbQ, hyQ]
    ring
  have hAP : (a : ℚ)^l*(x : ℚ)^l+(c : ℚ)^l*(w : ℚ)^l =
      2*((b : ℚ)^l*(y : ℚ)^l) := by
    rw [haQ, hxQ, hcQ, hwQ, hbQ, hyQ]
    ring
  have hdiffpos : 0 < 3*A*(d : ℚ)/4 := by positivity
  have hltQ : (a : ℚ)^l*(x : ℚ)^l < (b : ℚ)^l*(y : ℚ)^l := by linarith
  have hlt : (a*x)^l < (b*y)^l := by
    have hh : (((a*x)^l : ℕ) : ℚ) < (((b*y)^l : ℕ) : ℚ) := by
      simpa only [Nat.cast_pow, Nat.cast_mul, mul_pow] using hltQ
    exact_mod_cast hh
  have hAPnat : (a*x)^l+(c*w)^l = 2*(b*y)^l := by
    have hh : ((((a*x)^l+(c*w)^l : ℕ) : ℚ)) = (((2*(b*y)^l : ℕ) : ℚ)) := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow] using hAP
    exact_mod_cast hh
  apply hno (a*x) (b*y) (c*w)
  · rw [mul_pow]
    exact mul_pos hapos hxpos
  · exact hlt
  · exact hAPnat

/-- Conditional all-anchor reduction for length at least 10.  Supplying the
no-three-powers theorem yields the odd-exponent obstruction. -/
theorem radical_twelve_no_power_of_no_three {n d k j l z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 10 ≤ k)
    (hj : j < k) (hprime : ∀ p, p.Prime → p < k → p ∣ n+j*d)
    (h8 : 8 ∣ n+j*d) (h9 : 9 ∣ n+j*d)
    (hno : ∀ a b c : ℕ, 0 < a^l → a^l < b^l → a^l+c^l = 2*b^l → False) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  by_cases hright : j+6 < k
  · exact right_side_six_no_power_of_no_three hn hd hcop (by omega) hprime h8 h9 hright hno
  · by_cases hleft : 6 ≤ j
    · exact left_side_six_no_power_of_no_three hn hd hcop (by omega) hprime h8 h9 hj hleft hno
    · apply opposed_sides_four_no_power_of_no_three hn hd hcop (by omega) hprime h8 h9 hj
      · omega
      · omega
      · exact hno

/-- A primitive length-110 example satisfying the radical-times-12 bound,
but not the old lcm/gap valuation bound. -/
def radicalRoot110 : ℕ := 1678409980907129617069656971232406858049983380

def radicalAnchor110 : ℕ :=
  2817060064008671205709465373551031632218789483555646737308321485370949084598538418276224400

def radicalN110 : ℕ :=
  2817060064008671205709465373551031632218789483555646737308321485370949084598538418276224345

def radicalF110 : ℕ := ∏ i ∈ Finset.range 110, (radicalN110+i*1)

theorem radical110_root_factorization :
    radicalRoot110 = 6*(2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59*61*
      67*71*73*79*83*89*97*101*103*107*109) := by
  norm_num [radicalRoot110]

theorem radical110_equalities :
    radicalAnchor110 = radicalRoot110^2 ∧ radicalN110+55*1 = radicalAnchor110 := by
  norm_num [radicalRoot110, radicalAnchor110, radicalN110]

theorem radical110_small_prime_squares (p : ℕ) (hp : p.Prime) (hpk : p < 110) :
    p^2 ∣ radicalAnchor110 := by
  interval_cases p
  all_goals try { norm_num at hp }
  all_goals norm_num [radicalAnchor110, Nat.dvd_iff_mod_eq_zero]

theorem radical110_val2 : padicValNat 2 radicalAnchor110 = 4 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num [radicalAnchor110])
  · norm_num [radicalAnchor110, Nat.dvd_iff_mod_eq_zero]
  · norm_num [radicalAnchor110, Nat.dvd_iff_mod_eq_zero]

theorem radical110_gap_fails : ¬ 55 < 2^(padicValNat 2 radicalAnchor110) := by
  rw [radical110_val2]
  norm_num

/-- At offset 16 the distance row actually fails, showing that the radical
example is outside the previous high-gap framework at this center. -/
theorem radical110_offset_16_val : padicValNat 2 (radicalN110+71*1) = 5 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num [radicalN110])
  · norm_num [radicalN110, Nat.dvd_iff_mod_eq_zero]
  · norm_num [radicalN110, Nat.dvd_iff_mod_eq_zero]

theorem radical110_not_square (z : ℕ) : radicalF110 ≠ z^2 := by
  have hanchor := radical110_equalities.2
  apply radical_twelve_not_square (n:=radicalN110) (d:=1) (k:=110) (j:=55)
    (by norm_num [radicalN110]) (by norm_num) (by norm_num [Nat.Coprime])
    (by norm_num) (by norm_num)
  · intro p hp hp110
    rw [hanchor]
    have hp2 : p ∣ p^2 := ⟨p, by ring⟩
    exact hp2.trans (radical110_small_prime_squares p hp hp110)
  · rw [hanchor]
    norm_num [radicalAnchor110, Nat.dvd_iff_mod_eq_zero]
  · rw [hanchor]
    norm_num [radicalAnchor110, Nat.dvd_iff_mod_eq_zero]

theorem radical110_product_positive : 0 < radicalF110 := by
  dsimp [radicalF110]
  apply Finset.prod_pos
  intro i hi
  have hn : 0 < radicalN110 := by norm_num [radicalN110]
  omega

/-- Exact 2-adic certificate for the unexpanded product. -/
theorem radical110_product_mod_two : radicalF110 % 2^110 = 2^109 := by
  rw [radicalF110, Finset.prod_nat_mod]
  norm_num [radicalN110, Finset.prod_range_succ]

theorem radical110_product_val_two : padicValNat 2 radicalF110 = 109 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) radical110_product_positive.ne'
  · apply (Nat.dvd_mod_iff (pow_dvd_pow 2 (by norm_num : 109 ≤ 110))).mp
    rw [radical110_product_mod_two]
  · intro hh
    have hmod := (Nat.dvd_mod_iff (dvd_refl (2^110))).mpr hh
    rw [radical110_product_mod_two] at hmod
    norm_num at hmod

theorem radical110_anchor_val109 : padicValNat 109 (radicalN110+55*1) = 2 := by
  apply Erdos672BalancedMixed.valuation_exact (by norm_num) (by norm_num [radicalN110])
  · norm_num [radicalN110, Nat.dvd_iff_mod_eq_zero]
  · norm_num [radicalN110, Nat.dvd_iff_mod_eq_zero]

theorem radical110_product_val109 : padicValNat 109 radicalF110 = 2 := by
  rw [radicalF110, Erdos672AnchorCut.ap_product_valuation
    (by norm_num [radicalN110]) (by norm_num : Nat.Prime 109)]
  exact Erdos672AnchorCut.valuation_sum_single (by norm_num [radicalN110]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    radical110_anchor_val109 (by norm_num)

theorem radical110_not_power (l z : ℕ) (hl : 1 < l) : radicalF110 ≠ z^l := by
  intro hprod
  have h2 := Erdos672AnchorCut.power_forces_sum_dvd (n:=radicalN110) (d:=1) (k:=110)
    (by norm_num [radicalN110]) (by norm_num : Nat.Prime 2) hprod
  have h109 := Erdos672AnchorCut.power_forces_sum_dvd (n:=radicalN110) (d:=1) (k:=110)
    (by norm_num [radicalN110]) (by norm_num : Nat.Prime 109) hprod
  have hd2 : l ∣ padicValNat 2 radicalF110 := by
    rw [radicalF110, Erdos672AnchorCut.ap_product_valuation
      (by norm_num [radicalN110]) (by norm_num : Nat.Prime 2)]
    exact h2
  have hd109 : l ∣ padicValNat 109 radicalF110 := by
    rw [radicalF110, Erdos672AnchorCut.ap_product_valuation
      (by norm_num [radicalN110]) (by norm_num : Nat.Prime 109)]
    exact h109
  rw [radical110_product_val_two] at hd2
  rw [radical110_product_val109] at hd109
  have h1 : l ∣ 1 := by
    have hg := Nat.dvd_gcd hd2 hd109
    norm_num at hg ⊢
    exact hg
  have hle : l ≤ 1 := Nat.le_of_dvd (by norm_num) h1
  omega

#print axioms radical110_root_factorization
#print axioms radical110_equalities
#print axioms radical110_small_prime_squares
#print axioms radical110_gap_fails
#print axioms radical110_offset_16_val
#print axioms radical110_not_square
#print axioms radical110_product_mod_two
#print axioms radical110_product_val_two
#print axioms radical110_product_val109
#print axioms radical110_not_power
#print axioms opposed_sides_four_no_power_of_no_three
#print axioms radical_twelve_no_power_of_no_three
#print axioms right_side_six_no_power_of_no_three
#print axioms left_side_six_no_power_of_no_three
#print axioms right_side_twelve_not_square
#print axioms left_side_twelve_not_square
#print axioms radical_twelve_not_square
#print axioms radical_twelve_not_even_power
#print axioms right_offset_power
#print axioms left_offset_power
#print axioms val_two_twelve
#print axioms val_three_twelve
#print axioms valuation_distance_lt_anchor
#print axioms normalized_divisor_twelve_is_power
#print axioms distance_dvd_term
#print axioms offset_power
#print axioms anchor_twelve_dvd

end Erdos672RadicalTwelve
