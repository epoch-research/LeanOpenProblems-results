import FormalConjecturesUtil

/-! # Integer scales for the sampled-reservoir argument in an expanding graph -/

namespace Erdos184.CFSNum

/-- The expansion parameter `s` is within a factor `A` of the order `n`.
The allowance in the last power is for the sample and for routing waste. -/
structure Setup (n A s : ℕ) : Prop where
  largeA : 64 ≤ A
  log_le : n.log2 + 1 ≤ A
  near : n ≤ A * s
  largeN : A ^ 1000 ≤ n

variable {n A s : ℕ} (h : Setup n A s)

abbrev q (n A d : ℕ) := n / A ^ d

omit h in
theorem mult_q {n A : ℕ} (hA : 0 < A) (d e : ℕ) :
    A ^ e * q n A (d + e) ≤ q n A d := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hA)).2
  simpa only [q,pow_add,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
    Nat.div_mul_le_self n (A^(d+e))

omit h in
theorem pow_le_q {n A : ℕ} (hA : 0 < A) {d e : ℕ} (hm : A^(d+e) ≤ n) :
    A^e ≤ q n A d := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hA)).2
  rwa [Nat.mul_comm,←pow_add]

omit h in
theorem q_pos {n A : ℕ} (hA : 0 < A) {d : ℕ} (hd : A^d ≤ n) : 0 < q n A d := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hA)).2
  simpa using hd

omit h in
theorem q_round {n A : ℕ} (hA : 0 < A) {d : ℕ} (hd : A^d ≤ n) :
    n ≤ q n A d * (2*A^d) := by
  have hp := Nat.pow_pos hA (n:=d)
  have hq := q_pos hA hd
  change 0 < n / A^d at hq
  have hm := Nat.mod_lt n hp
  have hc := Nat.div_add_mod n (A^d)
  have hbound : A^d ≤ A^d * (n / A^d) := by
    simpa using Nat.mul_le_mul_left (A^d) hq
  unfold q
  calc n ≤ A^d * (n/A^d) + A^d := by omega
       _ ≤ A^d * (n/A^d) + A^d * (n/A^d) := Nat.add_le_add_left hbound _
       _ = _ := by ring

omit h in
theorem div_q_le {n A : ℕ} (hA : 0 < A) {d : ℕ} (hd : A^d ≤ n) :
    n / q n A d ≤ 2*A^d := Nat.div_le_of_le_mul (q_round hA hd)

include h in
theorem a_pos : 0 < A := by have := h.largeA; omega

include h in
theorem cap {d : ℕ} (hd : d ≤ 1000) : A^d ≤ n :=
  (Nat.pow_le_pow_right (a_pos h) hd).trans h.largeN

include h in
theorem pow_q {d e : ℕ} (hd : d+e ≤ 1000) : A^e ≤ q n A d :=
  pow_le_q (a_pos h) (cap h hd)

abbrev candidate (n A : ℕ) := q n A 4
abbrev sampleHits (n A : ℕ) := q n A 12
abbrev routeLimit (A : ℕ) := A ^ 5
abbrev loadCap (n A : ℕ) := q n A 20
abbrev forbCap (n A : ℕ) := q n A 18

include h in
theorem candidate_le_expand : candidate n A * A^3 ≤ s := by
  apply Nat.le_of_mul_le_mul_right _ (a_pos h)
  calc candidate n A * A^3 * A = (n / A^4) * A^4 := by ring
       _ ≤ n := Nat.div_mul_le_self ..
       _ ≤ s*A := by simpa [Nat.mul_comm] using h.near

include h in
theorem candidate_le_expand' : candidate n A ≤ s := by
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (a_pos h))).trans (candidate_le_expand h)

include h in
theorem candidate_gap : 4 * candidate n A * n ≤ s*s := by
  calc 4 * candidate n A * n ≤ 4 * candidate n A * (A*s) := Nat.mul_le_mul_left _ h.near
       _ = (candidate n A * (4*A))*s := by ring
       _ ≤ (candidate n A * A^3)*s := by
           apply Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
           have ha := h.largeA
           have h4 : 4 ≤ A^2 := by nlinarith [Nat.mul_le_mul ha ha]
           simpa [pow_succ] using Nat.mul_le_mul_right A h4
       _ ≤ _ := Nat.mul_le_mul_right _ (candidate_le_expand h)

include h in
theorem candidate_pos : 0 < candidate n A := q_pos (a_pos h) (cap h (by decide))

include h in
theorem load_pos : 0 < loadCap n A := q_pos (a_pos h) (cap h (by decide))

include h in
theorem level_limit : n / candidate n A + 4 ≤ routeLimit A := by
  have hq := div_q_le (a_pos h) (cap h (d:=4) (by decide))
  have h4 := Nat.pow_le_pow_left h.largeA 4
  norm_num at h4
  have h3 := Nat.mul_le_mul_left (A^4) h.largeA
  rw [←pow_succ] at h3
  change n / q n A 4 + 4 ≤ A^5
  change A^4 * 64 ≤ A^5 at h3
  omega

include h in
theorem hits_small : sampleHits n A * A^8 ≤ candidate n A := by
  simpa [Nat.mul_comm] using mult_q (n:=n) (a_pos h) 4 8

include h in
theorem load_tiny : loadCap n A * A^2 ≤ forbCap n A := by
  simpa [Nat.mul_comm] using mult_q (n:=n) (a_pos h) 18 2

include h in
theorem forb_tiny : forbCap n A * A^6 ≤ sampleHits n A := by
  simpa [Nat.mul_comm] using mult_q (n:=n) (a_pos h) 12 6

include h in
theorem forb_big : A^100 ≤ forbCap n A := pow_q h (by decide)

include h in
theorem demand_div_load : 6*n*routeLimit A / loadCap n A ≤ 12*A^25 := by
  apply Nat.div_le_of_le_mul
  calc 6*n*routeLimit A ≤ 6*(loadCap n A * (2*A^20))*routeLimit A := by
         apply Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
         exact q_round (a_pos h) (cap h (by decide))
       _ = _ := by unfold routeLimit; ring

include h in
theorem saturation_ok : 6*n*routeLimit A/loadCap n A + routeLimit A + 10 ≤ forbCap n A := by
  have ha := h.largeA
  have h1 := Nat.pow_le_pow_right (a_pos h) (by decide : 5 ≤ 25)
  have h2 := Nat.pow_le_pow_right (a_pos h) (by decide : 26 ≤ 100)
  have h3 := Nat.mul_le_mul_left (A^25) ha
  rw [←pow_succ] at h3
  have h4 := Nat.one_le_pow 25 A (a_pos h)
  have := demand_div_load h
  have := forb_big h
  unfold routeLimit at *
  change A^25 * 64 ≤ A^26 at h3
  omega

include h in
theorem oracle_room : 3 * (2*loadCap n A+10) + 2*forbCap n A + 10 < sampleHits n A := by
  have h1 := Nat.pow_le_pow_left h.largeA 2
  have h2 := Nat.pow_le_pow_left h.largeA 6
  norm_num at h1 h2
  have h3 := Nat.mul_le_mul_left (loadCap n A) h1
  have h4 := Nat.mul_le_mul_left (forbCap n A) h2
  have := load_tiny h
  have := forb_tiny h
  have := load_pos h
  omega

abbrev sampleBase (n A : ℕ) := q n A 5

include h in
theorem sampleBase_pos : 0 < sampleBase n A := q_pos (a_pos h) (cap h (by decide))

include h in
theorem sample_gap : sampleBase n A + sampleHits n A ≤ candidate n A := by
  have h1 := mult_q (n:=n) (a_pos h) 4 1
  have h2 := mult_q (n:=n) (a_pos h) 5 7
  change A^1 * sampleBase n A ≤ candidate n A at h1
  change A^7 * sampleHits n A ≤ sampleBase n A at h2
  rw [pow_one] at h1
  have h3 : sampleHits n A ≤ A^7 * sampleHits n A :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (a_pos h))
  have h4 := Nat.mul_le_mul_right (sampleBase n A) h.largeA
  omega

include h in
theorem log_square : (n*n).log2 + 1 ≤ 2*A := by
  have h1 : n < 2^A := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le <|
    Nat.pow_le_pow_right (by decide) (by simpa [Nat.log2_eq_log_two] using h.log_le)
  have hn : 0 < n := (Nat.pow_pos (a_pos h)).trans_le h.largeN
  rw [Nat.log2_eq_log_two]
  apply (Nat.log_lt_iff_lt_pow (by decide) (Nat.mul_pos hn hn).ne').2
  simpa only [two_mul,pow_add] using Nat.mul_lt_mul_of_lt_of_lt h1 h1

include h in
theorem reservoir_size : sampleHits n A * ((n/sampleBase n A + 1) * ((n*n).log2 + 1)) ≤ n/A := by
  have h1 := div_q_le (a_pos h) (cap h (d:=5) (by decide))
  have ha5 := Nat.pow_pos (n:=5) (a_pos h)
  have h2 : n/sampleBase n A + 1 ≤ 3*A^5 := by change n/q n A 5 + 1 ≤ _; omega
  have h3 : 6 * A^6 ≤ A^11 := by
    have ha := h.largeA
    have ha' := Nat.pow_le_pow_right (a_pos h) (by decide : 1 ≤ 5)
    rw [pow_one] at ha'
    calc 6 * A^6 ≤ A^5 * A^6 := Nat.mul_le_mul_right _ (by omega)
         _ = A^11 := by ring
  calc sampleHits n A * ((n/sampleBase n A + 1) * ((n*n).log2 + 1))
      ≤ sampleHits n A * ((3*A^5) * (2*A)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 (log_square h))
    _ = (6*A^6) * sampleHits n A := by ring
    _ ≤ A^11 * sampleHits n A := Nat.mul_le_mul_right _ h3
    _ ≤ n/A := by simpa only [q,pow_one] using mult_q (n:=n) (a_pos h) 1 11

/-- Re-express the global large-denominator condition on the order of the actual core.
Enlarging the denominator by 4 allows expansion loss approaching a factor 4. -/
theorem of_global {c N A sc : ℕ} (ha : 64 ≤ A) (hlog : N.log2+1 ≤ A)
    (hcN : c ≤ N) (hNc : N ≤ A*c) (hexp : c ≤ (4*A)*sc) (hc : A^2002 ≤ N) :
    Setup c (4*A) sc := by
  have han : 0 < A := by omega
  refine ⟨by omega,?_,hexp,?_⟩
  · have hlog' := Nat.log_monotone (b:=2) hcN
    rw [←Nat.log2_eq_log_two, ←Nat.log2_eq_log_two] at hlog'
    omega
  · have hA : 4*A ≤ A^2 := by simpa [pow_two] using Nat.mul_le_mul_right A (show 4 ≤ A by omega)
    calc (4*A)^1000 ≤ (A^2)^1000 := Nat.pow_le_pow_left hA 1000
         _ = A^2000 := by rw [←pow_mul]
         _ ≤ c := by
           apply Nat.le_of_mul_le_mul_left _ han
           calc A * A^2000 = A^2001 := by rw [←pow_succ']
                _ ≤ A^2002 := Nat.pow_le_pow_right han (by decide)
                _ ≤ _ := hc.trans hNc

end Erdos184.CFSNum
