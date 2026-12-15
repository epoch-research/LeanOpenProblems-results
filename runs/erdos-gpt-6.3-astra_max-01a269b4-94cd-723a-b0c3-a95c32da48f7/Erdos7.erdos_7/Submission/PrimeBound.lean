import Submission.Cost

/-!
# An explicit upper bound for the pair sum on primes at least 5

The suffix beginning at `n` is bounded by `cap n`. For large `n` the
bound is `8 / denom n`, where the denominator advances by at least 24 on
integers coprime to 2310 and stays at most `5*n`. Below 2310 we check a
finite recurrence, rounding upwards to the next multiple of 10^(-10).
-/

namespace Erdos7.Pairs

open Finset

section Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000

private def wheel (n : ℕ) : Bool :=
 n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0

private def small (n : ℕ) : Bool :=
  (n == 5 || n == 7 || n == 11 || n == 13 || n == 17 || n == 19 || n == 23) ||
  (wheel n && n % 13 != 0 && n % 17 != 0 && n % 19 != 0 && n % 23 != 0)

private def smallstep (n c : ℕ) := if small n then
  c + (20 * (3*n-1)*c + 25 * 10^10) / (16 * (n-1)^2) + 1 else c

private def feed : ℕ → ℕ
 | 0 => 8*10^10/11486 + 1
 | j+1 => smallstep (2309-j) (feed j)

private def wtick : ℕ → ℕ
  | 0 => 0
  | j+1 => wtick j + (if wheel j then 24 else 0)

private def check : ℕ → Bool
  | 0 => true
  | j+1 => check j && (wtick (j+1) ≤ 5*(j+1)+64)

private lemma wtick_total : wtick 2310 = 11520 := by decide +kernel
private lemma checks : check 2310 = true := by decide +kernel
private lemma first : feed 2305 < 10^10 := by decide +kernel

end Table

private lemma tick_check (m : ℕ) (hm : check m = true) (k : ℕ) (hk : k ≤ m) :
    wtick k ≤ 5*k+64 := by
  induction m with
  | zero => simp [show k = 0 by omega, wtick]
  | succ m ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hk.eq_or_lt with h|h
    · exact h.symm ▸ hm.2
    exact ih hm.1 (by omega)

private def denom (n : ℕ) := 11550*(n/2310) + wtick (n%2310) - 64

private lemma denom_bounds (n : ℕ) (hn : 2310 ≤ n) :
    0 < denom n ∧ denom n ≤ 5*n := by
  have := tick_check _ checks (n%2310) (by omega)
  unfold denom
  omega

private lemma denom_step (n : ℕ) :
    11550*(n/2310) + wtick (n%2310+1) - 64 ≤ denom (n+1) := by
  unfold denom
  by_cases h : n % 2310 + 1 = 2310
  · rw [h, wtick_total, show (n+1)%2310 = 0 by omega, wtick]
    omega
  · rw [show (n+1)%2310 = n%2310+1 by omega]
    omega

private lemma denom_mono (n : ℕ) : denom n ≤ denom (n+1) := by
  apply le_trans _ (denom_step n)
  unfold denom
  rw [wtick]
  omega

private lemma mod_ne {n d : ℕ} (hp : Nat.Prime n) (hd : 2 ≤ d) (hlt : d < n) :
    n % d ≠ 0 := fun h ↦ (Nat.prime_def_lt'.mp hp).2 d hd hlt (Nat.dvd_of_mod_eq_zero h)

private lemma wheel_prime {n : ℕ} (hp : Nat.Prime n) (hn : 11 < n) : wheel n := by
  simp only [wheel, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> exact mod_ne hp (by decide) (by omega)

private lemma denom_prime {n : ℕ} (hp : Nat.Prime n) (hn : 2310 ≤ n) :
    denom n + 24 ≤ denom (n+1) := by
  apply le_trans _ (denom_step n)
  have hm : wheel (n%2310) = true := by
    unfold wheel
    rw [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 2310),
        Nat.mod_mod_of_dvd n (by decide : 3 ∣ 2310),
        Nat.mod_mod_of_dvd n (by decide : 5 ∣ 2310),
        Nat.mod_mod_of_dvd n (by decide : 7 ∣ 2310),
        Nat.mod_mod_of_dvd n (by decide : 11 ∣ 2310)]
    exact wheel_prime hp (by omega)
  unfold denom
  rw [wtick, if_pos hm]
  omega

private lemma small_prime {n : ℕ} (hp : Nat.Prime n) (hn : 5 ≤ n) : small n := by
  by_cases h : n ≤ 23
  · interval_cases n <;> revert hp <;> decide
  simp only [small, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne]
  right
  exact ⟨⟨⟨⟨wheel_prime hp (by omega), mod_ne hp (by decide) (by omega)⟩,
    mod_ne hp (by decide) (by omega)⟩, mod_ne hp (by decide) (by omega)⟩,
    mod_ne hp (by decide) (by omega)⟩

private lemma tail_calc {n x : ℕ} (hn : 2310 ≤ n) (hx : 0 < x) (hx' : x ≤ 5*n) :
    loss n + growth n * (8 / ((x : ℚ) + 24)) ≤ 8 / (x : ℚ) := by
  have hn' : (2310 : ℚ) ≤ n := by exact_mod_cast hn
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx
  have hle : (x : ℚ) ≤ 5*n := by exact_mod_cast hx'
  have hq : 0 < (n : ℚ)-1 := by linarith
  have h1 : (x : ℚ)*(x+24) ≤ (5*n : ℚ)*(5*n+24) :=
    mul_le_mul hle (by linarith) (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hle (show 0 ≤ (3 : ℚ)*n-1 by linarith)
  unfold loss growth
  field_simp
  nlinarith

private lemma small_calc {n c : ℕ} (hn : 5 ≤ n) (hp : Nat.Prime n) :
    loss n + growth n * ((c : ℚ)/10^10) ≤ (smallstep n c : ℚ) / 10^10 := by
  have hn' : (5 : ℚ) ≤ n := by exact_mod_cast hn
  have hq : 0 < (n : ℚ)-1 := by linarith
  let D := 16 * (n-1)^2
  let T := 20 * (3*n-1)*c + 25 * 10^10
  have h1 : 0 < D := by
    have : 0 < n - 1 := by omega
    unfold D
    positivity
  have h2 := Nat.lt_mul_div_succ T h1
  have h3 : (20 * (3*(n:ℚ)-1)*c + 25*10^10) <
      16*((n : ℚ)-1)^2 * ((↑(T / D) : ℚ)+1) := by
    have h' : (T:ℚ) < (D:ℚ)*((↑(T/D) : ℚ)+1) := by exact_mod_cast h2
    push_cast [T, D, Nat.cast_sub (show 1 ≤ 3*n by omega), Nat.cast_sub (show 1 ≤ n by omega)] at h'
    norm_num [T,D] at h' ⊢
    exact h'
  unfold loss growth smallstep
  rw [if_pos (small_prime hp hn)]
  change _ ≤ ((↑(c + T/D + 1) : ℚ) / 10^10)
  push_cast
  field_simp
  nlinarith


private def cap (n : ℕ) : ℚ := if n < 2310 then (feed (2310-n) : ℚ)/10^10
  else 8 / (denom n : ℚ)

private lemma cap_le_feed {n : ℕ} (hn : n ≤ 2310) :
    cap n ≤ (feed (2310-n) : ℚ) / 10^10 := by
  rcases hn.eq_or_lt with h|h
  · subst n
    rw [cap, if_neg (by decide), Nat.sub_self, feed, show denom 2310 = 11486 by rfl]
    norm_num
  · exact le_of_eq (if_pos h)

private lemma cap_nn (n : ℕ) : 0 ≤ cap n := by unfold cap; split <;> positivity

private lemma cap_mono_step (n : ℕ) (hn : 5 ≤ n) : cap (n+1) ≤ cap n := by
  rcases lt_or_ge n 2310 with h|h
  · apply (cap_le_feed (by omega : n+1 ≤ 2310)).trans
    have he : 2310 - n = (2310 - (n+1))+1 := by omega
    rw [cap, if_pos h, he, feed]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    unfold smallstep
    split
    · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    · exact le_rfl
  · rw [cap, if_neg (by omega), cap, if_neg (by omega)]
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (denom_bounds n h).1)
      (by exact_mod_cast denom_mono n)

private lemma cap_mono {m n : ℕ} (hm : 5 ≤ m) (h : m ≤ n) : cap n ≤ cap m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => exact (cap_mono_step n (hm.trans h)).trans ih

private lemma cap_ok (n : ℕ) (hn : 5 ≤ n) (hp : Nat.Prime n) :
    loss n + growth n * cap (n+1) ≤ cap n := by
  have hgr := zero_le_one.trans (growth_ge n (by omega))
  rcases lt_or_ge n 2310 with h|h
  · apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (cap_le_feed (by omega : n+1 ≤ 2310)) hgr) _)
    have he : 2310 - n = (2310 - (n+1))+1 := by omega
    rw [cap, if_pos h, he, feed, show 2309 - (2310 - (n+1)) = n by omega]
    exact small_calc hn hp
  · rw [cap, if_neg (by omega), cap, if_neg (by omega)]
    apply le_trans _ (tail_calc h (denom_bounds n h).1 (denom_bounds n h).2)
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hgr
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast denom_prime hp h

variable {I : Type} [LinearOrder I] {p : I → ℕ}

private lemma cost_cap (h : StrictMono p) (hp : ∀ i, Nat.Prime (p i))
    (S : Finset I) {n : ℕ} (hn : 5 ≤ n) (hs : ∀ i ∈ S, n ≤ p i) :
    cost p S ≤ cap n := by
  induction S using Finset.induction_on_min generalizing n with
  | empty => simpa [cost] using cap_nn n
  | @insert i S hi ih =>
    rw [cost_step _ hi]
    have hi' := hs i (mem_insert_self _ _)
    have hb := ih (show 5 ≤ p i + 1 by omega) (fun j hj ↦ h (hi _ hj))
    apply le_trans _ (cap_mono hn hi')
    apply le_trans _ (cap_ok (p i) (by omega) (hp _))
    exact add_le_add_right (mul_le_mul_of_nonneg_left hb
      (zero_le_one.trans (growth_ge _ (by omega)))) _

/-- The sum controlling pair prices is strictly less than one on any
finite increasing family of primes at least 5. -/
theorem cost_lt_one (h : StrictMono p) (hp : ∀ i, Nat.Prime (p i))
    (hm : ∀ i, 5 ≤ p i) (S : Finset I) : cost p S < 1 := by
  refine lt_of_le_of_lt (cost_cap h hp S le_rfl (fun i _ ↦ hm i)) ?_
  rw [cap, if_pos (by decide), show 2310 - 5 = 2305 by rfl,
    div_lt_iff₀ (by norm_num : (0 : ℚ) < 10^10), one_mul]
  exact_mod_cast first

private lemma cap_thirteen : cap 13 ≤ 4 / 25 := by
  have h : feed 2297 ≤ 1600000000 := by decide +kernel
  rw [cap, if_pos (by decide), show 2310 - 13 = 2297 by rfl]
  have h' : (feed 2297 : ℚ) ≤ 1600000000 := by exact_mod_cast h
  linarith only [h']

/-- Even with a ternary axis, the other indices cannot all be at least 13. -/
theorem cost_gap [Fintype I] (h : StrictMono p) (hp : ∀ i, Nat.Prime (p i))
    (t : I) (ht : p t = 3) (hm : ∀ i, i ≠ t → 13 ≤ p i) : cost p univ < 1 := by
  let S : Finset I := univ.erase t
  have hmin (i : I) (hi : i ∈ S) : 13 ≤ p i := hm i (mem_erase.mp hi).1
  have hs (i : I) (hi : i ∈ S) : t < i := by
    apply h.lt_iff_lt.mp
    have := hmin i hi
    omega
  have hc : cost p S ≤ 4/25 := (cost_cap h hp S (by decide : 5 ≤ 13) hmin).trans cap_thirteen
  have he : univ = insert t S := (insert_erase (mem_univ _)).symm
  rw [he, cost_step p hs, ht]
  unfold loss growth
  norm_num
  linarith only [hc]

end Erdos7.Pairs
