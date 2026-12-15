import Submission.Smoothing
import Submission.Distribution

/-!
A level of distribution for divisor tests on `⌊αp⌋₊` with prime inputs `p`,
valid on an unbounded sequence of scales for every irrational `α > 1`.
-/

noncomputable section
set_option exponentiation.threshold 8192
namespace Erdos972.Fourier
open Finset

variable {a d n q T j Y : ℕ} {α x : ℝ}

private lemma upper_hit (hx : 0 ≤ x) (hq : 0 < q)
    (hc : |(n:ℝ) - q*x| ≤ Y) (hj : j < Y) (h : d ∣ ⌊x⌋₊) :
    (n+j+2*Y) % (q*d) < q+4*Y := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨h₁,h₂⟩ := (Nat.floor_eq_iff hx).mp hm
  obtain ⟨h₃,h₄⟩ := abs_le.mp hc
  have h₅ : (j:ℝ) < Y := by exact_mod_cast hj
  have h₆ : 0 < (q:ℝ) := by positivity
  push_cast at h₁ h₂
  have hl : q*d*m ≤ n+j+2*Y := by
    have hj₀ : 0 ≤ (j:ℝ) := by positivity
    have he : (q:ℝ)*d*m ≤ n+j+2*(Y:ℝ) := by
      linarith only [h₃, mul_le_mul_of_nonneg_left h₁ h₆.le, h₅, hj₀]
    exact_mod_cast he
  have hu : n+j+2*Y < q*d*m+(q+4*Y) := by
    have he : (n:ℝ)+j+2*(Y:ℝ) < q*d*(m:ℝ)+(q+4*(Y:ℝ)) := by
      linarith only [h₄, mul_lt_mul_of_pos_left h₂ h₆, h₅]
    exact_mod_cast he
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hl
  rw [hr, Nat.mul_add_mod_self_left]
  exact (Nat.mod_le _ _).trans_lt (by omega)

private lemma lower_hit (hx : 0 ≤ x) (hq : 0 < q) (hd : 0 < d) (hY : 4*Y ≤ q)
    (hc : |(n:ℝ) - q*x| ≤ Y) (hj : j < Y)
    (h : (n+j+(q*d-2*Y)) % (q*d) < q-4*Y) : d ∣ ⌊x⌋₊ := by
  let N := n+j+(q*d-2*Y)
  let Q := q*d
  have he : N%Q + Q*(N/Q) = N := Nat.mod_add_div N Q
  change N%Q < q-4*Y at h
  have hd' : q ≤ Q := Nat.le_mul_of_pos_right q hd
  have h₀ : 1 ≤ N/Q := by
    by_contra! h₁
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h₁), mul_zero, add_zero] at he
    have h₂ : Q-2*Y ≤ N := Nat.le_add_left ..
    omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h₀
  rw [hm, mul_add, mul_one] at he
  have h₁ : Q*m+Y ≤ n := by
    have hN : N = n+j+(Q-2*Y) := rfl
    omega
  have h₂ : n+Y < Q*m+q := by
    have hN : N = n+j+(Q-2*Y) := rfl
    omega
  have h₃ : (q:ℝ)*d*m + Y ≤ n := by dsimp [Q] at h₁; exact_mod_cast h₁
  have h₄ : (n:ℝ)+Y < (q:ℝ)*d*m + q := by dsimp [Q] at h₂; exact_mod_cast h₂
  have h₅ : 0 < (q:ℝ) := by positivity
  rw [abs_le] at hc
  refine ⟨m,(Nat.floor_eq_iff hx).mpr ?_⟩
  push_cast
  constructor
  · apply le_of_mul_le_mul_left _ h₅
    linarith only [hc.2, h₃]
  · apply lt_of_mul_lt_mul_left _ h₅.le
    linarith only [hc.1, h₄]

def primeHits (α : ℝ) (T d : ℕ) : ℝ := ∑ p ∈ primes T, hit d ⌊α*p⌋₊

private lemma sandwich (hα : 0 ≤ α) (hq : 0 < q) (hd : 0 < d) (hY : 4*Y ≤ q)
    (hc : ∀ p ∈ primes T, |(↑(a*p):ℝ) - q*(α*p)| ≤ Y) :
    smooth (q*d) (q-4*Y) a (q*d-2*Y) Y (primes T) ≤ Y * primeHits α T d ∧
    Y * primeHits α T d ≤ smooth (q*d) (q+4*Y) a (2*Y) Y (primes T) := by
  have he (p : ℕ) : (Y:ℝ) * hit d ⌊α*p⌋₊ = ∑ _ ∈ range Y, hit d ⌊α*p⌋₊ := by simp
  simp only [primeHits, smooth, mul_sum, he]
  constructor
  · refine sum_le_sum fun p hp => sum_le_sum fun j hj => ?_
    split
    next hh =>
      exact le_of_eq (if_pos (lower_hit (by positivity) hq hd hY
        (hc _ hp) (mem_range.mp hj) hh)).symm
    next => exact hit_nonneg ..
  · refine sum_le_sum fun p hp => sum_le_sum fun j hj => ?_
    unfold hit
    split
    next hh =>
      rw [if_pos (upper_hit (by positivity) hq (hc _ hp) (mem_range.mp hj) hh)]
    next => split <;> simp

private lemma smooth_error {q d Y p lo hi H E B : ℝ} (hq : 0 < q) (hd : 0 < d) (hY : 0 < Y)
    (hl : lo ≤ Y*H) (hu : Y*H ≤ hi)
    (h₁ : |q*d*lo-p*Y*(q-4*Y)| ≤ E) (h₂ : |q*d*hi-p*Y*(q+4*Y)| ≤ E)
    (hb : E + 4*p*Y^2 ≤ q*d*Y*B) : |H-p/d| ≤ B := by
  apply le_of_mul_le_mul_left _ (show 0 < q*d*Y by positivity)
  rw [← abs_of_pos (show 0 < q*d*Y by positivity), ← abs_mul, abs_le, mul_sub,
    abs_of_pos (show 0 < q*d*Y by positivity)]
  have he : q*d*Y*(p/d) = q*Y*p := by field_simp
  rw [he]
  have hq' := mul_pos hq hd
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hq'.le, (abs_le.mp h₁).1,hb]
  · linarith only [mul_le_mul_of_nonneg_left hu hq'.le, (abs_le.mp h₂).2,hb]

private lemma hit_error (hT : 4 ≤ T) (hq : T^1000 ≤ q) (hd : 0 < d) :
    (T:ℝ)^3435 + 4 * #(primes T) * ((T:ℝ)^990)^2 ≤ q*d*(T:ℝ)^990 * (T:ℝ)^1492 := by
  have ht : 0 < T := by omega
  have h : T^3435 + 4 * #(primes T) * (T^990)^2 ≤ q*d*T^990*T^1492 := by
    have a : T^1500*(T^990)^2 = T^3480 := by rw [← pow_mul, ← pow_add]
    have b : 5 ≤ T^2 := le_trans (by decide : 5 ≤ 4^2) (Nat.pow_le_pow_left hT _)
    have c : T^3435 ≤ T^3480 := Nat.pow_le_pow_right ht (by decide)
    have l := primes_card T
    calc
      _ ≤ T^3480 + 4*T^1500*(T^990)^2 := by gcongr
      _ = 5*T^3480 := by rw [mul_assoc 4, a]; omega
      _ ≤ T^2*T^3480 := Nat.mul_le_mul_right _ b
      _ = T^1000*T^990*T^1492 := by simp only [← pow_add]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (hq.trans (Nat.le_mul_of_pos_right _ hd)))
  exact_mod_cast h

private lemma close (hT : 0 < T) (hq : T^1000 ≤ q)
    (hc : |α - a / (q:ℝ)| ≤ 1 / (q:ℝ)^2) {p : ℕ} (hp : p ∈ primes T) :
    |(↑(a*p):ℝ) - q*(α*p)| ≤ ↑(T^990) := by
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (pow_pos hT _).trans_le hq
  have he : (↑(a*p):ℝ) - q*(α*p) = -(α - a / (q:ℝ))*(q*p) := by
    push_cast
    field_simp
    ring
  rw [he, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)*p)]
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (q:ℝ)*p)).trans
  have h : p ≤ T^990 * q := by
    have h₁ : p < T^1500 := mem_range.mp (mem_filter.mp hp).1
    apply h₁.le.trans
    apply le_trans _ (Nat.mul_le_mul_left _ hq)
    rw [← pow_add]
    exact Nat.pow_le_pow_right hT (by decide)
  have he' : (1:ℝ)/ (q:ℝ)^2 * (q*p) = p / (q:ℝ) := by field_simp
  rw [he', div_le_iff₀ hq₀]
  exact_mod_cast h

/-- Power-saving error for divisibility of the Beatty value of a prime. -/
theorem distribution (hT : 4 ≤ T) (hT' : 4^1500 ≤ T) (hq : T^1000 ≤ q)
    (hq' : q ≤ T^1001) (ha : a.Coprime q) (hα : 0 ≤ α)
    (hc : |α - a / (q:ℝ)| ≤ 1 / (q:ℝ)^2) (hd : 0 < d) (hd' : d ≤ T) :
    |primeHits α T d - #(primes T) / (d:ℝ)| ≤ (T:ℝ)^1492 := by
  by_cases h : d = 1
  · simp [primeHits, h, hit]
  have ht : 0 < T := by omega
  have hq₀ : 0 < q := (pow_pos ht _).trans_le hq
  have hY : 4*T^990 ≤ q := calc
    _ ≤ T*T^990 := Nat.mul_le_mul_right _ hT
    _ = T^991 := (pow_succ' T 990).symm
    _ ≤ _ := (Nat.pow_le_pow_right ht (by decide : 991 ≤ 1000)).trans hq
  have h₀ : q ≤ q*d := Nat.le_mul_of_pos_right _ hd
  have h₁ : 2*q ≤ q*d := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h₂ := smooth_bound hT hT' hq hq' ha hd hd'
    (show q-4*T^990 ≤ q*d by omega) (q*d-2*T^990)
  rw [Nat.cast_sub hY, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h₂
  have h₃ := smooth_bound hT hT' hq hq' ha hd hd'
    (show q+4*T^990 ≤ q*d by omega) (2*T^990)
  push_cast at h₃
  have h₄ := sandwich hα hq₀ hd hY (fun _ hp => close ht hq hc hp)
  rw [Nat.cast_pow] at h₄
  exact smooth_error (by positivity) (by positivity) (by positivity) h₄.1 h₄.2 h₂ h₃
    (hit_error hT hq hd)

private lemma choose_scale {c : ℕ} (hc : 2^1000 ≤ c) (hq : c^1000 ≤ q) :
    ∃ T, c ≤ T ∧ T^1000 ≤ q ∧ q ≤ T^1001 := by
  have hex : ∃ i : ℕ, q < i^1000 :=
    ⟨q+1, lt_of_lt_of_le (lt_add_one _) (Nat.le_self_pow (by decide) _)⟩
  have h : q < (Nat.find hex)^1000 := Nat.find_spec hex
  have h₀ : c < Nat.find hex := lt_of_not_ge fun hh =>
    (Nat.pow_le_pow_left hh 1000).not_gt (hq.trans_lt h)
  cases e : Nat.find hex with
  | zero => omega
  | succ t =>
    have ht : c ≤ t := by omega
    refine ⟨t,ht,le_of_not_gt (Nat.find_min hex (by omega : t < Nat.find hex)),?_⟩
    rw [e] at h
    calc
      _ ≤ (t+1)^1000 := h.le
      _ ≤ (2*t)^1000 := Nat.pow_le_pow_left (by omega) _
      _ = 2^1000*t^1000 := mul_pow _ _ _
      _ ≤ t*t^1000 := Nat.mul_le_mul_right _ (hc.trans ht)
      _ = t^1001 := (pow_succ' t 1000).symm

/-- Unbounded scales with power-saving distribution over primes. -/
theorem exists_prime_distribution (hα : 1 < α) (hirr : Irrational α) (b : ℕ) :
    ∃ T : ℕ, b < T ∧ ∀ d : ℕ, 0 < d → d ≤ T →
      |primeHits α T d - #(primes T) / (d:ℝ)| ≤ (T:ℝ)^1492 := by
  let c := b + 4^1500
  obtain ⟨q,hq,x,hx,hc⟩ := exists_approx_above hα hirr (c^1000)
  obtain ⟨T,hT,hT₁,hT₂⟩ := choose_scale (c := c) (by dsimp [c]; omega) hq.le
  have hq₀ : 0 < q := by omega
  have h₁ : (1:ℝ) ≤ (q:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hq₀)
  have h₂ : (0:ℝ) ≤ x/q := by
    have h := hc.trans (show (1:ℝ)/q^2 ≤ 1 from (div_le_self (by norm_num) h₁))
    linarith only [(abs_le.mp h).2, hα]
  have hx₀ : 0 ≤ x := by
    have h := (le_div_iff₀ (show 0 < (q:ℝ) by positivity)).mp h₂
    simpa using h
  have ha : (↑x.toNat : ℤ) = x := Int.toNat_of_nonneg hx₀
  have ha' : (↑x.toNat : ℝ) = x := by exact_mod_cast ha
  rw [← ha] at hx
  rw [← ha'] at hc
  dsimp [c] at hT
  exact ⟨T,by omega,fun _ hd hd' => distribution (by omega) (by omega) hT₁ hT₂
    hx.natCoprime (by linarith) hc hd hd'⟩

end Erdos972.Fourier
