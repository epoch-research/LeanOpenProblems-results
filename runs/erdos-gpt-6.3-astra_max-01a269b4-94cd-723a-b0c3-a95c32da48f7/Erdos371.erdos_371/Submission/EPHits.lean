import Submission.Common

/-!
# Moments of prime-divisor counts

Multiplication by a prime increases the number of distinct prime hits by at
most one. Inducting with an arbitrary nonnegative shift gives the second moment
bound with its precise linear term as well as upper bounds for all moments.
-/

noncomputable section
namespace ET
open Finset
namespace EP

lemma card_box (x : ℝ) : (box 0 x).card = ⌊x⌋₊ := by
  simp [box, Nat.card_Ioc]

lemma sum_multiples {p : ℕ} (hp : 0 < p) (x : ℝ) (f : ℕ → ℝ) :
    (∑ n ∈ box 0 x, if p ∣ n then f n else 0) = ∑ m ∈ box 0 (x / p), f (p * m) := by
  have hmp (m : ℕ) : m ∈ box 0 (x / p) ↔ p * m ∈ box 0 x := by
    have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    rw [mem_box le_rfl, mem_box le_rfl, Nat.cast_mul, mul_pos_iff_of_pos_left hp',
      le_div_iff₀ hp', mul_comm]
  rw [← sum_filter]
  symm
  refine sum_bij (fun m _ ↦ p * m) (fun m hm ↦ mem_filter.mpr ⟨(hmp m).mp hm, dvd_mul_right p m⟩)
    (fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hp he) ?_ (fun _ _ ↦ rfl)
  intro n hn
  obtain ⟨hn, ⟨m, rfl⟩⟩ := mem_filter.mp hn
  exact ⟨m, (hmp m).mpr hn, rfl⟩

lemma sum_hits_mul (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (x : ℝ) (f : ℕ → ℝ) :
    ∑ n ∈ box 0 x, hits s n * f n = ∑ p ∈ s, ∑ m ∈ box 0 (x / p), f (p * m) := by
  simp only [hits, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p hp ↦ sum_multiples (hs p hp).pos x f

lemma hits_nonneg (s : Finset ℕ) (n : ℕ) : 0 ≤ hits s n := by
  exact sum_nonneg fun _ _ ↦ by split <;> simp

lemma mass_nonneg (s : Finset ℕ) : 0 ≤ mass s := by
  exact sum_nonneg fun _ _ ↦ by positivity

lemma mass_le_card (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : mass s ≤ s.card := by
  simpa only [mass, nsmul_eq_mul, mul_one] using
    sum_le_card_nsmul s (fun p ↦ 1 / (p : ℝ)) 1 (fun p hp ↦
      (div_le_one (Nat.cast_pos.mpr (hs p hp).pos)).mpr (Nat.one_le_cast.mpr (hs p hp).one_le))

lemma sum_scale_mass (s : Finset ℕ) (x : ℝ) : ∑ p ∈ s, x / (p : ℝ) = x * mass s := by
  simp only [mass, mul_sum, mul_one_div]

lemma sum_hits_lower (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (x : ℝ) :
    x * mass s ≤ (∑ n ∈ box 0 x, hits s n) + s.card := by
  have h := sum_hits_mul s hs x (fun _ ↦ 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_box] at h
  have h' := sum_le_sum (s := s) fun p _ ↦ (Nat.lt_floor_add_one (x / p)).le
  rw [h]
  simpa only [sum_scale_mass, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] using h'

lemma hits_mul_le (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    hits s (p * m) ≤ 1 + hits s m := by
  have hq (q : ℕ) (hq : q ∈ s) : (if q ∣ p * m then (1 : ℝ) else 0) ≤
      (if q = p then 1 else 0) + (if q ∣ m then 1 else 0) := by
    simp only [(hs q hq).dvd_mul, Nat.dvd_prime hp, or_iff_right (hs q hq).ne_one]
    by_cases e : q = p
    · simp [e]
      split <;> norm_num
    · simp [e]
  unfold hits
  refine (sum_le_sum hq).trans ?_
  rw [sum_add_distrib, sum_ite_eq']
  split <;> simp

/-- Extract a factor from a shifted moment, leaving a shifted moment of one lower order. -/
lemma shift_step (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (x : ℝ) (hx : 0 ≤ x)
    (a : ℝ) (ha : 0 ≤ a) (k : ℕ) (M : ℝ)
    (h : ∀ y : ℝ, 0 ≤ y → (∑ n ∈ box 0 y, (a + 1 + hits s n)^k) ≤ y * M) :
    (∑ n ∈ box 0 x, (a + hits s n)^(k+1)) ≤ x * (a + mass s) * M := by
  have step (n m : ℕ) (hle : hits s n ≤ 1 + hits s m) :
      (a + hits s n)^k ≤ (a + 1 + hits s m)^k :=
    pow_le_pow_left₀ (add_nonneg ha (hits_nonneg s n)) (by rw [add_assoc]; gcongr) _
  calc
    _ = a * (∑ n ∈ box 0 x, (a + hits s n)^k) +
        ∑ p ∈ s, ∑ m ∈ box 0 (x / p), (a + hits s (p * m))^k := by
      rw [← sum_hits_mul s hs x (fun n ↦ (a + hits s n)^k)]
      simp only [pow_succ', add_mul, sum_add_distrib, mul_sum]
    _ ≤ a * (x * M) + ∑ p ∈ s, (x / p) * M := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ ha) (sum_le_sum ?_)
      · exact (sum_le_sum fun n _ ↦ step n n (le_add_of_nonneg_left zero_le_one)).trans (h x hx)
      · intro p hp
        exact (sum_le_sum fun m _ ↦ step _ _ (hits_mul_le s hs (hs p hp) m)).trans
          (h (x / p) (by positivity))
    _ = _ := by rw [← sum_mul, sum_scale_mass]; ring

lemma shifted_moment (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (k : ℕ)
    (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (∑ n ∈ box 0 x, (a + hits s n)^(k+1)) ≤ x * (a + mass s) * (a + mass s + k)^k := by
  induction k generalizing a x with
  | zero =>
    refine shift_step s hs x hx a ha 0 _ ?_
    intro y hy
    simpa only [pow_zero, sum_const, card_box, nsmul_eq_mul, mul_one] using Nat.floor_le hy
  | succ k ih =>
    refine shift_step s hs x hx a ha (k + 1) _ ?_
    intro y hy
    have hi := ih (a + 1) y (by positivity) hy
    have he : a + 1 + mass s + k = a + mass s + (k.succ : ℝ) := by push_cast; ring
    rw [he] at hi
    refine hi.trans ?_
    have hm := mass_nonneg s
    rw [mul_assoc, pow_succ']
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)) hy

end EP

open EP in
theorem hits_variance (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (x : ℝ) (hx : 0 ≤ x) :
    (∑ n ∈ box 0 x, (hits s n - mass s)^2) ≤ x * mass s + 4 * (s.card : ℝ)^2 := by
  have h₂ := shifted_moment s hs 1 0 x le_rfl hx
  simp only [Nat.cast_one, zero_add, pow_one] at h₂
  have h₁ := mul_le_mul_of_nonneg_left (sum_hits_lower s hs x) (mass_nonneg s)
  have h₀ := mul_le_mul_of_nonneg_right (Nat.floor_le hx) (sq_nonneg (mass s))
  have hc := mul_le_mul_of_nonneg_right (mass_le_card s hs) (Nat.cast_nonneg s.card : (0 : ℝ) ≤ _)
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    nsmul_eq_mul, card_box]
  linarith only [h₂, h₁, h₀, hc, sq_nonneg (s.card : ℝ)]

open EP in
theorem hits_moment (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (∑ n ∈ box 0 x, (hits s n)^k) ≤ x * (mass s + k)^k := by
  cases k with
  | zero => simpa only [pow_zero, sum_const, nsmul_eq_mul, mul_one, card_box] using Nat.floor_le hx
  | succ k =>
    have h := shifted_moment s hs k 0 x le_rfl hx
    simp only [zero_add] at h
    refine h.trans ?_
    have hm := mass_nonneg s
    rw [Nat.cast_succ, pow_succ', mul_assoc]
    gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) k]

end ET
