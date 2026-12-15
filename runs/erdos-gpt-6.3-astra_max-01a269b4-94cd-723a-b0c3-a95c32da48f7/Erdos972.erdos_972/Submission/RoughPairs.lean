import Submission.SieveBlocks
import Submission.Distribution

/-!
# Applying the lower sieve on irrational Beatty pairs

At suitable scales both entries can be sifted by all primes below a
fixed power of the scale. This leaves pairs with bounded numbers of
prime factors; the sieve alone does not force either entry to be prime.
-/

noncomputable section
set_option exponentiation.threshold 1024
namespace Erdos972
open Finset

/-- No prime up to and including `z` divides `n`. -/
def Rough (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ n

namespace Sieve

def sample (n : ℕ) : Vec := fun i => hit i n

lemma sample_unit (n i : ℕ) : sample n i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sample hit
  split <;> simp

lemma mon_sample {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    mon s (sample n) = hit (∏ p ∈ s, p) n := by
  have hd : (∀ p ∈ s, p ∣ n) ↔ ∏ p ∈ s, p ∣ n := by
    exact ⟨prod_prime_dvd hs, fun h p hp => (dvd_prod_of_mem (fun i => i) hp).trans h⟩
  unfold mon sample hit
  simp only [prod_ite_zero, hd, prod_const_one]

lemma mon_model (s : Finset ℕ) : mon s model = (↑(∏ p ∈ s, p) : ℝ)⁻¹ := by
  simp only [mon, model, prod_inv_distrib, Nat.cast_prod]

lemma sift_sample (z n : ℕ) [Decidable (Rough z n)] :
    sift z.primesLE (sample n) = if Rough z n then 1 else 0 := by
  unfold sift sample hit
  split
  next h =>
    refine prod_eq_one fun p hp => ?_
    rw [if_neg (h p (Nat.prime_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp)), sub_zero]
  next h =>
    unfold Rough at h
    push Not at h
    obtain ⟨p,hp,hl,hd⟩ := h
    exact prod_eq_zero (Nat.mem_primesLE.mpr ⟨hl,hp⟩) (by simp [hd])

/-- A weighted sample of the two divisor-indicator vectors. -/
def joint (α : ℝ) (q : ℕ) (F G : Weight) : ℝ :=
  ∑ n ∈ range (q^2), F (sample n) * G (sample ⌊α*n⌋₊)

/-- The error from replacing both arguments by the model vector. -/
def delta (α : ℝ) (q : ℕ) (F G : Weight) : ℝ :=
  joint α q F G - (q : ℝ)^2 * (F model * G model)

/-- The distribution hypothesis needed at a fixed scale. -/
def Distributed (α : ℝ) (q : ℕ) : Prop :=
  ∀ d e : ℕ, 0 < d → 0 < e →
    |pairSum α d e (q^2) - (q : ℝ)^2 / (d * (e : ℝ))| ≤ 4 * (q : ℝ) + 3 * d * e

variable {α : ℝ} {q : ℕ} {s t : Finset ℕ} {C C' δ : ℝ} {F G : Weight}

lemma delta_mon (hd : Distributed α q) (hq : 0 < q)
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p) :
    |delta α q (mon s) (mon t)| ≤ 7 * (q : ℝ) * mon s indexWt * mon t indexWt := by
  let d := ∏ p ∈ s, p
  let e := ∏ p ∈ t, p
  have h₁ : 0 < d := prod_pos fun _ hp => (hs _ hp).pos
  have h₂ : 0 < e := prod_pos fun _ hp => (ht _ hp).pos
  have h₃ : joint α q (mon s) (mon t) = pairSum α d e (q^2) := by
    simp only [joint, mon_sample hs, mon_sample ht, pairSum, d, e]
  have h₄ : mon s indexWt = (d : ℝ) := (Nat.cast_prod _ _).symm
  have h₅ : mon t indexWt = (e : ℝ) := (Nat.cast_prod _ _).symm
  rw [h₄, h₅, delta, h₃, mon_model, mon_model, ← mul_inv, ← div_eq_mul_inv]
  refine le_trans (hd d e h₁ h₂) ?_
  have hde : (1 : ℝ) ≤ d * (e : ℝ) := by exact_mod_cast Nat.mul_pos h₁ h₂
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  linarith only [mul_le_mul_of_nonneg_left hde (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ (d : ℝ) * e)]

lemma delta_bound (hd : Distributed α q) (hq : 0 < q)
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p)
    (hF : Cost s C F) (hG : Cost t C' G) (hc : 0 ≤ C) :
    |delta α q F G| ≤ 7 * (q : ℝ) * C * C' := by
  have hlg : ∀ K : Weight, ∀ A B, delta α q K (A + B) = delta α q K A + delta α q K B := by
    intros
    simp only [delta, joint, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  have hlf : ∀ K : Weight, ∀ A B, delta α q (A + B) K = delta α q A K + delta α q B K := by
    intros
    simp only [delta, joint, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
    ring
  refine hG (AddMonoidHom.mk' (delta α q F) (hlg F)) _ (by positivity) ?_
  intro u hu
  rw [mul_right_comm]
  have hmu : 0 ≤ mon u indexWt := prod_nonneg fun _ _ => Nat.cast_nonneg _
  refine hF (AddMonoidHom.mk' (fun A => delta α q A (mon u)) (hlf _)) _ (by positivity) ?_
  intro v hv
  rw [mul_right_comm]
  exact delta_mon hd hq (fun _ hp => hs _ (hv hp)) (fun _ hp => ht _ (hu hp))

lemma joint_major_lower {A D : Weight} (h : Major s δ C A D)
    (α : ℝ) (q : ℕ) : joint α q A A - joint α q D A - joint α q A D ≤
    joint α q (sift s) (sift s) := by
  simp only [joint, ← sum_sub_distrib]
  refine sum_le_sum fun n _ => ?_
  let m := ⌊α * n⌋₊
  have h₀ (k : ℕ) := sift_nonneg (s := s) (fun p _ => (sample_unit k p).2)
  have ha (k : ℕ) := h.approx _ (fun p _ => sample_unit k p)
  have hn (k : ℕ) := (h₀ k).trans (ha k).1
  linarith only [mul_le_mul_of_nonneg_right (ha n).2 (hn m),
    mul_le_mul_of_nonneg_left (ha m).2 (hn n),
    mul_nonneg (sub_nonneg.mpr (ha n).1) (sub_nonneg.mpr (ha m).1)]

/-- A lower bound using only the divisor-distribution estimate and the
model density. The two errors consist of one upper-upper and two terms
involving the Bonferroni correction. -/
lemma joint_sift_lower (hd : Distributed α q) (hq : 0 < q)
    (hs : ∀ p ∈ s, Nat.Prime p) {A D : Weight} (h : Major s (1/4) C A D) (hc : 0 ≤ C) :
    (q : ℝ)^2 * (sift s model)^2 / 2 - 21 * q * C^2 ≤ joint α q (sift s) (sift s) := by
  have h₁ := (abs_le.mp (delta_bound hd hq hs hs h.costA h.costA hc)).1
  have h₂ := (abs_le.mp (delta_bound hd hq hs hs h.costD h.costA hc)).2
  have h₃ := (abs_le.mp (delta_bound hd hq hs hs h.costA h.costD hc)).2
  unfold delta at h₁ h₂ h₃
  have hm := (h.approx _ (model_unit hs)).1
  have hs₀ := sift_nonneg (fun p hp => (model_unit hs p hp).2)
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀ hm 2) (sq_nonneg (q : ℝ))
  have h₅ := mul_le_mul_of_nonneg_left h.small (mul_nonneg (sq_nonneg (q : ℝ)) (hs₀.trans hm))
  linarith only [joint_major_lower h α q, h₁, h₂, h₃, h₄, h₅]

/-- For a suitable cutoff, the number of rough pairs exceeds `q`. -/
theorem many_rough (hd : Distributed α q) (i : ℕ) (hz : 84 ≤ cutoff i)
    (hq : (cutoff i)^247 ≤ q) :
    (q : ℝ) < joint α q (sift (cutoff i).primesLE) (sift (cutoff i).primesLE) := by
  let z := cutoff i
  have hz' : (84 : ℝ) ≤ z := by exact_mod_cast hz
  have hz₀ : 0 < (z : ℝ) := by linarith
  have hz₁ : 1 ≤ (z : ℝ) := by linarith
  have hq₀ : 0 < q := (pow_pos (by omega) _).trans_le hq
  have hq' : (z : ℝ)^247 ≤ q := by exact_mod_cast hq
  obtain ⟨A, D, h⟩ := weights i
  refine lt_of_lt_of_le ?_ (joint_sift_lower hd hq₀ (fun _ hp => Nat.prime_of_mem_primesLE hp)
    h (by positivity))
  have h₁ : 4 * (z : ℝ)^2 < q := by
    calc
      _ < (z : ℝ) * (z : ℝ)^2 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ ≤ (z : ℝ)^247 := by rw [← pow_succ']; exact pow_le_pow_right₀ hz₁ (by norm_num)
      _ ≤ _ := hq'
  have h₂ : 84 * ((z : ℝ)^122)^2 * z^2 ≤ q := by
    calc
      _ ≤ (z : ℝ) * ((z : ℝ)^122)^2 * z^2 := by gcongr
      _ = (z : ℝ)^247 := by ring
      _ ≤ _ := hq'
  have h₃ : 1 + 21 * ((z : ℝ)^122)^2 < (q : ℝ) * ((z : ℝ)⁻¹)^2 / 2 := by
    rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      lt_div_iff₀ (by positivity)]
    linarith only [h₁, h₂]
  have h₄ := pow_le_pow_left₀ (inv_nonneg.mpr hz₀.le) (sift_lower (z := z) (by omega)) 2
  have h₅ := mul_lt_mul_of_pos_left h₃ (by positivity : 0 < (q : ℝ))
  change (q : ℝ) < (q : ℝ)^2 * (sift z.primesLE model)^2 / 2 - 21 * q * ((z : ℝ)^122)^2
  linarith only [h₅, mul_le_mul_of_nonneg_left h₄ (sq_nonneg (q : ℝ))]

lemma cutoff_bracket (q : ℕ) (hq : 2^247 ≤ q) :
    ∃ i : ℕ, (cutoff i)^247 ≤ q ∧ q < (cutoff i)^494 := by
  have hl : ∀ n, n + 2 ≤ cutoff n := by
    intro n
    induction n with
    | zero => simp [cutoff]
    | succ n ih =>
      rw [cutoff]
      nlinarith
  have hex : ∃ n : ℕ, q < (cutoff n)^247 :=
    ⟨q, (show q < cutoff q by have := hl q; omega).trans_le
      (Nat.le_self_pow (by decide : 247 ≠ 0) _)⟩
  have hh : q < (cutoff (Nat.find hex))^247 := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero =>
    rw [h, cutoff] at hh
    exact (hq.not_gt hh).elim
  | succ i =>
    refine ⟨i, le_of_not_gt (Nat.find_min hex (by omega : i < Nat.find hex)), ?_⟩
    rwa [h, cutoff, ← pow_mul] at hh

lemma exists_from_count {z : ℕ} (hh : (q : ℝ) < joint α q (sift z.primesLE) (sift z.primesLE)) :
    ∃ n : ℕ, q ≤ n ∧ n < q^2 ∧ Rough z n ∧ Rough z ⌊α * n⌋₊ := by
  classical
  by_contra! hnone
  apply hh.not_ge
  calc
    _ ≤ ∑ n ∈ range (q^2), if n < q then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro n hn
      rw [sift_sample, sift_sample]
      by_cases h : n < q
      · split_ifs <;> norm_num
      · have hn' := hnone n (not_lt.mp h) (mem_range.mp hn)
        by_cases hr : Rough z n
        · simp [h, hr, hn' hr]
        · simp [h, hr]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hs : (range (q^2)).filter (fun n => n < q) ⊆ range q :=
        fun _ hi => mem_range.mpr (mem_filter.mp hi).2
      exact Nat.cast_le.mpr ((card_le_card hs).trans (card_range q).le)

end Sieve

open Sieve

lemma beatty_ge_self {α : ℝ} (hα : 1 < α) (n : ℕ) : n ≤ ⌊α*n⌋₊ := by
  have h : (0 : ℝ) < α := lt_trans zero_lt_one hα
  exact Nat.le_floor (le_mul_of_one_le_left (by positivity) hα.le)

/-- Along unbounded scales, both coordinates are rough and the sifting
limit `z` exceeds a fixed power of both coordinates. -/
theorem exists_rough_pair {α : ℝ} (hα : 1 < α) (hirr : Irrational α) (b : ℕ) :
    ∃ z n : ℕ, b < z ∧ 1 < z ∧ z ≤ n ∧ Rough z n ∧ Rough z ⌊α*n⌋₊ ∧
      n < z^988 ∧ ⌊α*n⌋₊ < z^989 := by
  obtain ⟨u,hu⟩ := exists_nat_gt α
  let v := b + u + 84
  obtain ⟨q,hq,hd⟩ := exists_distributed hα hirr (v^494)
  have hv : 2^247 ≤ q := le_trans (Nat.pow_le_pow_right (by decide) (by decide : 247 ≤ 494))
    ((Nat.pow_le_pow_left (show 2 ≤ v by dsimp [v]; omega) 494).trans hq.le)
  obtain ⟨i,hi,hi'⟩ := cutoff_bracket q hv
  let z := cutoff i
  have hz : v < z := lt_of_not_ge fun h => (Nat.pow_le_pow_left h 494).not_gt (hq.trans hi')
  dsimp [v] at hz
  obtain ⟨n, hn, hn', hn₁, hn₂⟩ := exists_from_count
    (many_rough (α := α) hd i (show 84 ≤ z by omega) hi)
  have hnz : n < z^988 := by
    rw [show 988 = 494 * 2 from rfl, pow_mul]
    exact hn'.trans (Nat.pow_lt_pow_left hi' (by decide))
  have hz' : z ≤ n := (Nat.le_self_pow (by decide : 247 ≠ 0) z).trans (hi.trans hn)
  refine ⟨z,n,by omega,by omega,hz',hn₁,hn₂,hnz,?_⟩
  have h₀ : 0 < α := lt_trans zero_lt_one hα
  have ha : α < z := hu.trans (Nat.cast_lt.mpr (by omega))
  rw [Nat.floor_lt (by positivity), Nat.cast_pow, show 989 = 988+1 from rfl, pow_succ']
  exact mul_lt_mul ha (by exact_mod_cast hnz.le) (Nat.cast_pos.mpr (by omega)) (by positivity)

theorem rough_length {z n k : ℕ} (hz : 1 < z) (hn : n ≠ 0) (hr : Rough z n)
    (hu : n < z^k) : n.primeFactorsList.length < k := by
  have hh : ∀ a : List ℕ, (∀ p ∈ a, z < p) → z^a.length ≤ a.prod := by
    intro a
    induction a with
    | nil => simp
    | cons p a ih =>
      intro ha
      rw [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (ha _ (by simp)).le (ih (fun p hp => ha p (by simp [hp])))
  have he := hh n.primeFactorsList fun p hp => lt_of_not_ge fun h =>
    hr p (Nat.prime_of_mem_primeFactorsList hp) h (Nat.dvd_of_mem_primeFactorsList hp)
  rw [Nat.prod_primeFactorsList hn] at he
  exact (Nat.pow_lt_pow_iff_right hz).mp (he.trans_lt hu)

/-- The bounded-almost-prime version, counting prime factors with multiplicity. -/
theorem infinite_bounded_factors {α : ℝ} (hα : 1 < α) (hirr : Irrational α) :
    {n : ℕ | 1 < n ∧ n.primeFactorsList.length ≤ 987 ∧
      (⌊α*n⌋₊).primeFactorsList.length ≤ 988}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro b
  obtain ⟨z, n, hb, hz, hn, hr₁, hr₂, hn', hm'⟩ := exists_rough_pair hα hirr b
  have hm := beatty_ge_self hα n
  exact ⟨n, ⟨hz.trans_le hn, Nat.le_of_lt_succ (rough_length hz (by omega) hr₁ hn'),
    Nat.le_of_lt_succ (rough_length hz (by omega) hr₂ hm')⟩, hb.trans_le hn⟩

end Erdos972
