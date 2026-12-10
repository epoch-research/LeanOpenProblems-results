import FormalConjecturesUtil

/-! # An arithmetic progression with an arbitrary prescribed quadratic-character word

The numbers `4 k! (i+1) - 1` (`0 ≤ i < k`) are pairwise coprime and `3` modulo `4`.
Thus one can choose a common prime `p` so their Legendre symbols at `p` realize any
choice of signs. This uses CRT, Dirichlet's theorem and quadratic reciprocity.
-/

namespace Erdos66.Labels

open Finset Nat

/-- Step of the progression. -/
def step (k : ℕ) : ℕ := 4 * k.factorial

/-- The `i`-th curvature label; the relevant range is `0 ≤ i < k`. -/
def val (k i : ℕ) : ℕ := step k * (i+1) - 1

lemma val_add_one (k i : ℕ) : val k i + 1 = step k * (i+1) := by
  apply Nat.sub_add_cancel
  unfold step
  exact Nat.mul_pos (by positivity) (Nat.succ_pos _)

lemma val_mod_four (k i : ℕ) : val k i % 4 = 3 := by
  have h := val_add_one k i
  rw [step, Nat.mul_assoc] at h
  omega

lemma val_one_le (k i : ℕ) : 1 ≤ val k i := by
  have := val_mod_four k i
  omega

lemma val_coprime_step (k i : ℕ) : (val k i).Coprime (step k) := by
  have h := val_add_one k i
  have hs : 1 ≤ step k * (i+1) := by omega
  refine Nat.Coprime.of_dvd_right (Dvd.intro (i+1) rfl) ?_
  exact (Nat.coprime_self_sub_left hs).mpr (by simp)

lemma val_coprime_of_lt {k i j : ℕ} (hi : i < j) (hj : j < k) : (val k i).Coprime (val k j) := by
  have hf : j-i ∣ k.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hd : j-i ∣ step k := hf.trans (dvd_mul_left _ _)
  have hdiff : val k j = val k i + step k * (j-i) := by
    have h₁ := val_add_one k i
    have h₂ := val_add_one k j
    have e : j+1 = (i+1) + (j-i) := by omega
    rw [e, Nat.mul_add] at h₂
    omega
  rw [hdiff, Nat.add_comm (val k i), Nat.coprime_add_self_right]
  exact (val_coprime_step k i).mul_right ((val_coprime_step k i).of_dvd_right hd)

lemma val_coprime {k i j : ℕ} (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    (val k i).Coprime (val k j) := by
  rcases (lt_or_gt_of_ne hne) with h|h
  · exact val_coprime_of_lt h hj
  · exact (val_coprime_of_lt h hi).symm

/-- A reduced residue class forces any prescribed finite sign word on the progression. -/
theorem exists_class_word (k : ℕ) (pos : ℕ → Bool) :
    ∃ (Q u : ℕ), Q ≠ 0 ∧ u.Coprime Q ∧ ∀ (p : ℕ) (hp : Nat.Prime p),
      p ≡ u [MOD Q] → p % 4 = 1 ∧ ∀ i < k, @legendreSym p ⟨hp⟩ (val k i : ℤ) = (if pos i then 1 else -1) := by
  classical
  let u (i : ℕ) := if pos i then 1 else val k i - 1
  let ch := Nat.chineseRemainderOfFinset u (val k) (range k)
      (fun i _ => Nat.ne_of_gt (val_one_le k i))
      (fun i hi j hj hne => val_coprime (by simpa using hi) (by simpa using hj) hne)
  let Q := ∏ i ∈ range k, val k i
  have hdvd (i : ℕ) (hi : i < k) : val k i ∣ Q := Finset.dvd_prod_of_mem _ (mem_range.mpr hi)
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Nat.ne_of_gt (val_one_le k i)
  have hodd (i : ℕ) : Odd (val k i) := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three (val_mod_four k i))
  have h4 : Nat.Coprime 4 Q := Nat.coprime_prod_right_iff.mpr fun i _ =>
    (Nat.coprime_two_left.mpr (hodd i)).pow_left 2
  have hu (i : ℕ) : (u i).Coprime (val k i) := by
    simp only [u]; split
    · simp
    · exact (Nat.coprime_self_sub_left (val_one_le k i)).mpr (by simp)
  have hch : (ch : ℕ).Coprime Q := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    rw [Nat.coprime_iff_gcd_eq_one, (ch.prop i hi).gcd_eq]
    exact hu i
  let w := Nat.chineseRemainder h4 1 (ch : ℕ)
  have hw4 : (w : ℕ).Coprime 4 := by
    rw [Nat.coprime_iff_gcd_eq_one, w.prop.1.gcd_eq]; decide
  have hwQ : (w : ℕ).Coprime Q := by
    rw [Nat.coprime_iff_gcd_eq_one, w.prop.2.gcd_eq]; exact hch
  refine ⟨4*Q, w, mul_ne_zero (by decide) hQ, hw4.mul_right hwQ, ?_⟩
  intro p hp hPw
  have hp4 : p ≡ 1 [MOD 4] := (hPw.of_dvd (dvd_mul_right _ _)).trans w.prop.1
  have hpQ : p ≡ (ch : ℕ) [MOD Q] := (hPw.of_dvd (dvd_mul_left _ _)).trans w.prop.2
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨hp4, ?_⟩
  intro i hi
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.quadratic_reciprocity_one_mod_four' (hodd i) hp4]
  have hz := Int.natCast_modEq_iff.mpr ((hpQ.of_dvd (hdvd i hi)).trans (ch.prop i (mem_range.mpr hi)))
  rw [jacobiSym.mod_left' hz]
  simp only [u]
  split
  · simp
  · have he : (((val k i - 1 : ℕ) : ℤ)) ≡ -1 [ZMOD (val k i : ℤ)] := by
      rw [Int.natCast_sub (val_one_le k i), Int.modEq_iff_dvd]; push_cast; ring_nf; simp
    rw [jacobiSym.mod_left' he, jacobiSym.at_neg_one (hodd i), ZMod.χ₄_nat_three_mod_four (val_mod_four k i)]

/-- Every finite sign word occurs on this fixed progression for arbitrarily large primes. -/
theorem exists_prime_word (k : ℕ) (pos : ℕ → Bool) (N : ℕ) :
    ∃ (p : ℕ) (hp : Nat.Prime p), N < p ∧ p % 4 = 1 ∧
      ∀ i < k, @legendreSym p ⟨hp⟩ (val k i : ℤ) = (if pos i then 1 else -1) := by
  obtain ⟨Q,u,hQ,hu,h⟩ := exists_class_word k pos
  obtain ⟨p,hNp,hp,hpu⟩ := Nat.forall_exists_prime_gt_and_modEq N hQ hu
  exact ⟨p,hp,hNp,h p hp hpu⟩

end Erdos66.Labels
