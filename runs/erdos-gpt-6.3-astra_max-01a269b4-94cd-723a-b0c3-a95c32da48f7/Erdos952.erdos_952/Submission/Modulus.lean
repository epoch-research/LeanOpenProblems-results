import Submission.SieveData
/-! Evaluation of a short-period term, and adjoining a fresh prime. -/
set_option autoImplicit false
noncomputable section
namespace Moat.Sieve
open Finset
open scoped BigOperators

variable {N : ℕ} {I : Finset SP} {X : ℕ → ℝ} {a B : ℝ}

theorem pseudo_one (N : ℕ) : Pseudo N ∅ (fun _ ↦ 1) 1 2 := by
  intro q _ _ f hf
  have hperiod : (∑ m ∈ range q, f m) = (q : ℝ) * (𝔼 x, f x) := by
    trans ∑ x, f x
    · exact sum_nbij' (fun m ↦ (m : ZMod q)) ZMod.val (fun _ _ ↦ mem_univ _)
        (fun x _ ↦ mem_range.mpr x.val_lt)
        (fun _ hm ↦ ZMod.val_natCast_of_lt (mem_range.mp hm))
        (fun x _ ↦ ZMod.natCast_zmod_val x) (fun _ _ ↦ rfl)
    · rw [← card_mul_expect, card_univ, ZMod.card]
  have hfull (k : ℕ) : (∑ m ∈ range (q * k), f m) = ((q * k : ℕ) : ℝ) * (𝔼 x, f x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_add, add_mul]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, hperiod]
  -- Complete periods cancel, leaving only the sum and main term on the remainder.
  have hrem : ((N % q : ℕ) : ℝ) ≤ q := Nat.cast_le.mpr (Nat.mod_lt N (NeZero.pos q)).le
  simp only [one_mul, mul_one]
  rw [← Nat.div_add_mod N q, sum_range_add, hfull, Nat.cast_add, add_mul,
    add_sub_add_left_eq_sub, mul_two]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ hf _)).trans ?_)
    simpa using hrem
  · rw [abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
      ((abs_expect_le _ f).trans (expect_le univ_nonempty (fun x _ ↦ hf x)))).trans hrem

theorem Pseudo.mul (h : Pseudo N I X a B) {i : SP} (hi : i ∉ I)
    (g : F i → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    Pseudo N (insert i I) (fun m ↦ X m * g m) (a * (𝔼 x, g x)) (B * i.p) := by
  intro q _ hq f hf
  have hcop : ∀ j ∈ I, Nat.Coprime (q * i.p) j.p := by
    intro j hj
    have hij : i ≠ j := fun he ↦ hi (he.symm ▸ hj)
    exact (hq j (mem_insert_of_mem hj)).mul_left
      ((Nat.coprime_primes i.prime j.prime).mpr (SP.inj.ne hij))
  let e := ZMod.chineseRemainder (hq i (mem_insert_self i I))
  let t (x : ZMod (q * i.p)) := f (e x).1 * g (e x).2
  have ht (x) : |t x| ≤ 1 := by
    simp only [t, abs_mul]
    exact mul_le_one₀ (hf _) (abs_nonneg _) (hg _)
  have hnat (m : ℕ) : t m = f m * g m := by
    simp only [t, map_natCast, Prod.fst_natCast, Prod.snd_natCast]
  have havg : (𝔼 x, t x) = (𝔼 x, f x) * (𝔼 x, g x) := by
    rw [Fintype.expect_equiv e.toEquiv t (fun x ↦ f x.1 * g x.2) (fun _ ↦ rfl),
      ← univ_product_univ, expect_product, Fintype.expect_mul_expect]
  simpa only [hnat, havg, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using
    h (q * i.p) hcop t ht

end Moat.Sieve
