import Submission.LCShellReal
import Submission.LCShellResidue

/-! # An explicit nested-base clock with uniform return bound

The moduli `P, …, P^D` require no primality assumption. At the first nonzero
base-`P` digit of any `0 < q < P^D` the torus return is at least `1/P`.
This deterministic clock is an alternative to coprime moduli and integer tags.
-/

namespace LogCut

open Finset

/-- Moduli of the nested clock. -/
def shellNestedModuli (P D : ℕ) (j : Fin D) := P^(j.val+1)

/-- Reflection preserves the torus distance, including integers and half integers. -/
theorem shell_normT_neg (x : ℝ) : normT (-x) = normT x := by
  unfold normT fr
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h, sub_sub_cancel, min_comm]

/-- First nonzero base-`P` digit gives a macroscopic return among the `D` clocks. -/
theorem shellNested_return {P D q : ℕ} (hP : 2 ≤ P) (hq : 0 < q) (hlo : q < P^D) :
    ∃ c : Fin D, 1 ≤ (P : ℝ)*normT ((q : ℝ)/(P : ℝ)^(c.val+1)) := by
  have hp : 0 < P := by omega
  have hp' : (P : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  induction D generalizing q with
  | zero => simp only [pow_zero] at hlo; omega
  | succ D ih =>
    by_cases h : P ∣ q
    · obtain ⟨u,rfl⟩ := h
      rw [pow_succ',Nat.mul_lt_mul_left hp] at hlo
      have hu : 0 < u := Nat.pos_of_mul_pos_left hq
      obtain ⟨c,hc⟩ := ih hu hlo
      refine ⟨c.succ,?_⟩
      simp only [Fin.val_succ, Nat.cast_mul, pow_succ' (P : ℝ) (c.val+1), mul_div_mul_left _ _ hp']
      exact hc
    · refine ⟨⟨0,Nat.succ_pos _⟩,?_⟩
      have hret : 1 ≤ min (q%P) (P-q%P) := by
        have hne : q%P ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
        have hlt := Nat.mod_lt q hp
        omega
      have he : normT ((q : ℝ)/P) = ((min (q%P) (P-q%P) : ℕ) : ℝ)/P :=
        (abs_sub_round_eq_min _).symm.trans abs_sub_round_div_natCast_eq
      simp only [zero_add, pow_one, he]
      rw [mul_comm, div_mul_cancel₀ _ hp']
      exact_mod_cast hret

/-- Quantitative separation for two distinct sites in `[0,N]` after multiplying
by `M`. No per-coordinate injectivity assumption is required. -/
theorem shellNested_separate {P D M N a b : ℕ} (hP : 2 ≤ P) (hM : 0 < M) (hperiod : M*N < P^D)
    (ha : a ≤ N) (hb : b ≤ N) (hab : a ≠ b) :
    ∃ c : Fin D, 1 ≤ (P : ℝ)*normT (shellClock M (shellNestedModuli P D) a c -
      shellClock M (shellNestedModuli P D) b c) := by
  have hpos (i j : ℕ) (hij : j < i) (hi : i ≤ N) :
      ∃ c : Fin D, 1 ≤ (P : ℝ)*normT (shellClock M (shellNestedModuli P D) i c -
        shellClock M (shellNestedModuli P D) j c) := by
    obtain ⟨c,h⟩ := shellNested_return hP (Nat.mul_pos hM (Nat.sub_pos_of_lt hij))
      ((Nat.mul_le_mul_left M ((Nat.sub_le i j).trans hi)).trans_lt hperiod)
    refine ⟨c,?_⟩
    have he : shellClock M (shellNestedModuli P D) i c - shellClock M (shellNestedModuli P D) j c =
        ((M*(i-j) : ℕ) : ℝ)/(P : ℝ)^(c.val+1) := by
      simp only [shellClock,shellNestedModuli,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hij.le]; ring
    rwa [he]
  rcases lt_or_gt_of_ne hab with h|h
  · obtain ⟨c,hc⟩ := hpos b a h hb
    exact ⟨c, by rwa [← neg_sub (shellClock M (shellNestedModuli P D) b c),shell_normT_neg]⟩
  · exact hpos a b h ha

/-- Turnkey all-AP read cap for the nested base clock, with `P ≤ R` and `M*N < P^D`. -/
theorem shellNestedTag_read {k D P R M a d N : ℕ} (hP : 2 ≤ P) (hR : P ≤ R)
    (hM : 0 < M) (hd : 0 < d) (hperiod : M*N < P^D) (hsite : ∀ t : Fin k, a+t.val*d ≤ N)
    (q : (Fin D → ℤ) × ℤ) :
    (univ.filter (fun t : Fin k => shellRealTag k R (shellClock M (shellNestedModuli P D) (a+t.val*d)) = q)).card ≤ 2 := by
  let Q := shellNestedModuli P D
  apply shellRealTag_read _ ⟨shellClock M Q a,shellClock M Q d,fun t j => congrArg fr (shellClock_AP M Q a d t j)⟩ _ q
  intro s t hst
  have hn : a+s.val*d ≠ a+t.val*d := by
    intro he; apply hst; apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  obtain ⟨c,hc⟩ := shellNested_separate hP hM hperiod (hsite s) (hsite t) hn
  refine ⟨c,hc.trans ?_⟩
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast hR)
  apply le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)

end LogCut
