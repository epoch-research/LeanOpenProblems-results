import FormalConjecturesUtil
import Submission.Clique31

/-!
# Erdős Problem 126

*Reference:* [erdosproblems.com/126](https://www.erdosproblems.com/126)
-/

open Filter

namespace Erdos126

def IsMaximalAddFactorsCard (f : ℕ → ℕ) : Prop := ∀ n,
    IsGreatest
      { m | ∀ (A : Finset ℕ), A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n)

/--
Let $f(n)$ be maximal such that if $A\subseteq\mathbb{N}$ has $|A| = n$ then
$\prod_{a\neq b\in A}(a + b)$ has at least $f(n)$ distinct prime factors.
Is it true that $\frac{f(n)}{\log n} \to\infty$?
-/
theorem erdos_126 : ∀ (f : ℕ → ℕ), IsMaximalAddFactorsCard f →
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  intro f hf
  let S (A : Finset ℕ) : Finset ℕ := (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors
  have hprimes (A : Finset ℕ) {a b : ℕ} (ha : a∈A) (hb : b∈A) (hab : a≠b) :
      (a+b).primeFactors ⊆ S A := by
    apply Nat.primeFactors_mono
    · exact Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2)
        (Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩ : (a,b) ∈ A.offDiag)
    · apply Finset.prod_ne_zero_iff.mpr
      rintro ⟨c,d⟩ hcd
      have hne : c ≠ d := (Finset.mem_offDiag.mp hcd).2.2
      dsimp; omega
  have hnf (n : ℕ) : n ≤ 19 * (f n + 1)^3 := by
    have hex : ∃ A : Finset ℕ, A.card = n ∧ (S A).card ≤ f n := by
      by_contra! hno
      have hu : f n + 1 ≤ f n := (hf n).2 <| by
        intro A hA
        exact hno A hA
      omega
    obtain ⟨A, hA, hs⟩ := hex
    have hc := clique31 (A.erase 0) (S A) (fun a ha => Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1)
      (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      (fun _ ha _ hb hab => hprimes A (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab)
    have hvc : A.card - 1 ≤ (A.erase 0).card := Finset.pred_card_le_card_erase
    have hh : ((S A).card+1)^3 ≤ (f n+1)^3 := Nat.pow_le_pow_left (Nat.succ_le_succ hs) _
    have hl : 1 ≤ (f n+1)^3 := Nat.pow_pos (Nat.succ_pos _)
    omega
  -- Any fixed multiple of the logarithm, cubed, is of smaller order than `n`.
  refine tendsto_atTop.mpr (fun K => ?_)
  let L := |K| + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : K+1 ≤ L := add_le_add_left (le_abs_self K) _
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1
  have ho := ((Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left (19*L^3)).comp_tendsto hN
  filter_upwards [ho.bound (show (0 : ℝ) < 1/2 by norm_num), hlog, eventually_gt_atTop (0 : ℕ)]
    with n ho hlog hn
  change ‖19*L^3 * Real.log (n:ℝ)^3‖ ≤ (1/2) * ‖(n:ℝ)‖ at ho
  have hlpos : 0 < Real.log n := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg (by positivity)] at ho
  apply (le_div_iff₀ hlpos).mpr
  by_contra! hc
  have hh : (f n:ℝ)+1 ≤ L*Real.log n := by
    calc (f n:ℝ)+1 ≤ K*Real.log n+Real.log n := add_le_add hc.le hlog
         _ = (K+1)*Real.log n := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hK hlpos.le
  have hn' : (n:ℝ) ≤ 19*((f n:ℝ)+1)^3 := by exact_mod_cast hnf n
  have hu := hn'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 3) (by norm_num))
  rw [mul_pow, ← mul_assoc] at hu
  have hnpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  linarith

end Erdos126

theorem Erdos126.erdos_126.disproof : ¬ (type_of% @Erdos126.erdos_126) := sorry
