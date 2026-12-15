import Submission.SyncAmplification5.RobustGrid
import Submission.SyncAmplification5.StructuredSequences

/-!
# A universal interval of quantitatively frequent smooth synchronized gaps

The endpoint is chosen before the target, slow control function, and
modulus sequence.  The interval may depend on the fixed scale family.
-/

open Filter Finset Set Real
open scoped Topology
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

namespace SyncAmplification5

open SynchronizedGaps
open Maynard.PrimeDifferenceLimits Maynard.SixthConsecutive

/-- A single interval works for *every* arbitrarily slow divergent binary
cofactor bound and arbitrary positive modulus sequence.  All gaps are
simultaneously consecutive at each scale with quantitative multiplicity. -/
theorem robust_quantitative_initial_strict {r : ℕ}
    (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t)
    (L : Fin r → ℝ) (hL : ∀ s, L s ≠ 0)
    (hlog : ∀ s, Tendsto (fun t : ℕ => Real.log (f s t : ℝ) /
      Real.log (tower t : ℝ)) atTop (𝓝 (L s))) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∀ g : ℕ → ℕ, Tendsto g atTop atTop →
      ∀ q : ℕ → ℕ, (∀ n, 0 < q n) →
        ∃ (t d : ℕ → ℕ) (m : Fin r → ℕ → ℕ), StrictMono t ∧ StrictMono d ∧
          (∀ n, 0 < d n) ∧ (∀ n i, i ≤ n → q i ∣ d n) ∧
          (∀ n, BinaryStructured g (t n) (d n)) ∧
          (∀ n, 2 ^ (t n - g (t n)) ∣ d n) ∧
          (∀ n p, p.Prime → p ∣ d n → p ≤ max 2 (g (t n))) ∧
          (∀ s, StrictMono (m s)) ∧
          (∀ n s, f s (t n) < Nat.nth Nat.Prime (m s n) ∧
            Nat.nth Nat.Prime (m s n) ≤ 3 * f s (t n) ∧ primeGap (m s n) = d n) ∧
          (∀ n s, gapCountLower (f s (t n)) ≤
            ((gapPrimes (f s (t n)) (d n)).card : ℝ)) ∧
          Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) ∧
          (∀ s, Tendsto (fun n => Erdos5.normalizedGap (m s n)) atTop (𝓝 (C / L s))) := by
  classical
  have hf : ∀ s, Tendsto (f s) atTop atTop := dominating_scales_tendsto f hdom
  obtain ⟨c, hc, hcw, hset⟩ := universal_robust_grid_initial_interval f hdom
  refine ⟨c, hc, hcw, ?_⟩
  intro C hC hCc g hg q hq
  have hmem : C ∈ universalStructuredSet f g := by
    apply Set.mem_iInter.mpr
    intro n
    exact universalRobustGridSet_sub_structuredSet f hdom g hg
      (Nat.factorial_pos n) (hset ⟨hC, hCc⟩)
  obtain ⟨t, d, ht, hdmono, hd, hdiv, hs, hgaps, hlim⟩ :=
    universalStructuredSet_sequence f g hmem q hq
  have hex (s : Fin r) : ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      (∀ n, f s (t n) < Nat.nth Nat.Prime (m n) ∧
        Nat.nth Nat.Prime (m n) ≤ 3 * f s (t n) ∧ primeGap (m n) = d n) ∧
      Tendsto (fun n => Erdos5.normalizedGap (m n)) atTop (𝓝 (C / L s)) :=
    joint_sequence_scale_indices f s (hf s) (hL s) (hlog s) t d ht hd
      (fun n => (hgaps n s).1) hlim
  choose m hm hbound htarget using hex
  obtain ⟨φ, hφ, hmono⟩ := finite_common_strictMono m hm
  refine ⟨t ∘ φ, d ∘ φ, (fun s => m s ∘ φ), ht.comp hφ, hdmono.comp hφ, ?_, ?_,
    ?_, ?_, ?_, hmono, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hd (φ n)
  · intro n i hi
    exact hdiv (φ n) i (hi.trans (hφ.id_le n))
  · intro n
    exact hs (φ n)
  · intro n
    exact binary_structured_pow_dvd (hs (φ n))
  · intro n p hp hpd
    exact binary_structured_prime_factor_bound (hd (φ n)) (hs (φ n)) hp hpd
  · intro n s
    exact hbound s (φ n)
  · intro n s
    exact (hgaps (φ n) s).2
  · simpa only [Function.comp_def] using hlim.comp hφ.tendsto_atTop
  · intro s
    simpa only [Function.comp_def] using (htarget s).comp hφ.tendsto_atTop

#print axioms robust_quantitative_initial_strict

end SyncAmplification5
