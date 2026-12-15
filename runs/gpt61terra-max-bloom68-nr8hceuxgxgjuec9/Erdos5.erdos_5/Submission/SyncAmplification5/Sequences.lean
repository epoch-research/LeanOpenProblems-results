import Submission.SyncAmplification5.DivisibleInterval

/-!
# Diagonal divisibility with one positive synchronized interval

The modulus at the `n`th stage may be any prescribed positive integer, even
one that grows extremely rapidly with `n`.  The parameter at which the gap
is produced may be much larger still.  No dependence on the *scale parameter*
is claimed for the modulus.
-/

open Filter Finset Set Real
open scoped Topology
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace SyncAmplification5

open SynchronizedGaps
open Maynard.PrimeDifferenceLimits Maynard.SixthConsecutive

/-- Simultaneously realize any member of the universal divisible set, with
arbitrarily prescribed stagewise positive moduli.  Both the scale parameter
and the shared raw gap are strictly increasing, including at target zero. -/
theorem universalDivSet_sequence {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t)
    {C : ℝ} (hC : 0 ≤ C) (hmem : C ∈ universalDivSet f)
    (q : ℕ → ℕ) (hq : ∀ n, 0 < q n) :
    ∃ t d : ℕ → ℕ, StrictMono t ∧ StrictMono d ∧
      (∀ n, 0 < d n) ∧ (∀ n i, i ≤ n → q i ∣ d n) ∧
      (∀ n s, GapAt (f s (t n)) (d n)) ∧
      Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) := by
  classical
  let K : ℕ → ℕ := fun n => (Finset.range (n + 1)).sup q
  have hKdiv (n i : ℕ) (hi : i ≤ n) : q i ∣ (K n).factorial := by
    apply Nat.dvd_factorial (hq i)
    apply Finset.le_sup (f := q)
    exact Finset.mem_range.mpr (by omega)
  have hstage (n : ℕ) : ∃ t : ℕ, n ≤ t ∧ ∃ d : ℕ, n ≤ d ∧ 0 < d ∧
      (K n).factorial ∣ d ∧ |(d : ℝ) / Real.log (tower t : ℝ) - C| < 1 / ((n : ℝ) + 1) ∧
      ∀ s : Fin r, GapAt (f s t) d := by
    exact divisibleSet_approx_unbounded f hdom (Nat.factorial_pos (K n)) hC
      ((Set.mem_iInter.mp hmem) (K n)) (1 / ((n : ℝ) + 1)) (by positivity) n n
  choose t ht d hd hdpos hddiv hclose hgap using hstage
  have htinf : Tendsto t atTop atTop := Filter.tendsto_atTop_mono ht tendsto_id
  have hdinf : Tendsto d atTop atTop := Filter.tendsto_atTop_mono hd tendsto_id
  have hlim : Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' ?_ ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Filter.Eventually.of_forall (fun _ => dist_nonneg)
    · exact Filter.Eventually.of_forall (fun n => by
        simpa only [Real.dist_eq] using (hclose n).le)
  obtain ⟨φ, hφ, htmono⟩ := Filter.strictMono_subseq_of_tendsto_atTop htinf
  obtain ⟨ψ, hψ, hdmono⟩ := Filter.strictMono_subseq_of_tendsto_atTop
    (hdinf.comp hφ.tendsto_atTop)
  let u : ℕ → ℕ := φ ∘ ψ
  have hu : StrictMono u := hφ.comp hψ
  refine ⟨t ∘ u, d ∘ u, htmono.comp hψ, hdmono, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hdpos (u n)
  · intro n i hi
    have hiu : i ≤ u n := hi.trans (hu.id_le n)
    exact (hKdiv (u n) i hiu).trans (hddiv (u n))
  · intro n s
    exact hgap (u n) s
  · simpa only [Function.comp_def] using hlim.comp hu.tendsto_atTop

/-- The same interval works for all targets and all positive modulus
sequences.  The scale family is fixed before the endpoint is chosen. -/
theorem universal_divisible_initial_sequences {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∀ q : ℕ → ℕ, (∀ n, 0 < q n) →
        ∃ t d : ℕ → ℕ, StrictMono t ∧ StrictMono d ∧
          (∀ n, 0 < d n) ∧ (∀ n i, i ≤ n → q i ∣ d n) ∧
          (∀ n s, GapAt (f s (t n)) (d n)) ∧
          Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) := by
  obtain ⟨c, hc, hcw, hset⟩ := universal_divisible_initial_interval f hdom
  refine ⟨c, hc, hcw, ?_⟩
  intro C hC hCc q hq
  exact universalDivSet_sequence f hdom hC (hset ⟨hC, hCc⟩) q hq

/-- For finite log-comparable scales, the same shared and increasingly
divisible raw gaps have the corresponding limits in the *exact* `log n`
normalization of `Submission/Spec.lean`, with every index sequence strictly
increasing. -/
theorem universal_divisible_initial_strict {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t)
    (L : Fin r → ℝ) (hL : ∀ s, L s ≠ 0)
    (hlog : ∀ s, Tendsto (fun t : ℕ => Real.log (f s t : ℝ) /
      Real.log (tower t : ℝ)) atTop (𝓝 (L s))) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∀ q : ℕ → ℕ, (∀ n, 0 < q n) →
        ∃ (t d : ℕ → ℕ) (m : Fin r → ℕ → ℕ), StrictMono t ∧ StrictMono d ∧
          (∀ n, 0 < d n) ∧ (∀ n i, i ≤ n → q i ∣ d n) ∧
          (∀ s, StrictMono (m s)) ∧
          (∀ n s, f s (t n) < Nat.nth Nat.Prime (m s n) ∧
            Nat.nth Nat.Prime (m s n) ≤ 3 * f s (t n) ∧ primeGap (m s n) = d n) ∧
          Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) ∧
          (∀ s, Tendsto (fun n => Erdos5.normalizedGap (m s n)) atTop (𝓝 (C / L s))) := by
  classical
  have hf : ∀ s, Tendsto (f s) atTop atTop := dominating_scales_tendsto f hdom
  obtain ⟨c, hc, hcw, hs⟩ := universal_divisible_initial_sequences f hdom
  refine ⟨c, hc, hcw, ?_⟩
  intro C hC hCc q hq
  obtain ⟨t, d, ht, hdmono, hd, hdiv, hgaps, hlim⟩ := hs C hC hCc q hq
  have hex (s : Fin r) : ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      (∀ n, f s (t n) < Nat.nth Nat.Prime (m n) ∧
        Nat.nth Nat.Prime (m n) ≤ 3 * f s (t n) ∧ primeGap (m n) = d n) ∧
      Tendsto (fun n => Erdos5.normalizedGap (m n)) atTop (𝓝 (C / L s)) :=
    joint_sequence_scale_indices f s (hf s) (hL s) (hlog s) t d ht hd
      (fun n => hgaps n s) hlim
  choose m hm hbound htarget using hex
  obtain ⟨φ, hφ, hmono⟩ := finite_common_strictMono m hm
  refine ⟨t ∘ φ, d ∘ φ, (fun s => m s ∘ φ), ht.comp hφ, hdmono.comp hφ, ?_, ?_,
    hmono, ?_, ?_, ?_⟩
  · intro n
    exact hd (φ n)
  · intro n i hi
    exact hdiv (φ n) i (hi.trans (hφ.id_le n))
  · intro n s
    exact hbound s (φ n)
  · simpa only [Function.comp_def] using hlim.comp hφ.tendsto_atTop
  · intro s
    simpa only [Function.comp_def] using (htarget s).comp hφ.tendsto_atTop

/-- Integral power scales give the exact displayed ratios `C / q_s`. -/
theorem power_universal_divisible_initial_strict {r : ℕ} (a : Fin r → ℕ)
    (ha : ∀ s, 0 < a s) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∀ q : ℕ → ℕ, (∀ n, 0 < q n) →
        ∃ (t d : ℕ → ℕ) (m : Fin r → ℕ → ℕ), StrictMono t ∧ StrictMono d ∧
          (∀ n, 0 < d n) ∧ (∀ n i, i ≤ n → q i ∣ d n) ∧
          (∀ s, StrictMono (m s)) ∧
          (∀ n s, tower (t n) ^ a s < Nat.nth Nat.Prime (m s n) ∧
            Nat.nth Nat.Prime (m s n) ≤ 3 * tower (t n) ^ a s ∧ primeGap (m s n) = d n) ∧
          Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) ∧
          (∀ s, Tendsto (fun n => Erdos5.normalizedGap (m s n)) atTop (𝓝 (C / (a s : ℝ)))) := by
  let f : Fin r → ℕ → ℕ := fun s t => tower t ^ a s
  have hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t := by
    filter_upwards [] with t s
    exact Nat.le_self_pow (by have := ha s; omega) _
  have hnonzero : ∀ s, (a s : ℝ) ≠ 0 := by
    intro s
    exact_mod_cast (ne_of_gt (ha s))
  have hlog : ∀ s, Tendsto (fun t : ℕ => Real.log (f s t : ℝ) /
      Real.log (tower t : ℝ)) atTop (𝓝 (a s : ℝ)) := fun s => tower_power_log_ratio (a s)
  exact universal_divisible_initial_strict f hdom (fun s => (a s : ℝ)) hnonzero hlog

#print axioms universalDivSet_sequence
#print axioms universal_divisible_initial_strict
#print axioms power_universal_divisible_initial_strict

end SyncAmplification5
