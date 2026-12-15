import Submission.SynchronizedGaps.Sequence

/-!
# The synchronized gaps and the exact specification normalization

A base-log joint limit `C` gives an actual consecutive-gap limit `C / L`
at any component scale for which `log(scale) / log(tower) → L ≠ 0`.
The already constructed common raw-gap sequence is used; primes are not
obtained by reindexing.  The final change from `log p` to `log` of the
prime's index uses the independently proved prime-number-theorem bridge.
-/

open Filter Finset Set Real
open scoped Topology
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace SynchronizedGaps

open Maynard.PrimeDifferenceLimits Maynard.MovingGaps Maynard.SixthConsecutive

/-- An actual jointly realized raw-gap sequence gives the corresponding
component-scale limit in `Erdos5.limitPointSet`. -/
theorem joint_sequence_scale_indices {r : ℕ} (f : Fin r → ℕ → ℕ)
    (s : Fin r) (hfs : Tendsto (f s) atTop atTop) {C L : ℝ} (hL : L ≠ 0)
    (hlog : Tendsto (fun t : ℕ => Real.log (f s t : ℝ) /
      Real.log (tower t : ℝ)) atTop (𝓝 L))
    (t d : ℕ → ℕ) (ht : StrictMono t) (hd : ∀ n, 0 < d n)
    (hgap : ∀ n, GapAt (f s (t n)) (d n))
    (hlim : Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ))
      atTop (𝓝 C)) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      (∀ n, f s (t n) < Nat.nth Nat.Prime (m n) ∧
        Nat.nth Nat.Prime (m n) ≤ 3 * f s (t n) ∧ primeGap (m n) = d n) ∧
      Tendsto (fun n => Erdos5.normalizedGap (m n)) atTop (𝓝 (C / L)) := by
  classical
  choose p hp1 hp2 hp hpnext hvoid using hgap
  let A : ℕ → ℕ := fun n => f s (t n)
  let m : ℕ → ℕ := fun n => Nat.count Nat.Prime (p n)
  have htinf : Tendsto t atTop atTop := ht.tendsto_atTop
  have hA : Tendsto A atTop atTop := hfs.comp htinf
  have hpnth (n : ℕ) : Nat.nth Nat.Prime (m n) = p n := Nat.nth_count (hp n)
  have hgapidx (n : ℕ) : primeGap (m n) = d n := by
    have h := consecutive_gap_at_count (hp n) (hpnext n)
      (show p n < p n + d n by have := hd n; omega) (hvoid n)
    change primeGap (m n) = p n + d n - p n at h
    simpa only [Nat.add_sub_cancel_left] using h
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hA.eventually_ge_atTop (Nat.nth Nat.Prime M)] with n hn
    have hle : Nat.nth Nat.Prime M ≤ p n := by
      have := hp1 n
      dsimp [A] at hn
      omega
    exact (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1 (by
      rw [hpnth n]
      exact hle)
  have hbound : ∀ᶠ n : ℕ in atTop, A n ≤ p n ∧ p n ≤ 3 * A n :=
    Filter.Eventually.of_forall (fun n => ⟨(hp1 n).le, hp2 n⟩)
  have hlogs := log_ratio_of_dyadic_bounds A p hA hbound
  have hbase : Tendsto (fun n : ℕ => Real.log (f s (t n) : ℝ) /
      Real.log (tower (t n) : ℝ)) atTop (𝓝 L) := hlog.comp htinf
  have hgapA : Tendsto (fun n : ℕ => (d n : ℝ) / Real.log (A n : ℝ))
      atTop (𝓝 (C / L)) := by
    have h := hlim.div hbase hL
    apply h.congr'
    filter_upwards [hA.eventually_ge_atTop 2,
      (tendsto_tower.comp htinf).eventually_ge_atTop 2] with n hn ha
    change 2 ≤ tower (t n) at ha
    have hlogA : Real.log (A n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < A n by omega))).ne'
    have hlogT : Real.log (tower (t n) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < tower (t n) by omega))).ne'
    change ((d n : ℝ) / Real.log (tower (t n) : ℝ)) /
      (Real.log (A n : ℝ) / Real.log (tower (t n) : ℝ)) = _
    field_simp
  have hgapP : Tendsto (fun n : ℕ => (d n : ℝ) / Real.log (p n : ℝ))
      atTop (𝓝 (C / L)) := by
    have h := hgapA.div hlogs (by norm_num : (1 : ℝ) ≠ 0)
    simp only [div_one] at h
    apply h.congr'
    filter_upwards [hA.eventually_ge_atTop 2] with n hn
    have hlogA : Real.log (A n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < A n by omega))).ne'
    have hpR : (1 : ℝ) < p n := by exact_mod_cast (hp n).one_lt
    have hlogp : Real.log (p n : ℝ) ≠ 0 := (Real.log_pos hpR).ne'
    change ((d n : ℝ) / Real.log (A n : ℝ)) /
      (Real.log (p n : ℝ) / Real.log (A n : ℝ)) = _
    field_simp
  have hlogIndex := Erdos5BoundsLogNorm.log_prime_over_log_index.comp hm
  have htarget : Tendsto (fun n => Erdos5.normalizedGap (m n))
      atTop (𝓝 (C / L)) := by
    have h := hgapP.mul hlogIndex
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [] with n
    have hpR : (1 : ℝ) < p n := by exact_mod_cast (hp n).one_lt
    have hlogp : Real.log (p n : ℝ) ≠ 0 := (Real.log_pos hpR).ne'
    change (d n : ℝ) / Real.log (p n : ℝ) *
      (Real.log (Nat.nth Nat.Prime (m n) : ℝ) / Real.log (m n : ℝ)) = _
    rw [hpnth n]
    dsimp [Erdos5.normalizedGap]
    rw [hgapidx n]
    field_simp
  refine ⟨m, hm, ?_, htarget⟩
  intro n
  rw [hpnth n]
  exact ⟨hp1 n, hp2 n, hgapidx n⟩

/-- The same result as membership in the exact target limit set. -/
theorem joint_sequence_scale_limit {r : ℕ} (f : Fin r → ℕ → ℕ)
    (s : Fin r) (hfs : Tendsto (f s) atTop atTop) {C L : ℝ} (hL : L ≠ 0)
    (hlog : Tendsto (fun t : ℕ => Real.log (f s t : ℝ) /
      Real.log (tower t : ℝ)) atTop (𝓝 L))
    (t d : ℕ → ℕ) (ht : StrictMono t) (hd : ∀ n, 0 < d n)
    (hgap : ∀ n, GapAt (f s (t n)) (d n))
    (hlim : Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ))
      atTop (𝓝 C)) :
    C / L ∈ Erdos5.limitPointSet := by
  obtain ⟨m, hm, _, htarget⟩ :=
    joint_sequence_scale_indices f s hfs hL hlog t d ht hd hgap hlim
  change MapClusterPt (C / L) atTop Erdos5.normalizedGap
  apply MapClusterPt.of_comp hm
  simpa only [Function.comp_def] using htarget.mapClusterPt

/-- Every joint limit is an exact spec limit after the component's
logarithmic scale factor is taken into account. -/
theorem jointSet_scaled_mem_limitPointSet {r : ℕ} (f : Fin r → ℕ → ℕ)
    (s : Fin r) (hfs : Tendsto (f s) atTop atTop) {C L : ℝ} (hL : L ≠ 0)
    (hlog : Tendsto (fun t : ℕ => Real.log (f s t : ℝ) /
      Real.log (tower t : ℝ)) atTop (𝓝 L)) (hC : C ∈ jointSet f) :
    C / L ∈ Erdos5.limitPointSet := by
  obtain ⟨t, d, ht, hd, hgap, hlim⟩ := jointSet_sequence f hC
  exact joint_sequence_scale_limit f s hfs hL hlog t d ht hd (fun n => hgap n s) hlim

/-- At finite log-comparable scales the same raw gaps have the corresponding
limits in the exact `log`-of-index normalization, on one common parameter
sequence.  Index sequences tend to infinity but are not claimed monotone. -/
theorem joint_initial_interval_indices {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t)
    (L : Fin r → ℝ) (hL : ∀ s, L s ≠ 0)
    (hlog : ∀ s, Tendsto (fun t : ℕ => Real.log (f s t : ℝ) /
      Real.log (tower t : ℝ)) atTop (𝓝 (L s))) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ (t d : ℕ → ℕ) (m : Fin r → ℕ → ℕ), StrictMono t ∧
        (∀ n, 0 < d n) ∧ (∀ s, Tendsto (m s) atTop atTop) ∧
        (∀ n s, f s (t n) < Nat.nth Nat.Prime (m s n) ∧
          Nat.nth Nat.Prime (m s n) ≤ 3 * f s (t n) ∧ primeGap (m s n) = d n) ∧
        Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) ∧
        (∀ s, Tendsto (fun n => Erdos5.normalizedGap (m s n)) atTop (𝓝 (C / L s))) := by
  classical
  have hf : ∀ s, Tendsto (f s) atTop atTop := dominating_scales_tendsto f hdom
  obtain ⟨c, hc, hcw, hs⟩ := joint_initial_interval_sequences f hdom
  refine ⟨c, hc, hcw, ?_⟩
  intro C hC hCc
  obtain ⟨t, d, ht, hd, hgaps, hlim⟩ := hs C hC hCc
  have hex (s : Fin r) : ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      (∀ n, f s (t n) < Nat.nth Nat.Prime (m n) ∧
        Nat.nth Nat.Prime (m n) ≤ 3 * f s (t n) ∧ primeGap (m n) = d n) ∧
      Tendsto (fun n => Erdos5.normalizedGap (m n)) atTop (𝓝 (C / L s)) :=
    joint_sequence_scale_indices f s (hf s) (hL s) (hlog s) t d ht hd
      (fun n => hgaps n s) hlim
  choose m hm hbound htarget using hex
  exact ⟨t, d, m, ht, hd, hm, fun n s => hbound s n, hlim, htarget⟩

/-- A common extraction makes every index sequence strictly increasing while
retaining the exact same raw gaps at all scales and the limits `C / L s`. -/
theorem joint_initial_interval_strict {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t)
    (L : Fin r → ℝ) (hL : ∀ s, L s ≠ 0)
    (hlog : ∀ s, Tendsto (fun t : ℕ => Real.log (f s t : ℝ) /
      Real.log (tower t : ℝ)) atTop (𝓝 (L s))) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ (t d : ℕ → ℕ) (m : Fin r → ℕ → ℕ), StrictMono t ∧
        (∀ n, 0 < d n) ∧ (∀ s, StrictMono (m s)) ∧
        (∀ n s, f s (t n) < Nat.nth Nat.Prime (m s n) ∧
          Nat.nth Nat.Prime (m s n) ≤ 3 * f s (t n) ∧ primeGap (m s n) = d n) ∧
        Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) ∧
        (∀ s, Tendsto (fun n => Erdos5.normalizedGap (m s n)) atTop (𝓝 (C / L s))) := by
  obtain ⟨c, hc, hcw, hs⟩ := joint_initial_interval_indices f hdom L hL hlog
  refine ⟨c, hc, hcw, ?_⟩
  intro C hC hCc
  obtain ⟨t, d, m, ht, hd, hm, hbound, hlim, htarget⟩ := hs C hC hCc
  obtain ⟨φ, hφ, hmono⟩ := finite_common_strictMono m hm
  refine ⟨t ∘ φ, d ∘ φ, (fun s => m s ∘ φ), ht.comp hφ, ?_, hmono, ?_, ?_, ?_⟩
  · intro n
    exact hd (φ n)
  · intro n s
    exact hbound (φ n) s
  · simpa only [Function.comp_def] using hlim.comp hφ.tendsto_atTop
  · intro s
    simpa only [Function.comp_def] using (htarget s).comp hφ.tendsto_atTop

/-- Integer power scales have the advertised exact logarithmic ratios. -/
theorem tower_power_log_ratio (q : ℕ) :
    Tendsto (fun t : ℕ => Real.log ((tower t ^ q : ℕ) : ℝ) /
      Real.log (tower t : ℝ)) atTop (𝓝 (q : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_tower.eventually_ge_atTop 2] with t ht
  have hlog : Real.log (tower t : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < tower t by omega))).ne'
  rw [Nat.cast_pow, Real.log_pow]
  field_simp

/-- Explicit power-scale form.  One common sequence of positive raw gap
values realizes all the indicated normalized target ratios simultaneously. -/
theorem power_joint_initial_interval_indices {r : ℕ} (q : Fin r → ℕ)
    (hq : ∀ s, 0 < q s) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ (t d : ℕ → ℕ) (m : Fin r → ℕ → ℕ), StrictMono t ∧
        (∀ n, 0 < d n) ∧ (∀ s, Tendsto (m s) atTop atTop) ∧
        (∀ n s, tower (t n) ^ q s < Nat.nth Nat.Prime (m s n) ∧
          Nat.nth Nat.Prime (m s n) ≤ 3 * tower (t n) ^ q s ∧
          primeGap (m s n) = d n) ∧
        Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) ∧
        (∀ s, Tendsto (fun n => Erdos5.normalizedGap (m s n))
          atTop (𝓝 (C / (q s : ℝ)))) := by
  let f : Fin r → ℕ → ℕ := fun s t => tower t ^ q s
  have hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t := by
    filter_upwards [] with t s
    exact Nat.le_self_pow (by have := hq s; omega) _
  have hnonzero : ∀ s, (q s : ℝ) ≠ 0 := by
    intro s
    exact_mod_cast (ne_of_gt (hq s))
  have hlog : ∀ s, Tendsto (fun t : ℕ => Real.log (f s t : ℝ) /
      Real.log (tower t : ℝ)) atTop (𝓝 (q s : ℝ)) := fun s => tower_power_log_ratio (q s)
  exact joint_initial_interval_indices f hdom (fun s => (q s : ℝ)) hnonzero hlog

/-- Strict-index power-scale specialization, in the specification's exact
normalization and with the raw gap shared at every index. -/
theorem power_joint_initial_interval_strict {r : ℕ} (q : Fin r → ℕ)
    (hq : ∀ s, 0 < q s) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ (t d : ℕ → ℕ) (m : Fin r → ℕ → ℕ), StrictMono t ∧
        (∀ n, 0 < d n) ∧ (∀ s, StrictMono (m s)) ∧
        (∀ n s, tower (t n) ^ q s < Nat.nth Nat.Prime (m s n) ∧
          Nat.nth Nat.Prime (m s n) ≤ 3 * tower (t n) ^ q s ∧
          primeGap (m s n) = d n) ∧
        Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) ∧
        (∀ s, Tendsto (fun n => Erdos5.normalizedGap (m s n))
          atTop (𝓝 (C / (q s : ℝ)))) := by
  let f : Fin r → ℕ → ℕ := fun s t => tower t ^ q s
  have hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t := by
    filter_upwards [] with t s
    exact Nat.le_self_pow (by have := hq s; omega) _
  have hnonzero : ∀ s, (q s : ℝ) ≠ 0 := by
    intro s
    exact_mod_cast (ne_of_gt (hq s))
  have hlog : ∀ s, Tendsto (fun t : ℕ => Real.log (f s t : ℝ) /
      Real.log (tower t : ℝ)) atTop (𝓝 (q s : ℝ)) := fun s => tower_power_log_ratio (q s)
  exact joint_initial_interval_strict f hdom (fun s => (q s : ℝ)) hnonzero hlog

#print axioms joint_sequence_scale_indices
#print axioms joint_sequence_scale_limit
#print axioms jointSet_scaled_mem_limitPointSet
#print axioms joint_initial_interval_indices
#print axioms joint_initial_interval_strict
#print axioms tower_power_log_ratio
#print axioms power_joint_initial_interval_indices
#print axioms power_joint_initial_interval_strict

end SynchronizedGaps
