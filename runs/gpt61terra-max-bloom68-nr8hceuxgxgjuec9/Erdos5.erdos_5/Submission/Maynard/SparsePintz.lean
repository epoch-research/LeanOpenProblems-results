import Submission.Maynard.GridGeometry
import Submission.Maynard.PintzReduction

/-!
# A sparse-grid reduction of Pintz's consecutive-gap input

The proposition `SparseGridConsecutive` is treated as an analytic input in
this module; `Maynard.UniformConsecutive` later proves it for a positive
explicitly constructed window.
It asks for consecutive prime endpoints only for factorial multiples of a
single power-of-two dilate, only on a cofinal set of doubly exponential
scales, and only for logarithmic widths up to `η`.  The verified moving
Maynard theorem already supplies two prime tuple entries on every large
scale, but does not rule out primes between them.

This module proves that this restricted input suffices for Pintz's initial
interval in the exact `log n` normalization.  It also proves that the much
stronger all-tuples, all-large-scales input previously formulated in
`PintzReduction` implies this sparse input.  This module itself does not
assert the consecutive-gap input unconditionally.
-/

open Filter Finset Set Real
open scoped Topology

namespace Maynard.SparsePintz

open Maynard.SmoothDilates Maynard.PrimeDifferenceLimits Maynard.GridGeometry
open Maynard.MovingGaps Maynard.PintzReduction Maynard.LimitGeometry

/-- A moving consecutive-prime bridge allowing an arbitrary cofinal sequence
of ambient scales. -/
theorem cluster_of_scaled_moving_endpoints {X s₁ s₂ : ℕ → ℕ} {α β : ℝ}
    (hX : Tendsto X atTop atTop)
    (h₁ : Tendsto (fun t : ℕ => (s₁ t : ℝ) / Real.log (X t : ℝ)) atTop (𝓝 α))
    (h₂ : Tendsto (fun t : ℕ => (s₂ t : ℝ) / Real.log (X t : ℝ)) atTop (𝓝 β))
    (hsize : ∀ᶠ t : ℕ in atTop, s₁ t ≤ X t)
    (hfreq : ∃ᶠ t : ℕ in atTop, ∃ n : ℕ,
      X t ≤ n ∧ n ≤ 2 * X t ∧ s₁ t < s₂ t ∧
      (n + s₁ t).Prime ∧ (n + s₂ t).Prime ∧
      ∀ r : ℕ, n + s₁ t < r → r < n + s₂ t → ¬ r.Prime) :
    β - α ∈ Erdos5.limitPointSet := by
  classical
  obtain ⟨J, hJmono, hJprop⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose n hnlow hnhigh hshift hp hq hvoid using hJprop
  let p : ℕ → ℕ := fun i => n i + s₁ (J i)
  let q : ℕ → ℕ := fun i => n i + s₂ (J i)
  let m : ℕ → ℕ := fun i => Nat.count Nat.Prime (p i)
  have hJ : Tendsto J atTop atTop := hJmono.tendsto_atTop
  have hXJ : Tendsto (fun i => X (J i)) atTop atTop := hX.comp hJ
  have hpnth (i : ℕ) : Nat.nth Nat.Prime (m i) = p i := Nat.nth_count (hp i)
  have hgap (i : ℕ) : primeGap (m i) = s₂ (J i) - s₁ (J i) := by
    have h := consecutive_gap_at_count (hp i) (hq i)
      (show n i + s₁ (J i) < n i + s₂ (J i) from Nat.add_lt_add_left (hshift i) _) (hvoid i)
    change primeGap (m i) = q i - p i at h
    have he : q i - p i = s₂ (J i) - s₁ (J i) := by dsimp [p, q]; omega
    exact h.trans he
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [hXJ.eventually_ge_atTop (Nat.nth Nat.Prime M)] with i hi
    have hle : Nat.nth Nat.Prime M ≤ p i := by
      have := hnlow i
      dsimp [p]
      omega
    exact (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1 (by
      rw [hpnth i]
      exact hle)
  have hpbound : ∀ᶠ i : ℕ in atTop, X (J i) ≤ p i ∧ p i ≤ 3 * X (J i) := by
    filter_upwards [hJ.eventually hsize] with i hs
    dsimp [p]
    have := hnlow i
    have := hnhigh i
    omega
  have hlogs := log_ratio_of_dyadic_bounds (fun i => X (J i)) p hXJ hpbound
  have hdiff : Tendsto (fun i => (s₂ (J i) : ℝ) / Real.log (X (J i) : ℝ) -
      (s₁ (J i) : ℝ) / Real.log (X (J i) : ℝ)) atTop (𝓝 (β - α)) :=
    (h₂.sub h₁).comp hJ
  have hgapX : Tendsto (fun i => (primeGap (m i) : ℝ) / Real.log (X (J i) : ℝ))
      atTop (𝓝 (β - α)) := by
    apply hdiff.congr'
    filter_upwards [] with i
    rw [hgap i, Nat.cast_sub (hshift i).le, sub_div]
  have hgapP : Tendsto (fun i => (primeGap (m i) : ℝ) / Real.log (p i : ℝ))
      atTop (𝓝 (β - α)) := by
    have h := hgapX.div hlogs (by norm_num : (1 : ℝ) ≠ 0)
    simp only [div_one] at h
    apply h.congr'
    filter_upwards [hXJ.eventually_ge_atTop 2] with i hi
    have hlogX : Real.log (X (J i) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < X (J i) by omega))).ne'
    have hpR : (1 : ℝ) < p i := by exact_mod_cast (hp i).one_lt
    have hlogp : Real.log (p i : ℝ) ≠ 0 := (Real.log_pos hpR).ne'
    change ((primeGap (m i) : ℝ) / Real.log (X (J i) : ℝ)) /
      (Real.log (p i : ℝ) / Real.log (X (J i) : ℝ)) = _
    field_simp
  have hlogIndex := Erdos5BoundsLogNorm.log_prime_over_log_index.comp hm
  have htarget : Tendsto (fun i => Erdos5.normalizedGap (m i)) atTop (𝓝 (β - α)) := by
    have h := hgapP.mul hlogIndex
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [] with i
    have hpR : (1 : ℝ) < p i := by exact_mod_cast (hp i).one_lt
    have hlogp : Real.log (p i : ℝ) ≠ 0 := (Real.log_pos hpR).ne'
    change (primeGap (m i) : ℝ) / Real.log (p i : ℝ) *
      (Real.log (Nat.nth Nat.Prime (m i) : ℝ) / Real.log (m i : ℝ)) = _
    rw [hpnth i]
    dsimp [Erdos5.normalizedGap]
    field_simp
  change MapClusterPt (β - α) atTop Erdos5.normalizedGap
  apply MapClusterPt.of_comp hm
  simpa only [Function.comp_def] using htarget.mapClusterPt

/-- The restricted consecutive-prime input.  It ranges only over
factorial-grid tuples and only cofinally many doubly exponential scales.
This is a proposition, not an axiom.  A later module proves the required
positive-window instance. -/
def SparseGridConsecutive (η : ℝ) : Prop :=
  ∀ᶠ b : ℕ in atTop, ∀ a : Fin 10000 → ℕ,
    StrictMono a → (∀ i, Nat.factorial 10000 ∣ a i) →
    (∀ i, (a i : ℝ) * gridStep b ≤ η) →
    ∃ᶠ t : ℕ in atTop, ∃ i j : Fin 10000, i < j ∧ ∃ n : ℕ,
      tower t ≤ n ∧ n ≤ 2 * tower t ∧
      a i * twoDilate b (tower t) < a j * twoDilate b (tower t) ∧
      (n + a i * twoDilate b (tower t)).Prime ∧
      (n + a j * twoDilate b (tower t)).Prime ∧
      ∀ r : ℕ, n + a i * twoDilate b (tower t) < r →
        r < n + a j * twoDilate b (tower t) → ¬ r.Prime

/-- The sparse input supplies the factorial-grid difference property for the
actual consecutive prime-gap limit set. -/
theorem gap_grid_property_of_sparse {η : ℝ} (hsparse : SparseGridConsecutive η) :
    GridDifferenceProperty Erdos5.limitPointSet 10000 η := by
  filter_upwards [hsparse] with b hb
  intro a hmono hmul hbound
  have hfreq0 := hb a hmono hmul hbound
  have hfreq1 : ∃ᶠ t : ℕ in atTop,
      ∃ ij : Fin 10000 × Fin 10000, ij.1 < ij.2 ∧ ∃ n : ℕ,
        tower t ≤ n ∧ n ≤ 2 * tower t ∧
        a ij.1 * twoDilate b (tower t) < a ij.2 * twoDilate b (tower t) ∧
        (n + a ij.1 * twoDilate b (tower t)).Prime ∧
        (n + a ij.2 * twoDilate b (tower t)).Prime ∧
        ∀ r : ℕ, n + a ij.1 * twoDilate b (tower t) < r →
          r < n + a ij.2 * twoDilate b (tower t) → ¬ r.Prime := by
    apply hfreq0.mono
    intro t ht
    obtain ⟨i, j, hij, hn⟩ := ht
    exact ⟨(i, j), hij, hn⟩
  obtain ⟨ij, hijfreq⟩ := Filter.frequently_exists.1 hfreq1
  obtain ⟨t, ht⟩ := hijfreq.exists
  have hij : ij.1 < ij.2 := ht.1
  have hfreq := hijfreq.mono (fun _ h => h.2)
  have hratio (i : Fin 10000) : Tendsto (fun t : ℕ =>
      ((a i * twoDilate b (tower t) : ℕ) : ℝ) / Real.log (tower t : ℝ))
      atTop (𝓝 ((a i : ℝ) * gridStep b)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b] with t ht
    rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio ht]
  have hsize : ∀ᶠ t : ℕ in atTop, a ij.1 * twoDilate b (tower t) ≤ tower t := by
    have h := eventually_dilates_le_scale a (twoDilate b) ((Real.log 2)⁻¹)
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) (eventually_twoDilate_size b)
    exact (tendsto_tower.eventually h).mono (fun t ht => ht ij.1)
  have hmem := cluster_of_scaled_moving_endpoints tendsto_tower (hratio ij.1)
    (hratio ij.2) hsize hfreq
  exact ⟨ij.1, ij.2, hij, by simpa only [sub_mul] using hmem⟩

/-- The exact initial-interval conclusion of the specification follows from
this explicitly displayed sparse, consecutive-prime input. -/
theorem initial_subsequences_of_sparse_grid {η : ℝ} (hη : 0 < η)
    (hsparse : SparseGridConsecutive η) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) := by
  have ha : 0 < η / 2 := by linarith
  have hlocal := local_differences_of_grid isClosed_setOfPred_clusterPt
    (show η / 2 ≤ η by linarith) (gap_grid_property_of_sparse hsparse)
  obtain ⟨c, hc, hset⟩ := initial_interval_of_local_differences Erdos5.limitPointSet
    isClosed_setOfPred_clusterPt zero_mem_limitPointSet ha hlocal
  refine ⟨c, hc, ?_⟩
  intro C hC hCc
  have hcluster : MapClusterPt C atTop Erdos5.normalizedGap := hset ⟨hC, hCc⟩
  obtain ⟨n, hn, hlim⟩ := hcluster.tendsto_subseq
  exact ⟨n, hn, by simpa only [Function.comp_def] using hlim⟩

/-- The previously formulated uniform all-tuples consecutive input implies
the restricted sparse-grid input.  This implication is proved; neither
input is asserted unconditionally. -/
theorem sparse_of_uniform_consecutive {η : ℝ}
    (hstrong : UniformConsecutiveTuple 10000 η) : SparseGridConsecutive η := by
  classical
  apply Filter.Eventually.of_forall
  intro b a hmono hmul hbound
  have hstrong' := tendsto_tower.eventually hstrong
  have hevent : ∀ᶠ t : ℕ in atTop, ∃ i j : Fin 10000, i < j ∧ ∃ n : ℕ,
      tower t ≤ n ∧ n ≤ 2 * tower t ∧
      a i * twoDilate b (tower t) < a j * twoDilate b (tower t) ∧
      (n + a i * twoDilate b (tower t)).Prime ∧
      (n + a j * twoDilate b (tower t)).Prime ∧
      ∀ r : ℕ, n + a i * twoDilate b (tower t) < r →
        r < n + a j * twoDilate b (tower t) → ¬ r.Prime := by
    filter_upwards [hstrong', tendsto_tower.eventually_ge_atTop 2,
      eventually_ge_atTop b] with t hs hX ht
    let q := twoDilate b (tower t)
    let shift : Fin 10000 → ℕ := fun i => a i * q
    let H := Finset.univ.image shift
    have hq : 0 < q := twoDilate_pos b (tower t)
    have hinj : Function.Injective shift := by
      intro i j hij
      apply hmono.injective
      exact Nat.mul_right_cancel hq hij
    have hcard : H.card = 10000 := by
      rw [show H = Finset.univ.image shift from rfl,
        Finset.card_image_of_injective _ hinj]
      simp
    have hadm : GPY.SelbergBridge.Admissible H :=
      dilates_admissible a hmono.injective hmul hq
    have hlog : 0 < Real.log (tower t : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < tower t by omega))
    have hnorm (i : Fin 10000) : (shift i : ℝ) / Real.log (tower t : ℝ) =
        (a i : ℝ) * gridStep b := by
      dsimp [shift, q]
      rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio ht]
    have hwindow : ∀ h ∈ H, (h : ℝ) ≤ η * Real.log (tower t : ℝ) := by
      intro h hh
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hh
      apply (div_le_iff₀ hlog).mp
      rw [hnorm i]
      exact hbound i
    obtain ⟨n, h₁, h₂, hnlow, hnhigh, hh₁, hh₂, hlt, hp, hq', hvoid⟩ :=
      hs H hcard hadm hwindow
    obtain ⟨i, hi, hsi⟩ := Finset.mem_image.mp hh₁
    obtain ⟨j, hj, hsj⟩ := Finset.mem_image.mp hh₂
    have hlt' : shift i < shift j := by simpa only [hsi, hsj] using hlt
    have hij : i < j := by
      by_contra h
      have hji : j ≤ i := le_of_not_gt h
      have hle : shift j ≤ shift i := Nat.mul_le_mul_right q (hmono.monotone hji)
      exact (not_le_of_gt hlt') hle
    refine ⟨i, j, hij, n, hnlow, hnhigh, ?_, ?_, ?_, ?_⟩
    · simpa only [shift, q] using hlt'
    · simpa only [shift, q, hsi] using hp
    · simpa only [shift, q, hsj] using hq'
    · simpa only [shift, q, hsi, hsj] using hvoid
  exact hevent.frequently

#print axioms cluster_of_scaled_moving_endpoints
#print axioms gap_grid_property_of_sparse
#print axioms initial_subsequences_of_sparse_grid
#print axioms sparse_of_uniform_consecutive

end Maynard.SparsePintz
