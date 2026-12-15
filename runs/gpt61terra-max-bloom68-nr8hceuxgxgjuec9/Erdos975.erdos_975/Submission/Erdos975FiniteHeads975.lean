import Submission.Erdos975ExactCorrection975
import Submission.Erdos975ApproximationBridge975

/-!
# Exact finite power-base heads and a conditional convergence bridge

This independent module connects the finite divisor identity to a sum of
fixed-base terms and to the abstract free-constant convergence principle.
It applies to arbitrary finite samples of arbitrary natural-valued sequences,
including zero values. It does not establish the analytic event estimate or
any fixed-base limit, and does not prove the polynomial theorem.
-/

open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975FiniteHeads975
open Erdos975ExactCorrection975

/-- The contribution of one fixed power base to a divisor count. -/
noncomputable def fixedBaseTerm (k b m : ℕ) : ℕ :=
  if b ^ k ∣ m then freeDivisorCount k (m / b ^ k) else 0

/-- The base zero contributes nothing, including at input zero. -/
theorem fixedBaseTerm_zero_base (k m : ℕ) (hk : 0 < k) :
    fixedBaseTerm k 0 m = 0 := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  simp [fixedBaseTerm, zero_pow hk0]


/-- Reindex the head by the ordinary base interval rather than by divisors
    of `Nat.floorRoot`. This includes `m = 0`. -/
theorem truncatedPowerSum_eq_fixedBaseSum (k m T : ℕ) (hk : 0 < k) :
    truncatedPowerSum k m T = ∑ b ∈ Icc 1 T, fixedBaseTerm k b m := by
  classical
  by_cases hm : m = 0
  · subst m
    simp [truncatedPowerSum, fixedBaseTerm]
  · have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    have hroot : Nat.floorRoot k m ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨hk0, hm⟩
    have hsets : ((Nat.floorRoot k m).divisors.filter (fun b => b ≤ T)) =
        (Icc 1 T).filter (fun b => b ^ k ∣ m) := by
      ext b
      constructor
      · intro hb
        obtain ⟨hbD, hbT⟩ := Finset.mem_filter.mp hb
        have hbdiv := (Nat.mem_divisors.mp hbD).1
        have hb0 : b ≠ 0 := by
          intro h
          subst b
          simp only [zero_dvd_iff] at hbdiv
          exact hroot hbdiv
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hb0, hbT⟩,
          Nat.pow_dvd_iff_dvd_floorRoot.mpr hbdiv⟩
      · intro hb
        obtain ⟨hbI, hbpow⟩ := Finset.mem_filter.mp hb
        apply Finset.mem_filter.mpr
        exact ⟨Nat.mem_divisors.mpr ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp hbpow, hroot⟩,
          (Finset.mem_Icc.mp hbI).2⟩
    unfold truncatedPowerSum
    rw [hsets, Finset.sum_filter]
    rfl

/-- Summing first over inputs or first over the fixed power bases is exact. -/
theorem sum_fixedBaseHeads {β : Type*} (I : Finset β) (m : β → ℕ)
    (k T : ℕ) (hk : 0 < k) :
    (∑ n ∈ I, truncatedPowerSum k (m n) T) =
      ∑ b ∈ Icc 1 T, ∑ n ∈ I, fixedBaseTerm k b (m n) := by
  simp_rw [truncatedPowerSum_eq_fixedBaseSum _ _ _ hk]
  exact Finset.sum_comm

/-- The head-plus-tail identity also holds at zero. -/
theorem truncatedPowerSum_add_tail_all (k m T : ℕ) (hk : 0 < k) :
    truncatedPowerSum k m T + truncatedPowerTail k m T = (σ 0) m := by
  by_cases hm : m = 0
  · subst m
    simp [truncatedPowerSum, truncatedPowerTail]
  · exact truncatedPowerSum_add_tail k m T hk hm

/-- The event bound also holds at zero. -/
theorem truncatedPowerTail_le_event_all (k m T : ℕ) (hk : 0 < k) :
    truncatedPowerTail k m T ≤
      if HasLargePowerBase k m T then (σ 0) m else 0 := by
  classical
  by_cases hm : m = 0
  · subst m
    simp [truncatedPowerTail]
  · exact truncatedPowerTail_le_event k m T hk hm

/-- Exact finite sample identity, including zero-valued inputs. -/
theorem sum_head_add_tail {β : Type*} (I : Finset β) (m : β → ℕ)
    (k T : ℕ) (hk : 0 < k) :
    (∑ n ∈ I, truncatedPowerSum k (m n) T) +
      (∑ n ∈ I, truncatedPowerTail k (m n) T) =
        ∑ n ∈ I, (σ 0) (m n) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  exact truncatedPowerSum_add_tail_all k (m n) T hk

/-- The entire omitted finite sample is supported on the large-base event. -/
theorem sum_tail_le_event {β : Type*} (I : Finset β) (m : β → ℕ)
    (k T : ℕ) (hk : 0 < k) :
    (∑ n ∈ I, truncatedPowerTail k (m n) T) ≤
      ∑ n ∈ I, if HasLargePowerBase k (m n) T then (σ 0) (m n) else 0 := by
  classical
  apply Finset.sum_le_sum
  intro n hn
  exact truncatedPowerTail_le_event_all k (m n) T hk

noncomputable def normalizedFull {β : Type*} (I : Finset β) (m : β → ℕ) (D : ℝ) : ℝ :=
  (∑ n ∈ I, (σ 0) (m n) : ℕ) / D

noncomputable def normalizedBase {β : Type*} (I : Finset β) (m : β → ℕ)
    (k b : ℕ) (D : ℝ) : ℝ :=
  (∑ n ∈ I, fixedBaseTerm k b (m n) : ℕ) / D

/-- The zero base has identically zero normalized contribution. -/
theorem normalizedBase_zero {β : Type*} (I : Finset β) (m : β → ℕ)
    (k : ℕ) (hk : 0 < k) (D : ℝ) : normalizedBase I m k 0 D = 0 := by
  simp [normalizedBase, fixedBaseTerm_zero_base k _ hk]

noncomputable def normalizedEvent {β : Type*} (I : Finset β) (m : β → ℕ)
    (k T : ℕ) (D : ℝ) : ℝ :=
  (∑ n ∈ I, if HasLargePowerBase k (m n) T then (σ 0) (m n) else 0 : ℕ) / D

theorem normalized_full_sub_heads {β : Type*} (I : Finset β) (m : β → ℕ)
    (k T : ℕ) (hk : 0 < k) (D : ℝ) (hD : 0 < D) :
    0 ≤ normalizedFull I m D - ∑ b ∈ Icc 1 T, normalizedBase I m k b D ∧
      normalizedFull I m D - ∑ b ∈ Icc 1 T, normalizedBase I m k b D ≤
        normalizedEvent I m k T D := by
  classical
  have hhead :
      (∑ n ∈ I, truncatedPowerSum k (m n) T : ℕ) =
        ∑ b ∈ Icc 1 T, ∑ n ∈ I, fixedBaseTerm k b (m n) :=
    sum_fixedBaseHeads I m k T hk
  have htotal :
      (∑ n ∈ I, truncatedPowerSum k (m n) T : ℕ) +
        (∑ n ∈ I, truncatedPowerTail k (m n) T : ℕ) =
          ∑ n ∈ I, (σ 0) (m n) := sum_head_add_tail I m k T hk
  have htail := sum_tail_le_event I m k T hk
  have hheadR :
      ((∑ n ∈ I, truncatedPowerSum k (m n) T : ℕ) : ℝ) =
        ∑ b ∈ Icc 1 T, ((∑ n ∈ I, fixedBaseTerm k b (m n) : ℕ) : ℝ) := by
    exact_mod_cast hhead
  have htotalR :
      ((∑ n ∈ I, truncatedPowerSum k (m n) T : ℕ) : ℝ) +
        ((∑ n ∈ I, truncatedPowerTail k (m n) T : ℕ) : ℝ) =
          ((∑ n ∈ I, (σ 0) (m n) : ℕ) : ℝ) := by
    exact_mod_cast htotal
  have htailR :
      ((∑ n ∈ I, truncatedPowerTail k (m n) T : ℕ) : ℝ) ≤
        ((∑ n ∈ I, if HasLargePowerBase k (m n) T then (σ 0) (m n) else 0 : ℕ) : ℝ) := by
    exact_mod_cast htail
  have hheads : (∑ b ∈ Icc 1 T, normalizedBase I m k b D) =
      ((∑ n ∈ I, truncatedPowerSum k (m n) T : ℕ) : ℝ) / D := by
    simp only [normalizedBase, ← Finset.sum_div, ← hheadR]
  rw [hheads]
  dsimp [normalizedFull, normalizedEvent]
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_div_iff_of_pos_right hD).mpr
    linarith [show 0 ≤ ((∑ n ∈ I, truncatedPowerTail k (m n) T : ℕ) : ℝ) by positivity]
  · rw [← sub_div]
    apply (div_le_div_iff_of_pos_right hD).mpr
    linarith

/-- Conditional sequence theorem: finite fixed-base limits and an event tail
    force some positive limit for the full normalized divisor average. -/
theorem positive_limit_of_fixed_bases_and_event
    {ι β : Type*} [Nonempty ι] [SemilatticeSup ι]
    (I : ι → Finset β) (m : β → ℕ) (D : ι → ℝ)
    (k : ℕ) (hk : 0 < k) (T : ℕ → ℕ)
    (η : ℕ → ℝ) (r : ι → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hD : ∀ᶠ x in atTop, 0 < D x)
    (hbase : ∀ b, ∃ c : ℝ,
      Tendsto (fun x => normalizedBase (I x) m k b (D x)) atTop (𝓝 c))
    (hη : Tendsto η atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hevent : ∀ j, ∀ᶠ x in atTop,
      normalizedEvent (I x) m k (T j) (D x) ≤ η j + r x)
    (hlower : ∀ᶠ x in atTop, κ ≤ normalizedFull (I x) m (D x)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun x => normalizedFull (I x) m (D x)) atTop (𝓝 c) := by
  apply Erdos975ApproximationBridge975.positive_convergence_of_fixed_base_limits
    (fun x => normalizedFull (I x) m (D x))
    (fun b x => normalizedBase (I x) m k b (D x)) T η r κ hκ hbase hη hr
    _ hlower
  intro j
  filter_upwards [hD, hevent j] with x hDx he
  obtain ⟨hnonneg, hbound⟩ := normalized_full_sub_heads (I x) m k (T j) hk (D x) hDx
  exact ⟨hnonneg, hbound.trans he⟩

#print axioms fixedBaseTerm_zero_base
#print axioms normalizedBase_zero
#print axioms normalized_full_sub_heads
#print axioms positive_limit_of_fixed_bases_and_event

#print axioms truncatedPowerSum_eq_fixedBaseSum
#print axioms sum_fixedBaseHeads
#print axioms truncatedPowerSum_add_tail_all
#print axioms truncatedPowerTail_le_event_all
#print axioms sum_head_add_tail
#print axioms sum_tail_le_event

end Erdos975FiniteHeads975
