import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Deterministic geometry of true four-line events in signed time windows

`E` indexes the true events, not all pairs of intersecting lines. Neither an event
count nor a pair-uniqueness assertion is needed for the geometric estimates.
-/

namespace Erdos101.WindowGeom25

noncomputable section

/-- The chart is `y = b + m*t`; slots increase with the prescribed slope order. -/
structure Geometry (I E : Type*) where
  slot : I → Fin 4
  lab : E → Fin 4 → I
  m : I → ℝ
  b : I → ℝ
  time : E → ℝ
  y : E → ℝ
  slot_lab (e : E) (j : Fin 4) : slot (lab e j) = j
  meet (e : E) (j : Fin 4) : b (lab e j) + m (lab e j) * time e = y e

/-- The two other slots depend on the center slot only, not on the event. -/
def other₁ (s : Fin 4) : Fin 4 := if s < 2 then 2 else 0
def other₂ (s : Fin 4) : Fin 4 := if s < 2 then 3 else 1

def Opposite (s q : Fin 4) : Prop := (s < 2 ∧ 2 ≤ q) ∨ (2 ≤ s ∧ q < 2)

theorem other_slots : ∀ s : Fin 4,
    Opposite s (other₁ s) ∧ Opposite s (other₂ s) ∧
      other₁ s ≠ s ∧ other₂ s ≠ s ∧ other₁ s ≠ other₂ s := by
  unfold Opposite
  decide

/-- At `b = 0` we use the nonnegative branch. The same sign is used for all events. -/
def clock (s : Fin 4) (b : ℝ) : ℝ := if (s < 2 ↔ 0 ≤ b) then 1 else -1

theorem clock_sign (s : Fin 4) (b : ℝ) : clock s b = 1 ∨ clock s b = -1 := by
  unfold clock
  split <;> simp

variable {I E : Type*} (G : Geometry I E)

def Geometry.Incident (i : I) (e : E) : Prop := G.lab e (G.slot i) = i

theorem incident_iff_exists (i : I) (e : E) : G.Incident i e ↔ ∃ q, G.lab e q = i := by
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨q, rfl⟩
  simp only [Geometry.Incident, G.slot_lab]

theorem other_labels_distinct (i : I) (e : E) :
    G.lab e (other₁ (G.slot i)) ≠ i ∧ G.lab e (other₂ (G.slot i)) ≠ i ∧
      G.lab e (other₁ (G.slot i)) ≠ G.lab e (other₂ (G.slot i)) := by
  obtain ⟨_, _, h₁, h₂, h₁₂⟩ := other_slots (G.slot i)
  exact ⟨fun h => h₁ (by simpa only [G.slot_lab] using congrArg G.slot h),
    fun h => h₂ (by simpa only [G.slot_lab] using congrArg G.slot h),
    fun h => h₁₂ (by simpa only [G.slot_lab] using congrArg G.slot h)⟩

def Geometry.Gap (Δ : ℝ) : Prop := ∀ ⦃i j⦄, G.slot i < G.slot j → Δ ≤ G.m j - G.m i

def Geometry.Spread (U : ℝ) : Prop := ∀ ⦃i j⦄, G.slot i < G.slot j → G.m j - G.m i ≤ U

theorem spread_of_abs_sub {U : ℝ} (h : ∀ i j, |G.m j - G.m i| ≤ U) : G.Spread U :=
  fun {i j} _ => (le_abs_self _).trans (h i j)

theorem spread_of_abs_le {M : ℝ} (h : ∀ i, |G.m i| ≤ M) : G.Spread (2 * M) := by
  intro i j _
  linarith only [(abs_le.mp (h i)).1, (abs_le.mp (h j)).2]

def Geometry.signedTime (i : I) (e : E) : ℝ := clock (G.slot i) (G.b i) * G.time e

/-- The oriented slope difference is nonnegative for an opposite-slot sibling. -/
def Geometry.stepSlope (i : I) (e : E) (q : Fin 4) : ℝ :=
  if G.slot i < 2 then G.m (G.lab e q) - G.m i else G.m i - G.m (G.lab e q)

abbrev Geometry.SiblingsInStrip (i : I) (e : E) (R : ℝ) : Prop :=
  |G.b (G.lab e (other₁ (G.slot i)))| ≤ R ∧ |G.b (G.lab e (other₂ (G.slot i)))| ≤ R

theorem stepSlope_bounds {Δ U : ℝ} (gap : G.Gap Δ) (spread : G.Spread U)
    {i : I} {e : E} {q : Fin 4} (hop : Opposite (G.slot i) q) :
    G.stepSlope i e q ∈ Set.Icc Δ U := by
  rcases hop with ⟨hs, hq⟩ | ⟨hs, hq⟩
  · have h : G.slot i < G.slot (G.lab e q) := by rw [G.slot_lab]; exact hs.trans_le hq
    rw [Geometry.stepSlope, if_pos hs]
    exact ⟨gap h, spread h⟩
  · have h : G.slot (G.lab e q) < G.slot i := by rw [G.slot_lab]; exact hq.trans_le hs
    rw [Geometry.stepSlope, if_neg hs.not_gt]
    exact ⟨gap h, spread h⟩

theorem intercept_eq {i : I} {e : E} (hi : G.Incident i e) (q : Fin 4) :
    G.b (G.lab e q) = G.b i - (G.m (G.lab e q) - G.m i) * G.time e := by
  have hc := G.meet e (G.slot i)
  rw [show G.lab e (G.slot i) = i from hi] at hc
  linear_combination G.meet e q - hc

/-- In the inward clock the offset is exactly a scalar step from `|b i|` toward zero.
The outer absolute value allows the sibling to cross zero. -/
theorem abs_intercept_eq {i : I} {e : E} (hi : G.Incident i e) (q : Fin 4) :
    |G.b (G.lab e q)| = abs (|G.b i| - G.stepSlope i e q * G.signedTime i e) := by
  rw [intercept_eq G hi q]
  by_cases hb : 0 ≤ G.b i
  · rw [abs_of_nonneg hb]
    apply congrArg abs
    by_cases hs : G.slot i < 2 <;> simp [Geometry.stepSlope, Geometry.signedTime, clock, hs, hb]
    ring
  · rw [abs_of_neg (lt_of_not_ge hb), ← abs_neg (G.b i - _)]
    apply congrArg abs
    by_cases hs : G.slot i < 2 <;> simp [Geometry.stepSlope, Geometry.signedTime, clock, hs, hb] <;> ring

/-- General displacement budget: the minimum step reaches the target strip, and
its maximum does not carry the sibling out of the far side. -/
theorem siblings_of_budget {Δ U R lo upper : ℝ} {i : I} {e : E}
    (gap : G.Gap Δ) (spread : G.Spread U) (hΔ : 0 ≤ Δ) (hlo : 0 ≤ lo)
    (hi : G.Incident i e) (ht : G.signedTime i e ∈ Set.Icc lo upper)
    (henter : |G.b i| - R ≤ Δ * lo) (hstop : U * upper ≤ |G.b i| + R) :
    G.SiblingsInStrip i e R := by
  have safe (q : Fin 4) (hop : Opposite (G.slot i) q) : |G.b (G.lab e q)| ≤ R := by
    obtain ⟨hl, hu⟩ := stepSlope_bounds G (e := e) gap spread hop
    have hmin := henter.trans (mul_le_mul hl ht.1 hlo (hΔ.trans hl))
    have hmax := (mul_le_mul hu ht.2 (hlo.trans ht.1) ((hΔ.trans hl).trans hu)).trans hstop
    rw [abs_intercept_eq G hi q, abs_le]
    constructor <;> linarith only [hmin, hmax]
  exact ⟨safe _ (other_slots _).1, safe _ (other_slots _).2.1⟩

private theorem enter_of_thickened {x R a Δ β : ℝ} (hR : 0 < R)
    (hb : |x| ≤ (1 + β) * R) (hβ : β ≤ a * Δ) : |x| - R ≤ Δ * (a * R) := by
  linarith only [hb, mul_le_mul_of_nonneg_right hβ hR.le]

/-- Includes the annulus up to `(1+β)R` on either side if `β ≤ aΔ`. -/
theorem siblings_in_thickened_strip {Δ U a R β : ℝ} {i : I} {e : E}
    (gap : G.Gap Δ) (spread : G.Spread U) (hΔ : 0 ≤ Δ) (hR : 0 < R) (ha : 0 < a)
    (hsmall : 4 * a * U ≤ 1) (hβ : β ≤ a * Δ) (hb : |G.b i| ≤ (1 + β) * R)
    (hi : G.Incident i e) (ht : G.signedTime i e ∈ Set.Icc (a * R) (4 * a * R)) :
    G.SiblingsInStrip i e R := by
  apply siblings_of_budget G gap spread hΔ (mul_nonneg ha.le hR.le) hi ht (enter_of_thickened hR hb hβ)
  linarith only [mul_le_mul_of_nonneg_right hsmall hR.le, abs_nonneg (G.b i)]

/-- Every true incident event in the full signed window supplies the SAME two slots. -/
theorem siblings_in_strip {Δ U a R : ℝ} {i : I} {e : E}
    (gap : G.Gap Δ) (spread : G.Spread U) (hΔ : 0 ≤ Δ) (hR : 0 < R) (ha : 0 < a)
    (hsmall : 4 * a * U ≤ 1) (hb : |G.b i| ≤ R)
    (hi : G.Incident i e) (ht : G.signedTime i e ∈ Set.Icc (a * R) (4 * a * R)) :
    G.SiblingsInStrip i e R :=
  siblings_in_thickened_strip G gap spread hΔ hR ha hsmall (mul_nonneg ha.le hΔ)
    (by simpa using hb) hi ht

/-- A single center-level certificate: fix the slots and the clock *before* quantifying
anywhere over the true event type. In particular the quantifier is not `∀ e, ∃ j k`. -/
theorem prescribed_window {Δ U a R : ℝ} {i : I}
    (gap : G.Gap Δ) (spread : G.Spread U) (hΔ : 0 ≤ Δ) (hR : 0 < R) (ha : 0 < a)
    (hsmall : 4 * a * U ≤ 1) (hb : |G.b i| ≤ R) :
    let j := other₁ (G.slot i)
    let k := other₂ (G.slot i)
    let σ := clock (G.slot i) (G.b i)
    (σ = 1 ∨ σ = -1) ∧ j ≠ G.slot i ∧ k ≠ G.slot i ∧ j ≠ k ∧
      ∀ e : E, G.Incident i e → σ * G.time e ∈ Set.Icc (a * R) (4 * a * R) →
        |G.b (G.lab e j)| ≤ R ∧ |G.b (G.lab e k)| ≤ R := by
  obtain ⟨_, _, hj, hk, hjk⟩ := other_slots (G.slot i)
  exact ⟨clock_sign _ _, hj, hk, hjk, fun _ hi ht => siblings_in_strip G gap spread hΔ hR ha hsmall hb hi ht⟩

/-- The f113 annulus version for the shorter slab actually needs only `a*U ≤ 1`:
the center starts at distance at least `R` from zero, so a step up to `2R` is safe. -/
theorem siblings_from_annulus {Δ U a R β : ℝ} {i : I} {e : E}
    (gap : G.Gap Δ) (spread : G.Spread U) (hΔ : 0 ≤ Δ) (hR : 0 < R) (ha : 0 < a)
    (hsmall : a * U ≤ 1) (hβ : β ≤ a * Δ) (hout : R ≤ |G.b i|) (hb : |G.b i| ≤ (1 + β) * R)
    (hi : G.Incident i e) (ht : G.signedTime i e ∈ Set.Icc (a * R) (2 * a * R)) :
    G.SiblingsInStrip i e R := by
  apply siblings_of_budget G gap spread hΔ (mul_nonneg ha.le hR.le) hi ht (enter_of_thickened hR hb hβ)
  linarith only [mul_le_mul_of_nonneg_right hsmall hR.le, hout]

private theorem rescale_Icc {x lo hi R : ℝ} (hR : 0 < R)
    (hx : x ∈ Set.Icc (lo * R) (hi * R)) : x / R ∈ Set.Icc lo hi :=
  ⟨(le_div_iff₀ hR).2 hx.1, (div_le_iff₀ hR).2 hx.2⟩

private theorem abs_clock_mul (s : Fin 4) (b x : ℝ) : |clock s b * x| = |x| := by
  rcases clock_sign s b with h | h <;> simp [h]

/-- Single-event bound; no event in the other slab is needed. -/
theorem normalized_time {i : I} {e : E} {R lo hi : ℝ} (hR : 0 < R) (hlo : 0 ≤ lo)
    (ht : G.signedTime i e ∈ Set.Icc (lo * R) (hi * R)) :
    |G.time e / R| ∈ Set.Icc lo hi := by
  have h := rescale_Icc hR ht
  rw [← abs_of_nonneg (hlo.trans h.1)] at h
  simpa only [Geometry.signedTime, mul_div_assoc, abs_clock_mul] using h

/-- Same center clock in the two slabs. The conclusion uses the original chart
times (which can both be negative), divided by `R`. Both endpoints are sharp. -/
theorem normalized_gap {i : I} {e f : E} {a R : ℝ} (hR : 0 < R) (ha : 0 < a)
    (he : G.signedTime i e ∈ Set.Icc (a * R) (2 * a * R))
    (hf : G.signedTime i f ∈ Set.Icc (3 * a * R) (4 * a * R)) :
    |G.time e / R - G.time f / R| ∈ Set.Icc a (3 * a) := by
  have he' := rescale_Icc hR he
  have hf' := rescale_Icc hR hf
  have h : G.signedTime i f / R - G.signedTime i e / R ∈ Set.Icc a (3 * a) := by
    constructor <;> linarith only [he'.1, he'.2, hf'.1, hf'.2]
  rw [← abs_of_nonneg (ha.le.trans h.1)] at h
  rw [abs_sub_comm]
  simpa only [Geometry.signedTime, mul_div_assoc, ← mul_sub, abs_clock_mul] using h

/-- Actual finite family at a given label: filter the true event type by incidence
and signed time, NOT by whether the siblings are in the strip. -/
def Geometry.window [Fintype E] (i : I) (lo hi : ℝ) : Finset E := by
  classical exact Finset.univ.filter (fun e => G.Incident i e ∧ G.signedTime i e ∈ Set.Icc lo hi)

@[simp] theorem mem_window [Fintype E] {i : I} {e : E} {lo hi : ℝ} :
    e ∈ G.window i lo hi ↔ G.Incident i e ∧ G.signedTime i e ∈ Set.Icc lo hi := by
  classical simp [Geometry.window]

/-- End-to-end finite window data (no counting/rate assumption or conclusion). -/
theorem finite_two_windows [Fintype E] {Δ U a R : ℝ} {i : I}
    (gap : G.Gap Δ) (spread : G.Spread U) (hΔ : 0 ≤ Δ) (hR : 0 < R) (ha : 0 < a)
    (hsmall : 4 * a * U ≤ 1) (hb : |G.b i| ≤ R) :
    (∀ e ∈ G.window i (a * R) (2 * a * R), G.SiblingsInStrip i e R ∧ |G.time e / R| ≤ 4 * a) ∧
    (∀ f ∈ G.window i (3 * a * R) (4 * a * R), G.SiblingsInStrip i f R ∧ |G.time f / R| ≤ 4 * a) ∧
    ∀ e ∈ G.window i (a * R) (2 * a * R), ∀ f ∈ G.window i (3 * a * R) (4 * a * R),
      a ≤ |G.time e / R - G.time f / R| := by
  have hall {e : E} (hi : G.Incident i e) (ht : G.signedTime i e ∈ Set.Icc (a * R) (4 * a * R)) :=
    And.intro (siblings_in_strip G gap spread hΔ hR ha hsmall hb hi ht) (normalized_time G hR ha.le ht).2
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨hi, ht⟩ := (mem_window G).1 he
    exact hall hi ⟨ht.1, ht.2.trans (by linarith only [mul_pos ha hR])⟩
  · intro f hf
    obtain ⟨hi, ht⟩ := (mem_window G).1 hf
    exact hall hi ⟨le_trans (by linarith only [mul_pos ha hR]) ht.1, ht.2⟩
  · intro e he f hf
    exact (normalized_gap G hR ha ((mem_window G).1 he).2 ((mem_window G).1 hf).2).1

end

end Erdos101.WindowGeom25
