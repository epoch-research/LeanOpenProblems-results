import Submission.FieldRotations

/-!
# Spanning by successful directions

For a fixed rotation `r`, consider characters for which `r` is successful but
`1` is not in the rational span of the successful directions. The rotations
from `spanning_rotations` move each character out of this event eventually,
so radiality forces it to be null.
-/

open MeasureTheory Set Filter Topology
noncomputable section
namespace HN.Harm

/-- Some rotation of the character belongs to `K`. -/
def Usable (K : Set X) (χ : X) : Prop := ∃ u : A, ‖u‖ = 1 ∧ act u χ ∈ K

private def directions (K : Set X) (χ : X) : Set A := {u | ‖u‖ = 1 ∧ act u χ ∈ K}

private lemma directions_meas {K : Set X} (hK : MeasurableSet K) (u : A) :
    MeasurableSet {χ | u ∈ directions K χ} :=
  (MeasurableSet.const (‖u‖ = 1)).inter (hK.preimage (continuous_act u).measurable)

lemma usable_meas {K : Set X} (hK : MeasurableSet K) : MeasurableSet {χ | Usable K χ} := by
  unfold Usable
  rw [ofPred_exists]
  exact MeasurableSet.iUnion (directions_meas hK)

private lemma mul_mem_directions {K : Set X} {χ : X} {u r : A} (hu : ‖u‖ = 1)
    (hr : r ∈ directions K (act u χ)) : u * r ∈ directions K χ := by
  refine ⟨by rw [norm_mul, hu, hr.1, one_mul], ?_⟩
  rw [mul_comm, act_mul]
  exact hr.2

private lemma mul_inv_mem_directions {K : Set X} {χ : X} {u r : A} (hu : ‖u‖ = 1)
    (hr : r ∈ directions K χ) : r * u⁻¹ ∈ directions K (act u χ) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  refine ⟨by rw [norm_mul, norm_inv, hr.1, hu, inv_one, mul_one], ?_⟩
  rw [← act_mul, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
  exact hr.2

lemma Radial.restrict_usable {μ : Measure X} (hr : Radial μ) {K : Set X} (hK : MeasurableSet K) :
    Radial (μ.restrict {χ | Usable K χ}) := by
  intro u hu
  have heq : act u ⁻¹' {χ | Usable K χ} = {χ | Usable K χ} := by
    ext χ
    constructor
    · rintro ⟨r, h⟩
      exact ⟨u * r, mul_mem_directions hu h⟩
    · rintro ⟨r, h⟩
      exact ⟨r * u⁻¹, mul_inv_mem_directions hu h⟩
  simpa only [heq] using (hr u hu).restrict_preimage (usable_meas hK)

private def successSpan (K : Set X) (χ : X) : Submodule ℚ A := Submodule.span ℚ (directions K χ)

/-- Span membership is witnessed by one of countably many finite subsets of `A`. -/
private lemma span_one_meas {K : Set X} (hK : MeasurableSet K) :
    MeasurableSet {χ | (1 : A) ∈ successSpan K χ} := by
  have heq : {χ | (1 : A) ∈ successSpan K χ} =
      ⋃ t : Finset A, ⋃ (_ : (1 : A) ∈ Submodule.span ℚ (t : Set A)),
        ⋂ r ∈ t, {χ | r ∈ directions K χ} := by
    ext χ
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨t, hsub, ht⟩ := Submodule.mem_span_finite_of_mem_span h
      exact ⟨t, ht, fun _ hr => hsub hr⟩
    · rintro ⟨t, ht, hsub⟩
      have h : (t : Set A) ⊆ directions K χ := fun r hr => hsub r hr
      exact Submodule.span_mono h ht
  rw [heq]
  exact .iUnion fun _ => .iUnion fun _ => .iInter fun r => .iInter fun _ => directions_meas hK r

private lemma one_mem_span_act {K : Set X} {χ : X} {u : A} (hu : ‖u‖ = 1)
    (h : u ∈ successSpan K χ) : (1 : A) ∈ successSpan K (act u χ) := by
  have hle : successSpan K χ ≤
      (successSpan K (act u χ)).comap (LinearMap.mulRight ℚ u⁻¹) := by
    apply Submodule.span_le.mpr
    intro r hr
    exact Submodule.subset_span (mul_inv_mem_directions hu hr)
  have h' : u * u⁻¹ ∈ successSpan K (act u χ) := hle h
  rwa [mul_inv_cancel₀ (norm_ne_zero_iff.mp (by simp [hu]))] at h'

/-- Clear denominators in a rational linear combination. -/
private lemma int_span_multiple {S : Set A} {x : A} (h : x ∈ Submodule.span ℚ S) :
    ∃ m : ℕ, 0 < m ∧ m • x ∈ Submodule.span ℤ S := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1, Nat.one_pos, by rw [one_smul]; exact Submodule.subset_span hx⟩
  | zero => exact ⟨1, Nat.one_pos, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨m, hm, hx⟩ := ihx
    obtain ⟨n, hn, hy⟩ := ihy
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [smul_add, mul_comm m n, mul_smul, mul_comm n m, mul_smul]
    exact add_mem (nsmul_mem hx n) (nsmul_mem hy m)
  | smul q x _ ih =>
    obtain ⟨m, hm, hx⟩ := ih
    refine ⟨m * q.den, Nat.mul_pos hm q.den_pos, ?_⟩
    have he : q.den • (q • x) = q.num • x := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    rw [mul_smul, he, smul_comm]
    exact (Submodule.span ℤ S).smul_mem q.num hx

/-- For one fixed successful direction, almost surely the span contains `1`. -/
private lemma span_one_ae_of_act_mem {μ : Measure X} [IsFiniteMeasure μ] (hμ : Radial μ)
    {K : Set X} (hK : MeasurableSet K) (r : A) (hr : ‖r‖ = 1) :
    ∀ᵐ χ ∂μ, act r χ ∈ K → (1 : A) ∈ successSpan K χ := by
  let E := {χ | act r χ ∈ K ∧ (1 : A) ∉ successSpan K χ}
  have hE : MeasurableSet E :=
    (hK.preimage (continuous_act r).measurable).inter (span_one_meas hK).compl
  obtain ⟨u, hu, hrot⟩ := spanning_rotations r hr
  have hlim : ∀ χ, ∀ᶠ n in atTop, χ ∈ act (u n) ⁻¹' E ↔ χ ∈ (∅ : Set X) := by
    intro χ
    filter_upwards [hrot (successSpan K χ)] with n hn
    refine iff_of_false ?_ (notMem_empty χ)
    rintro ⟨hact, hnot⟩
    have hd : r ∈ directions K (act (u n) χ) := ⟨hr, hact⟩
    have hm : u n * r ∈ successSpan K χ := Submodule.subset_span (mul_mem_directions (hu n) hd)
    exact hnot (one_mem_span_act (hu n) (hn hm))
  have hzero : μ E = 0 := by
    have ht := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop μ
      (As := fun n => act (u n) ⁻¹' E)
      (fun n => hE.preimage (continuous_act _).measurable) hlim
    have hpre (n : ℕ) : μ (act (u n) ⁻¹' E) = μ E :=
      (hμ (u n) (hu n)).measure_preimage hE.nullMeasurableSet
    simp only [hpre, measure_empty] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with χ h hχ
  by_contra hn
  exact h ⟨hχ, hn⟩

/-- Almost every usable character has finitely many successful directions whose
integer linear combination is a positive integer. -/
theorem spanning_ae {μ : Measure X} [IsFiniteMeasure μ] (hr : Radial μ) {K : Set X}
    (hK : MeasurableSet K) :
    ∀ᵐ χ ∂μ, Usable K χ → ∃ n m : ℕ, ∃ u : Fin n → A, ∃ b : Fin n → ℤ,
      0 < m ∧ (∑ i, b i • u i) = (m : A) ∧ ∀ i, ‖u i‖ = 1 ∧ act (u i) χ ∈ K := by
  have hall : ∀ᵐ χ ∂μ, ∀ r : A, ‖r‖ = 1 → act r χ ∈ K → (1 : A) ∈ successSpan K χ :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun hu => span_one_ae_of_act_mem hr hK r hu
  filter_upwards [hall] with χ hχ h
  obtain ⟨r, hu, hact⟩ := h
  obtain ⟨m, hm, hs⟩ := int_span_multiple (hχ r hu hact)
  rw [nsmul_one] at hs
  obtain ⟨t, ht, hs⟩ := Submodule.mem_span_finite_of_mem_span hs
  obtain ⟨f, hf⟩ := Submodule.mem_span_finset'.mp hs
  let e := (Fintype.equivFin t).symm
  exact ⟨_, m, fun i => (e i).1, fun i => f (e i), hm,
    (e.sum_comp fun v => f v • v.1).trans hf, fun i => ht (e i).2⟩

end HN.Harm
