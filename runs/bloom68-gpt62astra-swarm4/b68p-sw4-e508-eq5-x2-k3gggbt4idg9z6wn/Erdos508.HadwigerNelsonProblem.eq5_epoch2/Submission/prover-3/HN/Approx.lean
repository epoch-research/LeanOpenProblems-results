import Submission.HN.ApproxIdentification

/-! # From arbitrarily small disk defect to a fractional proper coloring

`exists_fractional` has just the expanding-disk coloring hypothesis. The indicator
of each color is tested against its actual unit circle average (not an annular
regularization). `exists_fractional_Icc` packages the representatives in the unit
interval. `exists_fractional_with_witnesses` retains the witnesses, a single
subsequence, and the simultaneous weak/strong local convergence for every ink.
No rounding or pointwise claim about all unit-distance pairs is made here.
-/
namespace HN.Approx
open MeasureTheory Metric Filter Set
open scoped Topology ENNReal

/-- Probability-vector representatives, with zero pointwise defect off a volume-null set. -/
structure Fractional (f : Ink → Plane → ℝ) : Prop where
  measurable : ∀ i, Measurable (f i)
  bounds : ∀ i x, f i x ∈ Icc 0 1
  simplex : ∀ᵐ x ∂volume, ∑ i, f i x = 1
  zero_defect : ∀ᵐ x ∂volume, defect f x = 0

/-- Componentwise form for the subsequent rounding step. No density-point rounding is used. -/
theorem Fractional.circ_zero_of_pos {f : Ink → Plane → ℝ} (hf : Fractional f) :
    ∀ᵐ x ∂volume, ∀ i, 0 < f i x → circ (f i) 1 x = 0 := by
  filter_upwards [hf.zero_defect] with x hx i hi
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
    mul_nonneg (hf.bounds j x).1 (circ_unit_interval (hf.bounds j) 1 x).1)).mp hx i (Finset.mem_univ _)
  exact (mul_eq_zero.mp h).resolve_left hi.ne'

/-- An expanding-disk recovery sequence need not even be indicator-valued. -/
theorem fractional_subsequence (u : ℕ → Ink → Plane → ℝ) (hm : ∀ n i, Measurable (u n i))
    (hb : ∀ n i x, u n i x ∈ Icc 0 1) (hs : ∀ n x, ∑ i, u n i x = 1)
    (hE : ∀ n : ℕ, (∫ x in disk ((n:ℝ)+1), defect (u n) x) ≤ 1 / ((n:ℝ)+1)) :
    ∃ (φ : ℕ → ℕ) (f : Ink → Plane → ℝ), StrictMono φ ∧ Fractional f ∧
      (∀ i, WeakLocal (fun n ↦ u (φ n) i) (f i)) ∧
      (∀ i, StrongLocalSq (fun n ↦ circ (u (φ n) i) 1) (circ (f i) 1)) := by
  obtain ⟨φ,f,hφ,hf,hfb,hfs,hw⟩ := simplex_subsequence u hm hb hs
  refine ⟨φ, f, hφ, ⟨hf,hfb,hfs,?_⟩, hw, fun i ↦ (hw i).strongLocalSq_circ
    (fun n ↦ hm (φ n) i) (fun n ↦ hb (φ n) i) (hf i) (hfb i)⟩
  have he (k : ℕ) : (∫ x in disk (k:ℝ), defect f x) = 0 := by
    apply le_antisymm _ (integral_nonneg (defect_nonneg hfb))
    apply le_of_tendsto_of_tendsto
      (tendsto_integral_defect (fun n ↦ hm (φ n)) (fun n ↦ hb (φ n)) hf hfb hw (k:ℝ))
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
    filter_upwards [eventually_ge_atTop k] with n hn
    have hle : (k:ℝ) ≤ (φ n:ℝ)+1 := by
      have h : k ≤ φ n := hn.trans (hφ.id_le n)
      have : (k:ℝ) ≤ (φ n:ℝ) := by exact_mod_cast h
      linarith
    apply le_trans _ (hE (φ n))
    apply setIntegral_mono_set (defect_integrableOn (hm _) (hb _) _)
      (.of_forall (defect_nonneg (hb _)))
    exact .of_forall (fun _ hx ↦ closedBall_subset_closedBall hle hx)
  have hd (k : ℕ) : ∀ᵐ x ∂volume.restrict (disk (k:ℝ)), defect f x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall (defect_nonneg hfb)) (defect_integrableOn hf hfb _)).mp (he k)
  have h := (ae_restrict_iUnion_iff (μ := volume) (fun k : ℕ ↦ disk (k:ℝ)) (fun x ↦ defect f x = 0)).mpr hd
  simpa only [disk, iUnion_closedBall_nat, Measure.restrict_univ] using h

/-- The color indicator appearing on both sides of the circular bilinear form. -/
noncomputable def inkIndicator (c : Plane → Ink) (i : Ink) : Plane → ℝ :=
  (c ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ))

lemma measurable_inkIndicator {c : Plane → Ink} (hc : Measurable c) (i : Ink) :
    Measurable (inkIndicator c i) := measurable_const.indicator (hc (measurableSet_singleton i))

lemma inkIndicator_bounds (c : Plane → Ink) (i : Ink) (x : Plane) : inkIndicator c i x ∈ Icc 0 1 := by
  by_cases h : c x = i <;> simp [inkIndicator, indicator, h]

lemma sum_inkIndicator (c : Plane → Ink) (x : Plane) : ∑ i, inkIndicator c i x = 1 := by
  classical
  simp [inkIndicator, indicator]

/-- Exactly the approximate-witness hypothesis, with no consistency required between radii. -/
def ApproximateColorings : Prop := ∀ n : ℕ, 0 < n → ∃ c : Plane → Ink, Measurable c ∧
  (∫ x in closedBall 0 (n:ℝ), defect (inkIndicator c) x) ≤ 1 / (n:ℝ)

/-- Keeps the selected colorings and one subsequence valid on **all** finite disks. The
coloring indexed by `n` is the witness on radius `n+1`, avoiding division by zero. -/
theorem exists_fractional_with_witnesses (h : ApproximateColorings) :
    ∃ (c : ℕ → Plane → Ink) (φ : ℕ → ℕ) (f : Ink → Plane → ℝ),
      (∀ n, Measurable (c n)) ∧
      (∀ n : ℕ, (∫ x in disk ((n:ℝ)+1), defect (inkIndicator (c n)) x) ≤ 1 / ((n:ℝ)+1)) ∧
      StrictMono φ ∧ Fractional f ∧
      (∀ i, WeakLocal (fun n ↦ inkIndicator (c (φ n)) i) (f i)) ∧
      (∀ i, StrongLocalSq (fun n ↦ circ (inkIndicator (c (φ n)) i) 1) (circ (f i) 1)) := by
  choose c hc he using fun n : ℕ ↦ h (n+1) (Nat.succ_pos n)
  have hE (n : ℕ) : (∫ x in disk ((n:ℝ)+1), defect (inkIndicator (c n)) x) ≤ 1 / ((n:ℝ)+1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using he n
  obtain ⟨φ,f,hφ,hf,hw,hq⟩ := fractional_subsequence (fun n ↦ inkIndicator (c n))
    (fun n ↦ measurable_inkIndicator (hc n)) (fun n ↦ inkIndicator_bounds (c n))
    (fun n ↦ sum_inkIndicator (c n)) hE
  exact ⟨c, φ, f, hc, hE, hφ, hf, hw, hq⟩

/-- A measurable `[0,1]`-valued real family on the plane, normalized a.e. and with zero
unit-circle defect a.e. There is no analytic hypothesis besides the coloring witnesses. -/
theorem exists_fractional (h : ApproximateColorings) :
    ∃ f : Ink → Plane → ℝ, (∀ i, Measurable (f i)) ∧ (∀ i x, f i x ∈ Icc 0 1) ∧
      (∀ᵐ x ∂volume, ∑ i, f i x = 1) ∧ (∀ᵐ x ∂volume, ∑ i, f i x * circ (f i) 1 x = 0) := by
  obtain ⟨_,_,f,_,_,_,hf,_,_⟩ := exists_fractional_with_witnesses h
  exact ⟨f,hf.measurable,hf.bounds,hf.simplex,hf.zero_defect⟩

/-- Subtype-valued form of `exists_fractional`. -/
theorem exists_fractional_Icc (h : ApproximateColorings) :
    ∃ f : Ink → Plane → Icc (0:ℝ) 1, (∀ i, Measurable (f i)) ∧
      (∀ᵐ x ∂volume, ∑ i, (f i x : ℝ) = 1) ∧
      (∀ᵐ x ∂volume, ∑ i, (f i x : ℝ) * circ (fun y ↦ (f i y : ℝ)) 1 x = 0) := by
  obtain ⟨f,hm,hb,hs,he⟩ := exists_fractional h
  exact ⟨fun i x ↦ ⟨f i x, hb i x⟩, fun i ↦ (hm i).subtype_mk, hs, he⟩

end HN.Approx
