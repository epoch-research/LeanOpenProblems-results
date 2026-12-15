import FormalConjecturesUtil

/-!
# From local covers to compact affine avoidance

This file proves an abstract local-to-global reduction for arbitrary subsets of
`ℝ`.  It does not assume any local cover exists for a particular pattern.
-/

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace LocalCover

/-- `G` meets all affine images of `X` whose translation and positive scale
lie in the fixed parameter rectangle `[0,1] × [1,2]`. -/
def HitsLocalRectangle (X G : Set ℝ) : Prop :=
  ∀ b ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (1 : ℝ) 2,
    ((fun x : ℝ => b + a * x) '' X ∩ G).Nonempty

/-- There are arbitrarily small open sets hitting the local parameter rectangle.
The bounds are extended nonnegative reals, the natural codomain of `volume`. -/
def HasLocalCovers (X : Set ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ G : Set ℝ,
    IsOpen G ∧ volume G < ε ∧ HitsLocalRectangle X G

/-- It is equivalent, and often more convenient, to give the local-cover
hypothesis using positive real volume budgets. -/
theorem hasLocalCovers_of_real {X : Set ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ G : Set ℝ,
      IsOpen G ∧ volume G < ENNReal.ofReal ε ∧ HitsLocalRectangle X G) :
    HasLocalCovers X := by
  intro ε hε
  have hpos : 0 < min ε 1 := lt_min hε (by norm_num)
  have hfin : min ε 1 ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (min_le_right ε 1) (by norm_num))
  obtain ⟨G, hGopen, hGsmall, hGhit⟩ :=
    h (min ε 1).toReal (ENNReal.toReal_pos (ne_of_gt hpos) hfin)
  refine ⟨G, hGopen, ?_, hGhit⟩
  apply lt_of_lt_of_le _ (min_le_left ε 1)
  simpa only [ENNReal.ofReal_toReal hfin] using hGsmall

/-- Real and extended-nonnegative-real local budgets give exactly the same
hypothesis. -/
theorem hasLocalCovers_iff_real (X : Set ℝ) :
    HasLocalCovers X ↔
      ∀ ε : ℝ, 0 < ε → ∃ G : Set ℝ,
        IsOpen G ∧ volume G < ENNReal.ofReal ε ∧ HitsLocalRectangle X G := by
  constructor
  · intro h ε hε
    exact h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  · exact hasLocalCovers_of_real

/-- The image of a small local hit set hits the corresponding scaled and
translated rectangle. The pattern here is the actual set `X`, not a limit
or a modified version of it. -/
theorem hits_scaled_rectangle {X G : Set ℝ} (hG : HitsLocalRectangle X G)
    {r t a b : ℝ} (hr : 0 < r)
    (ha : a ∈ Icc r (2 * r)) (hb : b ∈ Icc t (t + r)) :
    ((fun x : ℝ => a * x + b) '' X ∩ (fun y : ℝ => t + r * y) '' G).Nonempty := by
  have hb' : (b - t) / r ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hb.1) hr.le
    · apply (div_le_iff₀ hr).2
      linarith [hb.2]
  have ha' : a / r ∈ Icc (1 : ℝ) 2 := by
    constructor
    · apply (le_div_iff₀ hr).2
      linarith [ha.1]
    · apply (div_le_iff₀ hr).2
      linarith [ha.2]
  obtain ⟨_, ⟨x, hx, rfl⟩, hxG⟩ := hG ((b - t) / r) hb' (a / r) ha'
  refine ⟨a * x + b, ⟨x, hx, rfl⟩, ⟨(b - t) / r + (a / r) * x, hxG, ?_⟩⟩
  field_simp
  ring

/-- Positive rational scales and rational translations index our patches. -/
abbrev Parameters := {r : ℚ // 0 < r} × ℚ

/-- Every positive real scale and every real translation occur in at least one
rational rectangle of the form `[r,2r] × [t,t+r]`. -/
theorem exists_rational_rectangle (a b : ℝ) (ha : 0 < a) :
    ∃ p : Parameters,
      ((p.1 : ℚ) : ℝ) ≤ a ∧ a ≤ 2 * ((p.1 : ℚ) : ℝ) ∧
      (p.2 : ℝ) ≤ b ∧ b ≤ (p.2 : ℝ) + ((p.1 : ℚ) : ℝ) := by
  obtain ⟨r, hrlo, hrhi⟩ := exists_rat_btwn (show a / 2 < a by linarith)
  have hrpos : 0 < (r : ℝ) := by linarith
  obtain ⟨t, htlo, hthi⟩ := exists_rat_btwn (show b - (r : ℝ) < b by linarith)
  refine ⟨⟨⟨r, Rat.cast_pos.mp hrpos⟩, t⟩, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> linarith

/-- Lebesgue volume under any affine image of a set (including scale zero). -/
theorem volume_affine_image (r t : ℝ) (G : Set ℝ) :
    volume ((fun x : ℝ => t + r * x) '' G) = ENNReal.ofReal |r| * volume G := by
  have heq : (fun x : ℝ => t + r * x) '' G = (fun x : ℝ => t + x) '' (r • G) := by
    rw [← image_smul, image_image]
    rfl
  rw [heq, image_add_left, measure_preimage_add]
  simpa only [Module.finrank_self, pow_one] using
    (Measure.addHaar_smul (volume : Measure ℝ) r G)

/-- A nonzero affine map takes open sets to open sets. -/
theorem isOpen_affine_image {r t : ℝ} (hr : r ≠ 0) {G : Set ℝ} (hG : IsOpen G) :
    IsOpen ((fun x : ℝ => t + r * x) '' G) := by
  exact ((Homeomorph.mulLeft₀ r hr).trans (Homeomorph.addLeft t)).isOpenMap G hG

/-- Reflection preserves Lebesgue volume, even for nonmeasurable sets. -/
theorem volume_neg (G : Set ℝ) : volume (-G) = volume G := by
  simpa only [Set.neg_preimage] using
    (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding G

/-- An arbitrarily small open set hits every positive-scale affine image.
One patch is used for each pair of a positive rational scale and a rational
translation, with volumes controlled by an encoded geometric series. -/
theorem exists_small_open_hit_positive (X : Set ℝ) (h : HasLocalCovers X)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ U : Set ℝ, IsOpen U ∧ volume U < ε ∧
      ∀ a b : ℝ, 0 < a → ((fun x : ℝ => a * x + b) '' X ∩ U).Nonempty := by
  classical
  let δ : ℝ≥0∞ := min ε 1
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min hε (by norm_num)
  have hδfin : δ ≠ ∞ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (min_le_right ε 1) (by norm_num)
  let w (p : Parameters) : ℝ≥0∞ :=
    (δ / 2 / 2) * (2⁻¹ : ℝ≥0∞) ^ Encodable.encode p
  have hwpos (p : Parameters) : 0 < w p := by
    have hhalf : 0 < δ / 2 := ENNReal.div_pos (ne_of_gt hδpos) (by norm_num)
    have hquarter : 0 < δ / 2 / 2 := ENNReal.div_pos (ne_of_gt hhalf) (by norm_num)
    have hpow : (2⁻¹ : ℝ≥0∞) ^ Encodable.encode p ≠ 0 :=
      ENNReal.pow_ne_zero (ENNReal.inv_ne_zero.mpr (by norm_num)) _
    exact ENNReal.mul_pos (ne_of_gt hquarter) hpow
  have hrpos (p : Parameters) : 0 < ((p.1 : ℚ) : ℝ) := by
    exact Rat.cast_pos.mpr p.1.property
  have hlocal (p : Parameters) :
      ∃ G : Set ℝ, IsOpen G ∧
        volume G < w p / ENNReal.ofReal ((p.1 : ℚ) : ℝ) ∧ HitsLocalRectangle X G := by
    apply h
    exact ENNReal.div_pos (ne_of_gt (hwpos p)) ENNReal.ofReal_ne_top
  choose G hGopen hGsmall hGhits using hlocal
  let V (p : Parameters) : Set ℝ :=
    (fun y : ℝ => (p.2 : ℝ) + ((p.1 : ℚ) : ℝ) * y) '' G p
  have hVopen (p : Parameters) : IsOpen (V p) :=
    isOpen_affine_image (ne_of_gt (hrpos p)) (hGopen p)
  have hVsmall (p : Parameters) : volume (V p) ≤ w p := by
    dsimp [V]
    rw [volume_affine_image, abs_of_pos (hrpos p)]
    calc
      ENNReal.ofReal ((p.1 : ℚ) : ℝ) * volume (G p)
          ≤ ENNReal.ofReal ((p.1 : ℚ) : ℝ) *
              (w p / ENNReal.ofReal ((p.1 : ℚ) : ℝ)) := by
                gcongr
                exact le_of_lt (hGsmall p)
      _ = w p := ENNReal.mul_div_cancel
        (ne_of_gt (ENNReal.ofReal_pos.mpr (hrpos p))) ENNReal.ofReal_ne_top
  let U : Set ℝ := ⋃ p : Parameters, V p
  have hUsmall : volume U ≤ δ / 2 := by
    calc
      volume U ≤ ∑' p : Parameters, volume (V p) := measure_iUnion_le V
      _ ≤ ∑' p : Parameters, w p := ENNReal.tsum_le_tsum hVsmall
      _ = (δ / 2 / 2) * ∑' p : Parameters,
          (2⁻¹ : ℝ≥0∞) ^ Encodable.encode p := by
            dsimp [w]
            rw [ENNReal.tsum_mul_left]
      _ ≤ (δ / 2 / 2) * 2 := by
        gcongr
        exact ENNReal.tsum_geometric_two_encode_le_two
      _ = δ / 2 := by rw [mul_two, ENNReal.add_halves]
  refine ⟨U, isOpen_iUnion hVopen, ?_, ?_⟩
  · exact (lt_of_le_of_lt hUsmall
      (ENNReal.half_lt_self (ne_of_gt hδpos) hδfin)).trans_le (min_le_left ε 1)
  · intro a b ha
    obtain ⟨p, hrlo, hrhi, htlo, hthi⟩ := exists_rational_rectangle a b ha
    obtain ⟨y, hyX, hyV⟩ :=
      hits_scaled_rectangle (hGhits p) (hrpos p) ⟨hrlo, hrhi⟩ ⟨htlo, hthi⟩
    exact ⟨y, hyX, mem_iUnion.mpr ⟨p, hyV⟩⟩

/-- An arbitrarily small open set hits every nonzero-scale affine image. The
negative scales are covered by reflecting the positive-scale hit set. -/
theorem exists_small_open_hit_affine (X : Set ℝ) (h : HasLocalCovers X)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ U : Set ℝ, IsOpen U ∧ volume U < ε ∧
      ∀ a b : ℝ, a ≠ 0 → ((fun x : ℝ => a * x + b) '' X ∩ U).Nonempty := by
  let δ : ℝ≥0∞ := min ε 1
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min hε (by norm_num)
  have hδfin : δ ≠ ∞ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (min_le_right ε 1) (by norm_num)
  have hhalf : 0 < δ / 2 := ENNReal.div_pos (ne_of_gt hδpos) (by norm_num)
  have hquarter : 0 < δ / 2 / 2 := ENNReal.div_pos (ne_of_gt hhalf) (by norm_num)
  obtain ⟨U, hUopen, hUsmall, hUhit⟩ :=
    exists_small_open_hit_positive X h (δ / 2 / 2) hquarter
  refine ⟨U ∪ -U, hUopen.union hUopen.neg, ?_, ?_⟩
  · calc
      volume (U ∪ -U) ≤ volume U + volume (-U) := measure_union_le U (-U)
      _ = volume U + volume U := by rw [volume_neg]
      _ ≤ δ / 2 / 2 + δ / 2 / 2 := add_le_add hUsmall.le hUsmall.le
      _ = δ / 2 := ENNReal.add_halves _
      _ < δ := ENNReal.half_lt_self (ne_of_gt hδpos) hδfin
      _ ≤ ε := min_le_left ε 1
  · intro a b ha
    rcases lt_or_gt_of_ne ha with haneg | hapos
    · obtain ⟨_, ⟨x, hx, rfl⟩, hxU⟩ := hUhit (-a) (-b) (neg_pos.mpr haneg)
      have hxneg : a * x + b ∈ -U := by
        apply Set.mem_neg.mpr
        simpa only [neg_add, neg_mul] using hxU
      exact ⟨a * x + b, ⟨x, hx, rfl⟩, Or.inr hxneg⟩
    · obtain ⟨y, hyX, hyU⟩ := hUhit a b hapos
      exact ⟨y, hyX, Or.inl hyU⟩

/-- The local-cover hypothesis yields a compact positive-measure avoiding set
inside `[0,1]`; no regularity, boundedness, or cardinality assumption is made
on the pattern. -/
theorem exists_compact_avoiding_in_unit_interval (X : Set ℝ) (h : HasLocalCovers X) :
    ∃ E : Set ℝ, E ⊆ Icc (0 : ℝ) 1 ∧ IsCompact E ∧ MeasurableSet E ∧
      0 < volume E ∧
      ∀ a b : ℝ, a ≠ 0 → ¬ (fun x : ℝ => a * x + b) '' X ⊆ E := by
  obtain ⟨U, hUopen, hUsmall, hUhit⟩ :=
    exists_small_open_hit_affine X h (1 / 2) (by norm_num)
  let E : Set ℝ := Icc (0 : ℝ) 1 \ U
  have hEcompact : IsCompact E := isCompact_Icc.diff hUopen
  have hIvol : volume (Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hless : volume U < volume (Icc (0 : ℝ) 1) := by
    rw [hIvol]
    exact lt_trans hUsmall (by norm_num)
  have hEpos : 0 < volume E :=
    lt_of_lt_of_le (tsub_pos_iff_lt.mpr hless) le_measure_sdiff
  refine ⟨E, sdiff_subset, hEcompact, hEcompact.measurableSet, hEpos, ?_⟩
  intro a b ha hsub
  obtain ⟨y, hyX, hyU⟩ := hUhit a b ha
  exact (hsub hyX).2 hyU

/-- The requested generic compact affine-avoidance conclusion. -/
theorem exists_compact_affine_avoiding (X : Set ℝ)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ G : Set ℝ,
      IsOpen G ∧ volume G < ε ∧
        ∀ b ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (1 : ℝ) 2,
          ((fun x : ℝ => b + a * x) '' X ∩ G).Nonempty) :
    ∃ E : Set ℝ, IsCompact E ∧ MeasurableSet E ∧ 0 < volume E ∧
      ∀ a b : ℝ, a ≠ 0 → ¬ (fun x : ℝ => a * x + b) '' X ⊆ E := by
  obtain ⟨E, _, hcompact, hmeas, hpos, havoid⟩ :=
    exists_compact_avoiding_in_unit_interval X h
  exact ⟨E, hcompact, hmeas, hpos, havoid⟩

/-- The same compact-avoidance result with strictly positive real budgets.
The local hitting condition is stated directly for the actual pattern `X`. -/
theorem exists_compact_affine_avoiding_of_real (X : Set ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ G : Set ℝ,
      IsOpen G ∧ volume G < ENNReal.ofReal ε ∧
        ∀ b ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (1 : ℝ) 2,
          ((fun x : ℝ => b + a * x) '' X ∩ G).Nonempty) :
    ∃ E : Set ℝ, IsCompact E ∧ MeasurableSet E ∧ 0 < volume E ∧
      ∀ a b : ℝ, a ≠ 0 → ¬ (fun x : ℝ => a * x + b) '' X ⊆ E :=
  exists_compact_affine_avoiding X (hasLocalCovers_of_real h)

end LocalCover

#print axioms LocalCover.hits_scaled_rectangle
#print axioms LocalCover.exists_rational_rectangle
#print axioms LocalCover.volume_affine_image
#print axioms LocalCover.hasLocalCovers_iff_real
#print axioms LocalCover.exists_small_open_hit_positive
#print axioms LocalCover.exists_small_open_hit_affine
#print axioms LocalCover.exists_compact_avoiding_in_unit_interval
#print axioms LocalCover.exists_compact_affine_avoiding
#print axioms LocalCover.exists_compact_affine_avoiding_of_real
