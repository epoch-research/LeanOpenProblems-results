import Submission.E101.Stationary.CrossCell

/-! # Lattice covariance and an exact square sum, including boundary atoms -/

namespace E101.Stationary
open MeasureTheory Set Filter ProbabilityTheory Finset
open scoped ENNReal Topology
noncomputable section

variable {A B Ω : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]

private theorem split_axis {X : Type*} [MeasurableSpace X] (m : Measure X) {g : X → ℝ} (hg : Measurable g)
    {S : Set X} (hS : MeasurableSet S) (n : ℕ) :
    m ((g ⁻¹' Ico 0 (n:ℝ)) ∩ S) = ∑ i ∈ range n, m ((g ⁻¹' Ico (i:ℝ) (i+1)) ∩ S) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← Ico_union_Ico_eq_Ico n.cast_nonneg (show (n:ℝ) ≤ n+1 by linarith), preimage_union,
      union_inter_distrib_right, measure_union, ih, sum_range_succ]
    · exact Disjoint.mono inter_subset_left inter_subset_left (Disjoint.preimage _ Ico_disjoint_Ico_same)
    · exact (measurableSet_Ico.preimage hg).inter hS

private def tile (i j : ℕ) : Set CrossPlane := Ico (i:ℝ) (i+1) ×ˢ Ico (j:ℝ) (j+1)

/-- Exact partition, with no error even when crossings lie on grid lines. -/
private theorem square_tiling (m : Measure (MarkedCross A B)) {T : Set (A × B)} (hT : MeasurableSet T) (n : ℕ) :
    m (crossSquare n ×ˢ T) = ∑ i ∈ range n, ∑ j ∈ range n, m (tile i j ×ˢ T) := by
  let t (p : MarkedCross A B) := p.1.1
  let y (p : MarkedCross A B) := p.1.2
  let z (p : MarkedCross A B) := p.2
  have rect (I J : Set ℝ) : ((I ×ˢ J) ×ˢ T) = (t ⁻¹' I) ∩ ((y ⁻¹' J) ∩ (z ⁻¹' T)) := by
    ext p; exact and_assoc
  have swap (I J : Set ℝ) : ((t ⁻¹' I) ∩ ((y ⁻¹' J) ∩ (z ⁻¹' T))) = (y ⁻¹' J) ∩ ((t ⁻¹' I) ∩ (z ⁻¹' T)) := by
    ext p; exact and_left_comm
  rw [crossSquare, rect, split_axis m (g := t) (by dsimp [t]; fun_prop) (((measurableSet_Ico.preimage
    (show Measurable y by dsimp [y]; fun_prop))).inter (hT.preimage measurable_snd))]
  apply sum_congr rfl; intro i _
  rw [swap, split_axis m (g := y) (by dsimp [y]; fun_prop) ((measurableSet_Ico.preimage
    (show Measurable t by dsimp [t]; fun_prop)).inter (hT.preimage measurable_snd))]
  simp only [tile, rect, swap (Ico (i:ℝ) (i+1)), z]

omit [MeasurableSpace A] [MeasurableSpace B] in
private theorem shift_preimage_unit (i j : ℕ) (T : Set (A × B)) :
    crossShift ((i:ℤ),(j:ℤ)) ⁻¹' (crossSquare 1 ×ˢ T) = tile i j ×ˢ T := by
  ext p
  simp only [Set.mem_preimage, crossShift, crossSquare, tile, Set.mem_prod, Set.mem_Ico, Int.cast_natCast]
  constructor <;> rintro ⟨⟨⟨ha,hb⟩,hc,hd⟩,ht⟩ <;> exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,ht⟩

variable [AddAction (ℤ × ℤ) Ω] {μ : Measure Ω} {ν : Kernel Ω (ℝ × A)} {κ : Kernel Ω (ℝ × B)}
  {v : A → ℝ} {w : B → ℝ} (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w) (sep : Transverse v w)
include K L sep

/-- The box mean of unit counts is *exactly* the normalized unscaled count in
`[0,n)²`. It is a finite sum in a single sample, even before first moments of
crossing counts have been proved. -/
theorem IsStripKernel.ae_crossBoxMean {T : Set (A × B)} (hT : MeasurableSet T) : ∀ᵐ x ∂μ, ∀ n : ℕ,
    latticeBoxMean (fun z => (crossing v w (ν z) (κ z)).real (crossSquare 1 ×ˢ T)) 0 n n x =
    ((n:ℝ)*n)⁻¹ * (crossing v w (ν x) (κ x)).real (crossSquare n ×ˢ T) := by
  filter_upwards [ae_all_iff.2 K.map_shift, ae_all_iff.2 L.map_shift, K.ae_locallyFinite, L.ae_locallyFinite,
    K.ae_square_finite L sep] with x hx hy h₁ h₂ hfin n
  let _ := sigmaFinite_of_offsetSlab h₁; let _ := sigmaFinite_of_offsetSlab h₂
  let m := crossing v w (ν x) (κ x)
  have shift (i j : ℕ) : crossing v w (ν (((i:ℤ),(j:ℤ)) +ᵥ x)) (κ (((i:ℤ),(j:ℤ)) +ᵥ x)) (crossSquare 1 ×ˢ T) =
      m (tile i j ×ˢ T) := by
    rw [hx,hy,crossing_shift K.measurable_speed L.measurable_speed sep, Measure.map_apply (measurable_crossShift _) ((measurableSet_crossSquare _).prod hT), shift_preimage_unit]
  have hf := (hfin n T).ne
  change m (crossSquare n ×ˢ T) ≠ ∞ at hf
  rw [square_tiling m hT] at hf
  simp only [latticeBoxMean_eq_sum, zero_add, measureReal_def, shift]
  change _ = _ * (m (crossSquare n ×ˢ T)).toReal
  rw [square_tiling m hT, ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hf)]
  congr 1; apply sum_congr rfl; intro i hi
  exact (ENNReal.toReal_sum (ENNReal.sum_ne_top.mp (ENNReal.sum_ne_top.mp hf i hi))).symm

end
end E101.Stationary
