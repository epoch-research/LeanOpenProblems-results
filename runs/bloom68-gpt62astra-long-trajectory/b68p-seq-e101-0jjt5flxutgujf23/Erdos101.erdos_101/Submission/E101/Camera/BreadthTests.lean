import Submission.E101.Camera.BreadthFinite

/-! # Convenience versions: continuous radii and positive root contacts -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Module Submodule Finset Filter Function
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} {m d : ℕ} (M : Model k m μ gap X)

theorem heavy_mono {W L W' L' : ℝ} {J : Finset Role} (hW : W ≤ W') (hL : L' ≤ L) : Heavy M J W L d ⊆ Heavy M J W' L' d := by
  rintro z ⟨U,⟨hS,h⟩,hsize⟩; exact ⟨U,⟨hS,fun i hi => ⟨(h i hi).1,((h i hi).2.1.trans_le hW),(h i hi).2.2⟩⟩,hL.trans hsize⟩

/-- Rounding the radius does not weaken the moving-plane hypothesis. -/
theorem broad_iff_real [IsFiniteMeasure μ] : Broad M d ↔ ∀ A ε η : ℝ, 0 < A → 0 < ε → 0 < η → ∀ᶠ R : ℝ in atTop,
    μ.real (Heavy M univ (A*R) (ε*R) d) < η := by
  refine ⟨fun h A ε η hA hε hη => ?_,fun h A ε η hA hε hη => tendsto_natCast_atTop_atTop.eventually (h A ε η hA hε hη)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h A (ε/2) η hA (by positivity) hη)
  filter_upwards [eventually_ge_atTop (max 1 (N:ℝ))] with R hR
  have h1 := (le_max_left ..).trans hR
  have ceil := Nat.le_ceil R
  have h₂ : (⌈R⌉₊:ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans h1)]
  apply lt_of_le_of_lt (measureReal_mono (heavy_mono M (mul_le_mul_of_nonneg_left ceil hA.le) ?_))
    (hN ⌈R⌉₊ (Nat.cast_le.mp (((le_max_right ..).trans hR).trans ceil)))
  nlinarith [mul_le_mul_of_nonneg_left h₂ hε.le]

/-- A single two-space would give every true row the same supporting pencil.
This cannot carry positive area intensity, even if the real camera has a
kernel on scalar extension. -/
theorem Model.three_le [IsProbabilityMeasure μ] [MeasurableConstVAdd Cell Ω] {r : ℕ} (hg : 0 < gap)
    (rank : ∀ᵐ z ∂μ, finrank k (M.carrier z) = r) : 3 ≤ r := by
  by_contra! small
  have cap : ∀ᵐ z ∂μ, ∀ p t, (X z).live p = true → (X z).live t = true → p = t := by
    filter_upwards [M.pairs,M.centers,rank] with z pair center dim
    have eqn p (hp : (X z).live p = true) : pencil (M.q z) p = M.carrier z := by
      apply Submodule.eq_of_le_of_finrank_le
      · apply span_le.mpr; rintro _ ⟨j,rfl⟩; exact mem_rowSpan (q := M.q z) (p := p) hp (mem_univ j)
      · obtain ⟨li,e⟩ := pair p hp 0 1 (by decide); rw [dim,e,finrank_span_eq_card li,Fintype.card_fin]; omega
    exact fun p t hp ht => center p t hp ht ((eqn p hp).trans (eqn t ht).symm)
  obtain ⟨δ,pos,_,_,crops⟩ := dense_crops M.drawing hg
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (2/δ))
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop N).and crops).exists
  obtain ⟨z,atMost,P,sub,size,_⟩ := h _ cap
  have bd : P.card ≤ 1 := card_le_one_iff.mpr fun hp ht => atMost _ _ (Core.mem_liveRows.mp (sub hp)).2 (Core.mem_liveRows.mp (sub ht)).2
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) < n := ((le_max_left ..).trans_lt hN).trans_le hn'
  have h2 := (div_lt_iff₀ pos).mp (((le_max_right ..).trans_lt hN).trans_le hn')
  have sz := size.trans (Nat.cast_le.mpr bd); push_cast at sz
  nlinarith only [h2,sz,mul_nonneg pos.le (mul_nonneg (show (0:ℝ) ≤ n by positivity) (sub_nonneg.mpr h1.le))]

variable {M} {J : Finset Role} {ν : Measure (Ω × Keep.Bits)} [IsFiniteMeasure ν]

/-- In particular the stationary flat contains an actual used ray with
positive row intensity, independently of how far a unit-strip representative
was from the receiving root. -/
theorem Selection.touched (H : Selection M J d ν) : 0 < ν.real {z : Ω × Keep.Bits |
    (X z.1).live 0 = true ∧ ∀ a ∈ J, M.q z.1 (0,a) ∈ H.space z} := by
  apply lt_of_lt_of_le H.active (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [H.live] with z hl hb
  exact ⟨hl 0 hb,fun _ ha => mem_rowSpan (q := M.q z.1) (b := z.2) (p := 0) hb ha⟩

end
end E101.Camera.Breadth
