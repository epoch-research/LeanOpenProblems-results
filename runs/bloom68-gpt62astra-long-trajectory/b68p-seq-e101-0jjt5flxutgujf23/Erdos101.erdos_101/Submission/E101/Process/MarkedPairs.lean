import Submission.E101.Process.MarkedMarginal
import Submission.E101.Stationary.Cross

/-! # A true row supplies a genuine pair, including at tile boundaries

A source at the designated *label* need not be in the physical half-open
unit square. Send it to the square indexed by the floors of its position.
Stationarity changes the base of each term in this transport. In the receiving
square two different live cells cannot both be charged (the separation is in
the product metric). Thus the domination constant is one, even with grid atoms.
-/
namespace E101.Process
open MeasureTheory ProbabilityTheory Stationary Set Filter
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω}
  {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ k, MeasurableSpace (A k)]

/-- A half-open physical cell has diameter at most one, but each individual
pair of its points is at distance *strictly* less than one. -/
theorem Valid.eq_of_pos_mem_unit {x : Code} (v : Valid gap x) {p q : Cell}
    (hp : x.live p = true) (hq : x.live q = true) (h : x.pos p ∈ crossSquare 1) (h' : x.pos q ∈ crossSquare 1) :
    p = q := by
  by_contra ne
  have bound {a b : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1) : |a-b| < 1 :=
    abs_lt.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  apply (v.separated hp hq ne).not_gt
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
  exact ⟨bound h.1 h'.1,bound h.2 h'.2⟩

namespace StaticMarks
variable (M : StaticMarks μ X A) (D : IsDrawing μ gap X)

/-- On a live site the actual ordered pair of role atoms crosses at the stored
position. This is an inequality of measures, not an identification in law. -/
theorem ae_dirac_le_crossing (i j : Role) (hij : i ≠ j) : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true →
    Measure.dirac ((X z).pos p, M.mark z p i, M.mark z p j) ≤
    crossing (M.speed i) (M.speed j) (M.kernel D i z) (M.kernel D j z) := by
  filter_upwards [M.ae_dirac_le_kernel D,M.speed_eq] with z hd hs p hl
  let a := M.mark z p i; let b := M.mark z p j
  let u := ((X z).off (p,i),a); let w := ((X z).off (p,j),b)
  have prod : (Measure.dirac u).prod (Measure.dirac w) ≤ (M.kernel D i z).prod (M.kernel D j z) :=
    Measure.prod_mono (hd p i hl) (hd p j hl)
  rw [Measure.dirac_prod_dirac] at prod
  have hm := measurable_crossMap (M.measurable_speed i) (M.measurable_speed j)
  have push := Measure.map_mono prod hm
  have pt : crossMap (M.speed i) (M.speed j) (u,w) = ((X z).pos p,a,b) := by
    refine Prod.ext ?_ rfl; symm; apply crossPoint_unique (M.transverse_of_ne i j hij a b)
    · dsimp [u,a]; rw [hs p i hl]; simp [Code.off]
    · dsimp [w,b]; rw [hs p j hl]; simp [Code.off]
  rwa [Measure.map_dirac' hm,pt] at push

variable [MeasurableConstVAdd Cell Ω]

/-- Unweighted comparison with the actual mean count of pairs in `[0,1)²`.
In particular no assumption about the probability of a boundary offset is needed. -/
theorem pair_le_crossMarkMean (i j : Role) (hij : i ≠ j) :
    (rowMeasure μ X).map (fun z => (M.code i z,M.code j z)) ≤
    crossMarkMean μ (M.kernel D i) (M.kernel D j) (M.speed i) (M.speed j) := by
  let _ := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  apply Measure.le_iff.mpr; intro s hs
  let f (p : Cell) (z : Ω) := (M.mark z p i,M.mark z p j)
  have mf p : Measurable (f p) := (M.measurable_mark p i).prodMk (M.measurable_mark p j)
  let R (g : Cell) := liveEvent X (-g) ∩ ((fun z => (X z).pos (-g)) ⁻¹' crossSquare 1 ∩ f (-g) ⁻¹' s)
  have mr g : MeasurableSet (R g) := (measurableSet_liveEvent D.measurable _).inter
    (((measurableSet_crossSquare _).preimage ((Code.continuous_pos _).measurable.comp D.measurable)).inter (hs.preimage (mf _)))
  -- Send a root at the closed right/top edge to its *next* integer cell.
  have cover : (f 0 ⁻¹' s ∩ liveEvent X 0 : Set Ω) ≤ᵐ[μ] ⋃ g : Cell, (g +ᵥ ·) ⁻¹' R g := by
    filter_upwards [ae_all_iff.mpr D.equivariant,ae_all_iff.mpr M.covariant] with z hx hc hz
    let P := (X z).pos 0
    let g : Cell := (⌊P.1⌋,⌊P.2⌋)
    have hl : (X z).live (g + -g) = true := by simpa only [add_neg_cancel] using (show (X z).live 0 = true from hz.2)
    have axis (r : ℝ) : r - ⌊r⌋ ∈ Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le r),by linarith [Int.lt_floor_add_one r]⟩
    refine mem_iUnion.mpr ⟨g, ?_, ?_, ?_⟩
    · change (X (g +ᵥ z)).live (-g) = true; rw [hx,Code.shift_live]; exact hl
    · change (X (g +ᵥ z)).pos (-g) ∈ crossSquare 1
      rw [hx,Code.shift_pos,add_neg_cancel]; exact ⟨axis P.1,axis P.2⟩
    · change (M.mark (g +ᵥ z) (-g) i,M.mark (g +ᵥ z) (-g) j) ∈ s
      rw [hc g (-g) i hl,hc g (-g) j hl,add_neg_cancel]; exact hz.1
  have disj : Pairwise (fun g h => AEDisjoint μ (R g) (R h)) := by
    intro g h ne; apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [D.valid] with z v ⟨hg,hh⟩
    exact ne (neg_injective (v.eq_of_pos_mem_unit hg.1 hh.1 hg.2.1 hh.2.1))
  change (rowMeasure μ X).map (f 0) s ≤ _
  rw [Measure.map_apply (mf 0) hs,rowMeasure,Measure.restrict_apply (hs.preimage (mf 0))]
  calc _ ≤ μ (⋃ g : Cell, (g +ᵥ ·) ⁻¹' R g) := measure_mono_ae cover
       _ ≤ ∑' g : Cell, μ ((g +ᵥ ·) ⁻¹' R g) := measure_iUnion_le _
       _ = ∑' g, μ (R g) := tsum_congr fun g => (measurePreserving_vadd g μ).measure_preimage (mr g).nullMeasurableSet
       _ = μ (⋃ g, R g) := (measure_iUnion₀ disj fun g => (mr g).nullMeasurableSet).symm
       _ ≤ crossMarkMean μ (M.kernel D i) (M.kernel D j) (M.speed i) (M.speed j) s := by
         rw [← lintegral_indicator_one (MeasurableSet.iUnion mr), (M.isStripKernel D i).crossMarkMean_apply (M.isStripKernel D j) hs]
         apply lintegral_mono_ae; filter_upwards [M.ae_dirac_le_crossing D i j hij] with z hd
         by_cases hz : z ∈ ⋃ g, R g
         · obtain ⟨g,hg⟩ := mem_iUnion.mp hz
           have mem : ((X z).pos (-g),M.mark z (-g) i,M.mark z (-g) j) ∈ crossSquare 1 ×ˢ s := hg.2
           have h := hd (-g) hg.1 (crossSquare 1 ×ˢ s)
           simpa only [Measure.dirac_apply' _ ((measurableSet_crossSquare _).prod hs),indicator_of_mem mem,indicator_of_mem hz,Pi.one_apply] using h
         · simp [hz]

variable [IsProbabilityMeasure μ]

/-- Sharp weighted domination by the product of the two finite role means. -/
theorem pair_le_crossIntensity (i j : Role) (hij : i ≠ j) :
    (rowMeasure μ X).map (fun z => (M.code i z,M.code j z)) ≤
      crossIntensity (M.speed i) (M.speed j) (M.rho D i) (M.rho D j) := by
  rw [rho,rho,← (M.isStripKernel D i).crossMarkMean_eq (M.isStripKernel D j) (M.transverse_of_ne i j hij) D.erg]
  exact M.pair_le_crossMarkMean D i j hij

theorem pair_ac (i j : Role) (hij : i ≠ j) : (rowMeasure μ X).map (fun z => (M.code i z,M.code j z)) ≪
    (M.rho D i).prod (M.rho D j) :=
  (M.pair_le_crossIntensity D i j hij).absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

end StaticMarks
end
end E101.Process
