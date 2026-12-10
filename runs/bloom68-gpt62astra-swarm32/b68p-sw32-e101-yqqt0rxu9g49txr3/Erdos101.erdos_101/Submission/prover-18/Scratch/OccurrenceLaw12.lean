import Submission.Scratch.OccurrenceNames12
import Submission.Research.StationaryFiniteAPI9.FiniteWindow

/-! # Compact grid laws from finite physical stencils
The area observer is rounded to a nearby grid vertex. This costs a single fixed additive
intercept buffer; different true names at exactly the same coefficients are still counted.
-/
noncomputable section
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
set_option synthInstance.maxSize 8192
namespace Erdos101.OccurrenceGrid
open StationaryFiniteAPI9.ClassicRect (square squareLaw abs_integral_add_squareLaw_sub_le)
variable {M : ℝ≥0}

/-- Direct adapter on the genuine four-event type used by f342/f519. -/
def Stencil.ofFour {n m : ℕ} (l : Fin n → Plane) (e : Fin m → StationaryFiniteAPI9.FiniteWindow.FourEvent l)
    (hb : ∀ j k, |(l ((e j).slot k)).1| ≤ M) : Stencil M :=
  ⟨n,m,l,fun j => (e j).pos,fun j => (e j).slot,hb,fun j => (e j).incident⟩

def band (r : ℝ) : Set Plane := {l | |l.2| < r}
theorem open_band (r : ℝ) : IsOpen (band r) := isOpen_lt (continuous_snd.abs) continuous_const

def rounded (h : ℝ) (X : Book M) (p : Plane) : Book M := shift (tile h p) X

theorem measurable_tile (h : ℝ) : Measurable (tile h) := by unfold tile; fun_prop

theorem measurable_rounded (h : ℝ) (X : Book M) : Measurable (rounded h X) :=
  (measurable_of_countable (fun z : Cell => shift z X)).comp (measurable_tile h)

def gridLaw (R h : ℝ) (X : Book M) : ProbabilityMeasure (Book M) :=
  (squareLaw R).map (measurable_rounded h X).aemeasurable

theorem tile_add_origin {h : ℝ} (hh : h ≠ 0) (z : Cell) (p : Plane) :
    tile h (origin h z + p) = z + tile h p := by
  ext <;> simp [tile,origin,add_div,hh]

theorem rounded_add {h : ℝ} (hh : h ≠ 0) (X : Book M) (z : Cell) (p : Plane) :
    rounded h X (origin h z+p) = shift z (rounded h X p) := by
  rw [rounded,tile_add_origin hh,rounded,shift_add]

theorem measurePreserving_shift_of_tendsto {h : ℝ} (hh : h ≠ 0) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {X : ℕ → Book M} {ν : ProbabilityMeasure (Book M)} (hν : Tendsto (fun n => gridLaw (R n) h (X n)) atTop (𝓝 ν))
    (z : Cell) : MeasurePreserving (shift z) (ν : Measure (Book M)) ν := by
  let μ := fun n => gridLaw (R n) h (X n)
  have hm := (continuous_shift (M := M) z).measurable
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν (continuous_shift z)
  have hmap' : Tendsto (fun n => (μ n).map hm.aemeasurable) atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr; intro f
    have hdiff : Tendsto (fun n => (∫ y, f y ∂((μ n).map hm.aemeasurable)) - ∫ y, f y ∂(μ n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n => ‖f‖*(|(origin h z).1|+|(origin h z).2|)/R n) ?_
        (tendsto_const_nhds.div_atTop hR)
      filter_upwards [hR.eventually_gt_atTop 0] with n hn
      have hF := f.continuous.measurable.comp (measurable_rounded h (X n))
      have H := abs_integral_add_squareLaw_sub_le hn (origin h z) hF (fun p => f.norm_coe_le_norm (rounded h (X n) p))
      simp only [comp_apply, rounded_add hh] at H
      simp only [Real.norm_eq_abs,μ,gridLaw,ProbabilityMeasure.toMeasure_map]
      rw [integral_map hm.aemeasurable f.continuous.measurable.aestronglyMeasurable,
        integral_map (f := fun x => f (shift z x)) (measurable_rounded _ _).aemeasurable (f.continuous.measurable.comp hm).aestronglyMeasurable,
        integral_map (measurable_rounded _ _).aemeasurable f.continuous.measurable.aestronglyMeasurable]
      exact H
    simpa only [μ,sub_add_cancel,zero_add] using hdiff.add (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f)
  have he : ν.map hm.aemeasurable = ν := tendsto_nhds_unique hmap hmap'
  exact ⟨hm,congrArg ProbabilityMeasure.toMeasure he⟩

/-- Every occupied source cell has a whole half-open square of observing centers. -/
def cellTile (h : ℝ) (c : Cell) : Set Plane := {p | tile h p = c}
theorem cellTile_eq {h : ℝ} (hh : 0 < h) (c : Cell) :
    cellTile h c = Ico (h*c.1) (h*((c.1:ℝ)+1)) ×ˢ Ico (h*c.2) (h*((c.2:ℝ)+1)) := by
  ext p; simp only [cellTile,mem_ofPred_eq,tile,Prod.ext_iff,Int.floor_eq_iff,le_div_iff₀ hh,div_lt_iff₀ hh,mem_prod,mem_Ico]
  simp [mul_comm]

theorem squareLaw_tile {R h : ℝ} (hR : 0 < R) (hh : 0 < h) (p : Plane) (hp : p ∈ square (R-h) 0) :
    (squareLaw R : Measure Plane).real (cellTile h (tile h p)) = h^2 / (2*R)^2 := by
  have hs : cellTile h (tile h p) ⊆ square R 0 := by
    intro q hq; apply StationaryFiniteAPI9.FiniteWindow.square_subset_of_inner hp
    exact StationaryFiniteAPI9.FiniteWindow.square_eq_closedBall _ _ ▸ (Metric.mem_closedBall.mpr (dist_lt_of_tile_eq hh hq).le)
  rw [StationaryFiniteAPI9.FiniteWindow.squareLaw_real hR, inter_eq_right.mpr hs, cellTile_eq hh,Measure.volume_eq_prod,measureReal_prod_prod,
    Real.volume_real_Ico,Real.volume_real_Ico]
  simp [mul_add, max_eq_left hh.le, sq]

theorem gridLaw_live_zero (d : Stencil M) {R h : ℝ} (hR : 0 < R) (hh : 0 < h) (hi : d.Separated h)
    (hin : ∀ e, d.point e ∈ square (R-h) 0) :
    (gridLaw R h (d.pack h) : Measure (Book M)).real {X | live X 0} = d.m * (h^2 / (2*R)^2) := by
  classical
  have inj := d.injective_tile hh le_rfl hi
  have hs : rounded h (d.pack h) ⁻¹' {X | live X 0} = ⋃ e ∈ (Finset.univ : Finset (Fin d.m)), cellTile h (tile h (d.point e)) := by
    ext p
    change live (d.pack h) (0+tile h p) ↔ _
    simp only [zero_add,Stencil.live_pack,Finset.mem_univ, iUnion_true,mem_iUnion,cellTile,mem_ofPred_eq]
    constructor
    · rintro ⟨e,he⟩; exact ⟨e,(d.tile_eq_of_owner he).symm⟩
    · rintro ⟨e,hpe⟩; exact ⟨e,hpe ▸ d.owner_some inj e⟩
  have hd : ((Finset.univ : Finset (Fin d.m)) : Set (Fin d.m)).PairwiseDisjoint (fun e => cellTile h (tile h (d.point e))) := by
    intro i _ j _ hne; apply Set.disjoint_left.mpr; intro p hi hj; exact hne (inj (hi.symm.trans hj))
  rw [gridLaw,measureReal_def,ProbabilityMeasure.map_apply' _ _ (isClopen_live _).2.measurableSet, ←measureReal_def,hs,
    measureReal_biUnion_finset hd (fun e _ => (measurable_tile h) (measurableSet_singleton _))]
  simp [squareLaw_tile hR hh _ (hin _)]

/-- Inject the clipped participating name classes into an actual finite line roster. -/
theorem countNames_le_roster (d : Stencil M) (h : ℝ) (z : Cell) (U : Set Plane) (J : Finset (Fin d.n))
    (hj : ∀ a ∈ namesIn h U (shift z (d.pack h)), ∃ i ∈ J, d.lineName h (back z a) = some i) :
    countNames h U (shift z (d.pack h)) ≤ J.card := by
  classical
  let S := namesIn h U (shift z (d.pack h))
  choose f hf hn using fun a : S => hj a a.prop
  let g (a : S) : J := ⟨f a,hf a⟩
  have he : Equivalence (same (d.pack h)) := by
    constructor
    · intro a; exact (d.same_pack _ _ _).mpr rfl
    · intro a b hab; exact (d.same_pack _ _ _).mpr ((d.same_pack _ _ _).mp hab).symm
    · intro a b c hab hbc; exact (d.same_pack _ _ _).mpr (((d.same_pack _ _ _).mp hab).trans ((d.same_pack _ _ _).mp hbc))
  have hi : Injective g := by
    intro a b hab; apply Subtype.ext
    apply eq_of_rep_of_same (equiv_shift he z) a.prop.1 b.prop.1
    exact ((d.same_pack h _ _).mpr ((hn a).trans ((congrArg some (congrArg Subtype.val hab)).trans (hn b).symm)))
  rw [countNames,Measure.count_apply (Set.to_countable _).measurableSet, ←ENNReal.tsum_set_one]
  simpa [ENNReal.tsum_set_one] using ENNReal.tsum_comp_le_tsum_of_injective hi (fun _ : J => (1:ℝ≥0∞))

private theorem coord_err {h : ℝ} (hh : 0 < h) (x : ℝ) : |x - h*(⌊x/h⌋:ℝ)| ≤ h := by
  have h₁ := (le_div_iff₀ hh).mp (Int.floor_le (x/h))
  have h₂ := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x/h))
  rw [abs_le]; constructor <;> nlinarith

theorem rounded_line_band (d : Stencil M) {h B : ℝ} (hh : 0 < h) (p : Plane) :
    countNames h (band B) (rounded h (d.pack h) p) ≤
      (StationaryFiniteAPI9.FiniteWindow.linesIn Finset.univ d.line (StationaryFiniteAPI9.FiniteWindow.interceptBand (B+(M+1)*h)) p).card := by
  apply countNames_le_roster
  intro a ha; let z := tile h p
  obtain ⟨e,he⟩ := (d.live_pack h (back z a).1).mp ha.1.1
  let i := d.edge e a.2
  refine ⟨i,StationaryFiniteAPI9.FiniteWindow.mem_linesIn.mpr ⟨Finset.mem_univ _,?_⟩,by change d.lineName h (back z a) = some _; rw [Stencil.lineName,he]; rfl⟩
  have H : |(coeff h (shift z (d.pack h)) a).2| < B := ha.2
  rw [coeff_shift,d.coeff_pack hh.ne' he] at H
  let u := origin h z
  have H' : |(d.line i).2+(d.line i).1*u.1-u.2| < B := H
  have hx : |p.1-u.1| ≤ h := coord_err hh _
  have hy : |p.2-u.2| ≤ h := coord_err hh _
  change _ ∈ Icc _ _; apply abs_le.mp
  change |(d.line i).2 + (d.line i).1*p.1 - p.2| ≤ _
  calc
    _ = |((d.line i).2 + (d.line i).1*u.1 - u.2) + (d.line i).1*(p.1-u.1) - (p.2-u.2)| := by ring_nf
    _ ≤ |(d.line i).2 + (d.line i).1*u.1 - u.2| + |(d.line i).1*(p.1-u.1)| + |p.2-u.2| := (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ B+(M+1)*h := by rw [abs_mul]; nlinarith [mul_le_mul (d.bound e a.2) hx (abs_nonneg _) (NNReal.coe_nonneg M)]

theorem gridLaw_line_moment (d : Stencil M) {R h B C : ℝ} (hR : 0 < R) (hh : 0 < h) (hB : 0 ≤ B)
    (hn : (d.n : ℝ) ≤ C*R) :
    ∫⁻ X, countNames h (band B) X ∂(gridLaw R h (d.pack h) : Measure (Book M)) ≤ ENNReal.ofReal (C*(B+(M+1)*h)) := by
  let A := B+(M+1)*h
  let J := StationaryFiniteAPI9.FiniteWindow.linesIn Finset.univ d.line (StationaryFiniteAPI9.FiniteWindow.interceptBand A)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hm := (lowerSemicontinuous_countNames (M := M) h (open_band B)).measurable
  rw [gridLaw,ProbabilityMeasure.toMeasure_map,lintegral_map hm (measurable_rounded _ _)]
  have hJ : Integrable (fun p => ((J p).card:ℝ)) (squareLaw R : Measure Plane) :=
    StationaryFiniteAPI9.FiniteWindow.integrable_card_labelsAt _ _ _ (fun i _ => (StationaryFiniteAPI9.FiniteWindow.continuous_rootLine_center _).measurable (StationaryFiniteAPI9.FiniteWindow.measurableSet_interceptBand _))
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal ((J p).card:ℝ) ∂(squareLaw R : Measure Plane) := lintegral_mono fun p => by
      simpa only [ENNReal.ofReal_natCast] using rounded_line_band d (B := B) hh p
    _ = ENNReal.ofReal (∫ p, ((J p).card:ℝ) ∂(squareLaw R : Measure Plane)) :=
      (ofReal_integral_eq_lintegral_ofReal hJ (ae_of_all _ (fun _ => Nat.cast_nonneg _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (StationaryFiniteAPI9.FiniteWindow.integral_card_linesIn_le_of_card _ d.line hR hA (by simpa using hn)
      (StationaryFiniteAPI9.FiniteWindow.measurableSet_interceptBand A) Subset.rfl)

/-- The count is a sum over distinct global class representatives. Fatou is applied on the
*counting* space of their fixed names, not to a.e. convergent samples from different laws. -/
theorem moment_limit {μ : ℕ → ProbabilityMeasure (Book M)} {ν : ProbabilityMeasure (Book M)}
    (hl : Tendsto μ atTop (𝓝 ν)) {h : ℝ} {U : Set Plane} (ho : IsOpen U) {A : ℝ≥0∞}
    (hm : ∀ n, ∫⁻ X, countNames h U X ∂(μ n : Measure (Book M)) ≤ A) :
    ∫⁻ X, countNames h U X ∂(ν : Measure (Book M)) ≤ A := by
  let T (a : Occ) := {Y : Book M | a ∈ namesIn h U Y}
  have op (a : Occ) : IsOpen (T a) := isOpen_mem_namesIn h ho _
  have calc_count (P : Measure (Book M)) : (∫⁻ X, countNames h U X ∂P) = (∫⁻ a, P (T a) ∂Measure.count) := by
    simp_rw [countNames_eq_tsum h U]; rw [lintegral_count,lintegral_tsum]
    · exact tsum_congr (fun a => lintegral_indicator_one (op a).measurableSet)
    · intro a; exact ((measurable_const (a := (1:ℝ≥0∞))).indicator (op a).measurableSet).aemeasurable
  rw [calc_count]; calc
    _ ≤ ∫⁻ a, atTop.liminf (fun n => (μ n : Measure (Book M)) (T a)) ∂Measure.count :=
      lintegral_mono fun a => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl (op a)
    _ ≤ _ := lintegral_liminf_le (fun n => measurable_of_countable _)
    _ ≤ A := liminf_le_of_frequently_le' (.of_forall fun n => (calc_count _).symm.le.trans (hm n))

/-- Every tail of the *same converging subsequence* supplies arbitrary finite replay tests. -/
theorem hull_tails {d : ℕ → Stencil M} {R : ℕ → ℝ} {h : ℝ} {ν : ProbabilityMeasure (Book M)} {φ : ℕ → ℕ}
    (hl : Tendsto (fun n => gridLaw (R (φ n)) h ((d (φ n)).pack h)) atTop (𝓝 ν)) :
    ∀ᵐ X ∂(ν : Measure (Book M)), ∀ k : ℕ, X ∈ hull h (fun j => d (φ (j+k))) := by
  apply ae_all_iff.mpr; intro k
  let T := hull h (fun j => d (φ (j+k)))
  have ho : IsOpen Tᶜ := isClosed_closure.isOpen_compl
  have Hz (j : ℕ) : (gridLaw (R (φ (j+k))) h ((d (φ (j+k))).pack h) : Measure (Book M)) Tᶜ = 0 := by
    rw [gridLaw,ProbabilityMeasure.map_apply' _ _ ho.measurableSet]
    have H : rounded h ((d (φ (j+k))).pack h) ⁻¹' Tᶜ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro p hp
      exact hp (subset_closure (show _ ∈ views h (fun n => d (φ (n+k))) from ⟨j,tile h p,rfl⟩))
    rw [H,measure_empty]
  rw [ae_iff]; apply le_zero_iff.mp
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hl.comp (tendsto_add_atTop_nat k)) ho).trans ?_
  change liminf (fun j => (gridLaw (R (φ (j+k))) h ((d (φ (j+k))).pack h) : Measure (Book M)) Tᶜ) atTop ≤ 0
  simp only [Hz,liminf_const,le_refl]

/-- Deterministic arbitrary-cutoff bound and positive intensity on the *same* ordinary
lattice law. Set `h=s/3` for the inner square and separation in a f519 patch. -/
theorem extract {h κ C : ℝ} (hh : 0 < h) {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (hR : ∀ n, 0 < R n) (d : ℕ → Stencil M)
    (hN : ∀ n, ((d n).n:ℝ) ≤ C*R n) (hE : ∀ n, κ*(R n)^2 ≤ (d n).m)
    (hi : ∀ n, (d n).Separated h) (hin : ∀ n e, (d n).point e ∈ square (R n - h) 0) :
    ∃ (ν : ProbabilityMeasure (Book M)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => gridLaw (R (φ n)) h ((d (φ n)).pack h)) atTop (𝓝 ν) ∧
      (∀ z, MeasurePreserving (shift z) (ν : Measure (Book M)) ν) ∧
      (∀ᵐ X ∂(ν : Measure (Book M)), X ∈ hull h d) ∧
      ENNReal.ofReal (κ*h^2/4) ≤ (ν : Measure (Book M)) {X | live X 0} ∧
      (∀ B, 0 ≤ B → ∫⁻ X, countNames h (band B) X ∂(ν : Measure (Book M)) ≤ ENNReal.ofReal (C*(B+(M+1)*h))) ∧
      ∀ᵐ X ∂(ν : Measure (Book M)), ∀ B : ℝ, (namesIn h (band B) X).Finite := by
  let μ := fun n => gridLaw (R n) h ((d n).pack h)
  obtain ⟨ν,_,φ,hφ,hl⟩ := isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (μ n))
  have mom (B : ℝ) (hB : 0 ≤ B) := moment_limit (h := h) hl (open_band B)
    (fun n => gridLaw_line_moment (d (φ n)) (hR _) hh hB (hN _))
  refine ⟨ν,φ,hφ,hl,measurePreserving_shift_of_tendsto hh.ne' (hr.comp hφ.tendsto_atTop) hl,?_,?_,mom,?_⟩
  · have hn (n : ℕ) : (μ n : Measure (Book M)) ((hull h d)ᶜ) = 0 := by
      dsimp only [μ]; rw [gridLaw,ProbabilityMeasure.map_apply' _ _ isClosed_closure.isOpen_compl.measurableSet]
      have he : (rounded h ((d n).pack h) ⁻¹' (hull h d)ᶜ) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro p hp; exact hp (subset_closure (show _ ∈ views h d from ⟨n,tile h p,rfl⟩))
      rw [he,measure_empty]
    rw [ae_iff]; apply le_zero_iff.mp
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl isClosed_closure.isOpen_compl).trans ?_
    change liminf (fun n => (μ (φ n) : Measure _) (hull h d)ᶜ) atTop ≤ 0
    simp only [hn,liminf_const,le_refl]
  · have cont := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (E := {X | live X 0}) hl (by simp [(isClopen_live (M := M) 0).frontier_eq])
    apply ge_of_tendsto' cont; intro n
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    change _ ≤ (μ (φ n) : Measure (Book M)).real {X | live X 0}
    dsimp only [μ]; rw [gridLaw_live_zero _ (hR _) hh (hi _) (hin _)]
    calc κ*h^2/4 = (κ*(R (φ n))^2) * (h^2/(2*R (φ n))^2) := by field_simp [(hR _).ne']; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (hE _) (by positivity)
  · have hn (k : ℕ) : ∀ᵐ X ∂(ν : Measure (Book M)), (namesIn h (band k) X).Finite := by
      have he := ae_lt_top ((lowerSemicontinuous_countNames (M := M) h (open_band k)).measurable)
        ((mom k (Nat.cast_nonneg _)).trans_lt ENNReal.ofReal_lt_top).ne
      exact he.mono fun X hX => Measure.count_apply_lt_top.mp hX
    filter_upwards [ae_all_iff.mpr hn] with X hX
    intro B; obtain ⟨k,hk⟩ := exists_nat_gt B
    exact (hX k).subset fun a ha => ⟨ha.1,ha.2.trans hk⟩

end Erdos101.OccurrenceGrid
