import Submission.Scratch.OccurrenceStationary12

/-! # Physical intensities of the simple, finitely liftable process -/
noncomputable section
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal
set_option synthInstance.maxSize 8192
namespace Erdos101.OccurrenceGrid.Physical
open StationaryFiniteAPI9.ClassicRect (square)
variable {M : ℝ≥0}

def unitWindow : Set Plane := Ico 0 1 ×ˢ Ico 0 1
def unitEvents (h : ℝ) (x : Space M) : Set Cell := {c | event h x c ∧ point h x c ∈ unitWindow}
def slab (h B : ℝ) (x : Space M) : Set Occ := {a | line h x a ∧ |(graph h x a).2| ≤ B}
def eventCount (h : ℝ) (x : Space M) : ℝ≥0∞ := Measure.count (unitEvents h x)
def slabCount (h B : ℝ) (x : Space M) : ℝ≥0∞ := Measure.count (slab h B x)

private theorem measurable_count {A I : Type*} [MeasurableSpace A] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Countable I] (S : A → Set I) (hs : ∀ i, MeasurableSet {x | i ∈ S x}) : Measurable (fun x => Measure.count (S x)) := by
  have H (x : A) : Measure.count (S x) = ∑' i : I, {y | i ∈ S y}.indicator (fun _ => (1:ℝ≥0∞)) x := by
    rw [Measure.count_apply (Set.to_countable _).measurableSet,← ENNReal.tsum_set_one,tsum_subtype _ (fun _ : I => (1:ℝ≥0∞))]; rfl
  simp_rw [H]; exact Measurable.tsum fun i => measurable_const.indicator (hs i)

theorem measurable_eventCount (h : ℝ) : Measurable (eventCount (M := M) h) := measurable_count _ fun _c =>
  (measurableSet_event _ _).inter ((measurable_point _ _) (measurableSet_Ico.prod measurableSet_Ico))
theorem measurable_slabCount (h B : ℝ) : Measurable (slabCount (M := M) h B) := measurable_count _ fun a =>
  (measurableSet_line _ _).inter (measurableSet_le (measurable_graph h a).snd.abs measurable_const)

/-- Uniform finite box for every physical-window count, including endpoint offsets 0 and 1. -/
def box (h L : ℝ) : Finset Cell := Finset.Icc ((-⌈L/h⌉-2,-⌈L/h⌉-2):Cell) ((⌈L/h⌉+2,⌈L/h⌉+2):Cell)

theorem point_box {h : ℝ} (hh : 0 < h) {L : ℝ} (x : Space M) (c : Cell)
    (hx : |(point h x c).1| ≤ L) (hy : |(point h x c).2| ≤ L) : c ∈ box h L := by
  have aux (a : ℤ) (r : unitInterval) (s : UnitAddCircle) (H : |h*((a:ℝ)+r)-h*Phase.u s| ≤ L) :
      -⌈L/h⌉-2 ≤ a ∧ a ≤ ⌈L/h⌉+2 := by
    rw [←mul_sub,abs_mul,abs_of_pos hh,mul_comm,←le_div_iff₀ hh] at H
    have HC := Int.le_ceil (L/h)
    have hr := r.prop; have hu := Phase.u_bounds s; rw [abs_le] at H
    constructor
    · have : -(⌈L/h⌉:ℝ)-2 ≤ a := by linarith [hr.2,hu.1,H.1]
      exact_mod_cast this
    · have : (a:ℝ) ≤ (⌈L/h⌉:ℝ)+2 := by linarith [hr.1,hu.2,H.2]
      exact_mod_cast this
  have ha := aux c.1 (x.2.1.1 c).2.1.1 x.1.1 hx
  have hb := aux c.2 (x.2.1.1 c).2.1.2 x.1.2 hy
  exact Finset.mem_Icc.mpr ⟨⟨ha.1,hb.1⟩,ha.2,hb.2⟩

theorem unitEvents_subset {h : ℝ} (hh : 0 < h) (x : Space M) : unitEvents h x ⊆ ↑(box h 1) := by
  intro c H; exact point_box hh x c (by rw [abs_of_nonneg H.2.1.1]; exact H.2.1.2.le)
    (by rw [abs_of_nonneg H.2.2.1]; exact H.2.2.2.le)

theorem eventCount_bound {h : ℝ} (hh : 0 < h) (x : Space M) : eventCount h x ≤ (box h 1).card :=
  (measure_mono (μ := Measure.count) (unitEvents_subset hh x)).trans_eq (Measure.count_apply_finset _)

theorem slab_subset {h : ℝ} (hh : 0 < h) {x : Space M} (he : Equivalence (same x.2.1)) (B : ℝ) :
    slab h B x ⊆ namesIn h (band (B+(M+1)*h+1)) x.2.1 := by
  intro a ha; refine ⟨Bit.issued_rep he ha.1,?_⟩
  let b := (coeff h x.2.1 a).2; let m := slope x.2.1 a; let u := Phase.originAt h x.1
  have H : |b + m*u.1 - u.2| ≤ B := ha.2
  have hu (t : UnitAddCircle) : |h*Phase.u t| ≤ h := by
    rw [abs_of_nonneg (mul_nonneg hh.le (Phase.u_bounds _).1)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Phase.u_bounds t).2.le hh.le
  have hm : |m| ≤ M := abs_le.mpr ((x.2.1.1 a.1).2.2 a.2).prop
  have hx : |u.1| ≤ h := hu _; have hy : |u.2| ≤ h := hu _
  change |b| < _
  calc |b| = |(b+m*u.1-u.2) - m*u.1 + u.2| := by ring_nf
       _ ≤ |b+m*u.1-u.2| + |m*u.1| + |u.2| := (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
       _ < _ := by rw [abs_mul]; nlinarith [mul_le_mul hm hx (abs_nonneg _) M.coe_nonneg]

theorem slab_moment {h B C : ℝ} (hh : 0 < h) (hB : 0 ≤ B) {P : Measure (Book M)} [IsProbabilityMeasure P]
    (he : ∀ᵐ X ∂P, Equivalence (same X))
    (hm : ∀ r, 0 ≤ r → ∫⁻ X, countNames h (band r) X ∂P ≤ ENNReal.ofReal (C*(r+(M+1)*h))) :
    ∫⁻ x, slabCount h B x ∂(law P) ≤ ENNReal.ofReal (C*(B+(M+1)*h+1+(M+1)*h)) := by
  let r := B+(M+1)*h+1
  calc
    _ ≤ ∫⁻ x : Space M, countNames h (band r) x.2.1 ∂(law P) := by
      apply lintegral_mono_ae; filter_upwards [(project P).quasiMeasurePreserving.ae he] with x hx
      exact measure_mono (slab_subset hh hx B)
    _ = _ := (project P).lintegral_comp ((lowerSemicontinuous_countNames h (open_band r)).measurable)
    _ ≤ _ := hm r (by dsimp [r]; positivity)

theorem measurableSet_hit (h : ℝ) : MeasurableSet {x : Space M | (unitEvents h x).Nonempty} := by
  change MeasurableSet {x : Space M | ∃ c, event h x c ∧ point h x c ∈ unitWindow}
  rw [Set.ofPred_exists]; exact MeasurableSet.iUnion fun c => (measurableSet_event h c).inter ((measurable_point h c) (measurableSet_Ico.prod measurableSet_Ico))

/-- Positive probability of a kept grid row implies positive ordinary *physical* cell
intensity. Moving by any integer vector is allowed, also for nonintegral grid spacing. -/
theorem cell_intensity {h : ℝ} (hh : 0 < h) {P : Measure (Book M)} [IsProbabilityMeasure P]
    (hmove : ∀ v, MeasurePreserving (move h v) (law P) (law P))
    (hkeep : 0 < (Bit.law P) {Y | Bit.kept h Y 0}) :
    0 < ∫⁻ x, eventCount h x ∂(law P) := by
  let Hit : Set (Space M) := {x | (unitEvents h x).Nonempty}
  have hm : MeasurableSet Hit := measurableSet_hit h
  have hpos : 0 < (law P) {x | event h x 0} := by
    change 0 < (Phase.haar.prod (Bit.law P)) (Prod.snd ⁻¹' {Y : Bit.Screen M | Bit.kept h Y 0})
    rw [measurePreserving_snd.measure_preimage (Bit.measurableSet_kept h (M := M) 0).nullMeasurableSet]; exact hkeep
  have hsub : {x : Space M | event h x 0} ⊆ ⋃ z : Cell, move h (origin 1 z) ⁻¹' Hit := by
    intro x hx; let p := point h x 0; let z := tile 1 p; let v := origin 1 z
    let c := -Phase.carry h v x.1
    have hes : eventBack h v x c = 0 := neg_add_cancel _
    have hev := (event_move_iff h v x c).mpr (hes ▸ hx)
    refine mem_iUnion.mpr ⟨z,c,hev,?_⟩
    have H : point h (move h v x) c = p-v := by rw [point_move hh.ne',hes]; rfl
    change point h (move h v x) c ∈ unitWindow
    rw [H]; dsimp [p,v,z,origin,tile,unitWindow]; simp only [div_one,one_mul]
    exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,Int.fract_nonneg _,Int.fract_lt_one _⟩
  have hHit : 0 < (law P) Hit := by
    by_contra! hz; have hz' := nonpos_iff_eq_zero.mp hz
    have hzero : (law P) (⋃ z : Cell, move h (origin 1 z) ⁻¹' Hit) = 0 := measure_iUnion_null fun z =>
      ((hmove _).measure_preimage hm.nullMeasurableSet).trans hz'
    exact hpos.not_ge ((measure_mono hsub).trans hzero.le)
  rw [lintegral_pos_iff_support (measurable_eventCount h)]
  exact hHit.trans_le (measure_mono fun x ⟨c,hc⟩ => (show 0 < eventCount h x by
    exact lt_of_lt_of_le (by simp : 0 < Measure.count {c}) (measure_mono (singleton_subset_iff.mpr hc))).ne')

/-- Reroot at phase zero is not used: the law is the literal Haar product on the enlarged
space. Limit hypotheses on caps are replaced by honest source-side certificates. -/
structure Result {N : Type*} (d : N → Stencil M) (h C : ℝ) (μ : Measure (Space M)) : Prop where
  pmp : ∀ v : Plane, MeasurePreserving (move h v) μ μ
  hull_ae : ∀ᵐ x ∂μ, x.2.1 ∈ hull h d
  positive_cell : 0 < ∫⁻ x, eventCount h x ∂μ
  finite_cell : (∫⁻ x, eventCount h x ∂μ) ≠ ∞
  first_moment : ∀ B : ℝ, 0 ≤ B → ∫⁻ x, slabCount h B x ∂μ ≤ ENNReal.ofReal (C*(B+(M+1)*h+1+(M+1)*h))
  finite_lines : ∀ᵐ x ∂μ, ∀ B : ℝ, (slab h B x).Finite
  simple : ∀ᵐ x ∂μ, InjOn (graph h x) {a | line h x a} ∧ InjOn (point h x) {c | event h x c}
  cap_liftable : ∀ᵐ x ∂μ, (drawing h x).CapLift

theorem extract_simple_subsequence {h κ C : ℝ} (hh : 0 < h) (hκ : 0 < κ) {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (hR : ∀ n, 0 < R n) (d : ℕ → Stencil M)
    (hN : ∀ n, ((d n).n:ℝ) ≤ C*R n) (hE : ∀ n, κ*(R n)^2 ≤ (d n).m)
    (hi : ∀ n, (d n).Separated h) (hin : ∀ n e, (d n).point e ∈ square (R n - h) 0)
    (B : Fin 4 → Set ℝ) (hc : ∀ k, IsClosed (B k)) (hD : Pairwise (fun j k => Disjoint (B j) (B k)))
    (hslots : ∀ n e k, ((d n).line ((d n).edge e k)).1 ∈ B k)
    (hlin : ∀ n, Injective (d n).line) (hcap : ∀ n, Ordinary29.DualCap Finset.univ (d n).line) :
    ∃ (P : ProbabilityMeasure (Book M)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => gridLaw (R (φ n)) h ((d (φ n)).pack h)) atTop (𝓝 P) ∧
      (∀ᵐ x ∂law (P : Measure (Book M)), ∀ k : ℕ, x.2.1 ∈ hull h (fun j => d (φ (j+k)))) ∧
      Result d h C (law (P : Measure (Book M))) := by
  obtain ⟨P,φ,hφ,hl,hmp,hx,hpos,hm,hf⟩ := OccurrenceGrid.extract hh hr hR d hN hE hi hin
  have he := hx.mono (fun _ => equivalence_hull)
  have hv := preserving_move h he hmp
  have Hx := (project _).quasiMeasurePreserving.ae hx
  have pos0 : 0 < (P : Measure (Book M)) {X | live X 0} := (ENNReal.ofReal_pos.mpr (show 0 < κ*h^2/4 by positivity)).trans_le hpos
  have hk : 0 < Bit.law (P : Measure (Book M)) {Y | Bit.kept h Y 0} := by
    apply Bit.positive_kept 0 pos0
    filter_upwards [hx,hf] with X hX hF
    refine ⟨equivalence_hull hX,coeff_same hX hh.ne',?_,?_⟩
    · intro l; exact (hF (|l.2|+1)).subset (fun i hi => ⟨hi.1,by change |(coeff h X i).2| < _; rw [hi.2]; linarith⟩)
    · intro h0 j k hjk; by_contra hne
      have h := bands_hull hX B hc hslots 0
      have hm : slope X (0,j) = slope X (0,k) := congrArg Prod.fst hjk
      exact Set.disjoint_left.mp (hD hne) (h j h0) (hm ▸ h k h0)
  have hp (n : ℕ) : Injective (d n).point := by
    intro e f he; by_contra hne; have H : h ≤ dist ((d n).point e) ((d n).point f) := hi n hne; rw [he,dist_self] at H; exact hh.not_ge H
  refine ⟨P,φ,hφ,hl,(project _).quasiMeasurePreserving.ae (hull_tails hl),hv,Hx,cell_intensity hh hv hk,?_,fun B hB => slab_moment hh hB he hm,?_,?_,?_⟩
  · apply ne_of_lt
    calc _ ≤ ∫⁻ _ : Space M, ((box h 1).card : ℝ≥0∞) ∂(law (P:Measure (Book M))) := lintegral_mono fun x => eventCount_bound hh x
         _ < ∞ := by rw [lintegral_const,measure_univ, mul_one]; exact ENNReal.natCast_lt_top _
  · filter_upwards [Hx,(project _).quasiMeasurePreserving.ae hf] with x hg hf'
    exact fun B => (hf' _).subset (slab_subset hh (equivalence_hull hg) B)
  · exact Hx.mono fun x hg => ⟨graph_injective hh.ne' hg,point_injective hh.ne' hh hi hg⟩
  · exact Hx.mono fun x hg => drawing_capLift hh.ne' hg hlin hp hcap

theorem extract_simple {h κ C : ℝ} (hh : 0 < h) (hκ : 0 < κ) {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (hR : ∀ n, 0 < R n) (d : ℕ → Stencil M)
    (hN : ∀ n, ((d n).n:ℝ) ≤ C*R n) (hE : ∀ n, κ*(R n)^2 ≤ (d n).m)
    (hi : ∀ n, (d n).Separated h) (hin : ∀ n e, (d n).point e ∈ square (R n - h) 0)
    (B : Fin 4 → Set ℝ) (hc : ∀ k, IsClosed (B k)) (hD : Pairwise (fun j k => Disjoint (B j) (B k)))
    (hslots : ∀ n e k, ((d n).line ((d n).edge e k)).1 ∈ B k)
    (hlin : ∀ n, Injective (d n).line) (hcap : ∀ n, Ordinary29.DualCap Finset.univ (d n).line) :
    ∃ P : ProbabilityMeasure (Book M), Result d h C (law (P : Measure (Book M))) := by
  obtain ⟨ν,_,_,_,_,H⟩ := extract_simple_subsequence hh hκ hr hR d hN hE hi hin B hc hD hslots hlin hcap
  exact ⟨ν,H⟩

end Erdos101.OccurrenceGrid.Physical
