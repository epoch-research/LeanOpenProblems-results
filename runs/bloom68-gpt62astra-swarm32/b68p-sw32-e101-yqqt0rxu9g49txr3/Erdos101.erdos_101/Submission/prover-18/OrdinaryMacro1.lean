import Submission.OrdinaryRosterAPI29
import Submission.MacroReroot1
import Submission.MacroRow1
import Submission.RosterSelect1

/-!
# Macroscopic rooting of the ordinary named model

A source array is attached to the *old* line names. The observer sits at `r • z`
(real displacement); new names read the array through the inverse line permutation.
Only the base moves geometrically. The spectator and compact encoding of `z` are passive.
-/

noncomputable section
open MeasureTheory Filter Set TopologicalSpace E101MacroReroot1
open Erdos101.Ordinary29 (NameMove Layout OrdinaryModel)
open E101RosterSelect1 (Mark read)
open E101MacroRow1 (AffineIn)
open scoped ENNReal Topology

namespace E101OrdinaryMacro1

/-- Countable Borel evaluation, with a jointly varying data array and index. -/
theorem measurable_atName {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → ℕ → Y} (hf : ∀ i, Measurable (f · i)) {j : X → ℕ} (hj : Measurable j) :
    Measurable fun x => f x (j x) :=
  (measurable_from_prod_countable_left (f := fun p : X × ℕ => f p.1 p.2) hf).comp
    (measurable_id.prodMk hj)

section Names
variable {Γ Ω : Type*} [AddGroup Γ] [MeasurableSpace Γ] [MeasurableSpace Ω] [AddAction Γ Ω]
  {L : Ω → Set ℕ} (N : NameMove (Γ := Γ) L)

/-- The inverse-name fiber over `j` is the forward-name test `perm j = i`.
No Borel structure on a permutation group or exceptional set of shifts is needed. -/
theorem measurable_inverseName (i : ℕ) :
    Measurable fun p : Γ × Ω => (N.perm p.1 p.2).symm i := by
  apply measurable_to_countable'
  intro j
  change MeasurableSet {p : Γ × Ω | (N.perm p.1 p.2).symm i = j}
  simp only [Equiv.symm_apply_eq]
  exact measurableSet_eq_fun measurable_const (N.joint j)

/-- Push an old-indexed mark to the new chart, including all padded coordinates. -/
def reindex {D : ℝ} (g : Γ) (x : Ω) (w : Mark ℕ D) : Mark ℕ D :=
  fun i => w ((N.perm g x).symm i)

theorem measurable_reindex {D : ℝ} :
    Measurable fun p : Γ × Ω × Mark ℕ D => reindex N p.1 p.2.1 p.2.2 := by
  apply measurable_pi_lambda
  intro i
  exact measurable_atName (fun j => (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
    ((measurable_inverseName N i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

theorem continuous_reindex {D : ℝ} (g : Γ) (x : Ω) : Continuous (reindex (D := D) N g x) :=
  continuous_pi fun _ => continuous_apply _

@[simp] theorem reindex_forward {D : ℝ} (g : Γ) (x : Ω) (w : Mark ℕ D) (i : ℕ) :
    reindex N g x w (N.perm g x i) = w i := by simp [reindex]

theorem reindex_zero {D : ℝ} (x : Ω) (w : Mark ℕ D) : reindex N 0 x w = w := by
  funext i
  exact congrArg w ((N.perm 0 x).symm_apply_eq.mpr (N.zero x i).symm)

theorem reindex_add {D : ℝ} (g h : Γ) (x : Ω) (w : Mark ℕ D) :
    reindex N (g+h) x w = reindex N g (h +ᵥ x) (reindex N h x w) := by
  funext i
  obtain ⟨j,rfl⟩ := (N.perm (g+h) x).surjective i
  rw [reindex_forward, N.add, reindex_forward, reindex_forward]

end Names

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Plane Ω]

section Ordinary
variable [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
  (O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω))

/-- The skew action for the full real-plane ordinary model, not its lattice restriction. -/
def skew (D : ℝ) : Skew Ω (Mark ℕ D) where
  t := (· +ᵥ ·)
  a := reindex O.lineMove
  measurable_t := O.joint
  measurable_a := measurable_reindex O.lineMove
  continuous_a := continuous_reindex O.lineMove
  t_zero := zero_vadd _
  t_add := add_vadd
  a_zero := reindex_zero O.lineMove
  a_add := reindex_add O.lineMove

end Ordinary

/-- The actual data read at slot `i` of the named event `e`. `read` refers to the
extra velocity pair, **not** to the unit-interval key `Layout.u`. -/
def slope (L : Layout Ω) (e : ℕ) (i : Fin 4) (x : Ω) := L.m x (L.edge x e i)

def pair (L : Layout Ω) {D : ℝ} (x : Ω) (w : Mark ℕ D) (e : ℕ) (i : Fin 4) :=
  read w (L.edge x e i)

def rowAt (L : Layout Ω) {D : ℝ} (x : Ω) (e : ℕ) (t : ℝ) (w : Mark ℕ D) : Prop :=
  AffineIn (fun i => slope L e i x) (fun i => t * (pair L x w e i).1 + (pair L x w e i).2)

/-- The only exact-row premise: test the four original names, positions and intercepts,
before moving the observer. Bad names may depend on the whole original sample. -/
def SourceRows (L : Layout Ω) {D : ℝ} (x : Ω) (r A : ℝ) (B : Finset ℕ) (w : Mark ℕ D) : Prop :=
  ∀ e ∈ L.event x, |(L.pos x e).1| ≤ A*r →
    (∀ i, |L.b x (L.edge x e i)| ≤ r ∧ L.edge x e i ∉ B) →
    rowAt L x e ((L.pos x e).1/r) w

omit [AddAction Plane Ω] in
theorem sourceRows_zero (L : Layout Ω) (x : Ω) (r A : ℝ) (B : Finset ℕ) {D : ℝ} (hD : 0 ≤ D) :
    SourceRows L x r A B (E101RosterSelect1.zeroMark ℕ hD) := by
  intro e _ _ _
  exact ⟨0,0,fun i => by simp [pair, E101RosterSelect1.read, E101RosterSelect1.zeroMark]⟩

section Geometry
variable [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
  (O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω))

/-- Nonnegative slope bound comes from the ordinary model (the positive cell has a line). -/
theorem slopeBound_nonneg : 0 ≤ O.M := by
  by_contra! hn
  have h (x : Ω) : O.layout.cell x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hb := O.bound x _ (O.layout.live x e (O.layout.mem_cell.mp he).1 0)
    exact hn.not_ge ((abs_nonneg _).trans hb)
  simpa only [h, Finset.card_empty, Nat.cast_zero, integral_zero, lt_self_iff_false] using O.positive_cell

theorem slope_ne (x : Ω) (e : ℕ) (he : e ∈ O.layout.event x) :
    slope O.layout e 1 x ≠ slope O.layout e 0 x := by
  have hg := O.gap x _ (O.layout.live x e he 0) _ (O.layout.live x e he 1)
    (by simpa only [O.types x e he] using (show (0 : Fin 4) < 1 by decide))
  exact ne_of_gt (sub_pos.mp (O.gap_pos.trans_le hg))

/-- The *same* scalar clock and row in either indexing chart. -/
theorem rowAt_forward {D : ℝ} (g : Plane) (x : Ω) (w : Mark ℕ D) (e : ℕ)
    (he : e ∈ O.layout.event x) (t : ℝ) :
    rowAt O.layout (g +ᵥ x) (O.eventMove.perm g x e) t (reindex O.lineMove g x w) ↔
      rowAt O.layout x e t w := by
  have hm (i : Fin 4) := O.m_cov g x _ (O.layout.live x e he i)
  simp only [rowAt, slope, pair, E101RosterSelect1.read, O.edge_cov g x e he, reindex_forward, hm]

/-- Finite microscopic geometry used by the strip transfer. The witness `q` lives in the
source chart. `J` bounds the two components of `q-r•z`, *not* `q`. The extra inequality
`J + r*|z.1| ≤ A*r` is what allows the time-gated source row to be used. -/
theorem recover_row {D : ℝ} {x : Ω} {w : Mark ℕ D} {r A : ℝ} {B : Finset ℕ}
    (hr : 0 < r) (hs : SourceRows O.layout x r A B w) (z : Plane) (J e : ℕ)
    (hbox : e ∈ O.layout.box ((r • z) +ᵥ x) J) (ht : (J : ℝ) + r*|z.1| ≤ A*r) :
    ∃ (old : Fin 4 → ℕ) (q : Plane),
      |q.1-r*z.1| ≤ J ∧ |q.2-r*z.2| ≤ J ∧
      (∀ i, q.2 = O.layout.m x (old i)*q.1 + O.layout.b x (old i)) ∧
      (∀ i, |O.layout.m x (old i)| ≤ O.M) ∧
      ((∀ i, |O.layout.b x (old i)| ≤ r ∧ old i ∉ B) →
        rowAt O.layout ((r • z) +ᵥ x) e (q.1/r) (reindex O.lineMove (r • z) x w)) := by
  let g := r • z
  let e₀ := (O.eventMove.perm g x).symm e
  have heq : O.eventMove.perm g x e₀ = e := Equiv.apply_symm_apply ..
  obtain ⟨he,hx,hy⟩ := O.layout.mem_box.mp hbox
  have he₀ := (O.eventMove.live g x e₀).mp (heq.symm ▸ he)
  let q := O.layout.pos x e₀
  have hpos : O.layout.pos (g +ᵥ x) e = q - g := heq ▸ O.pos_cov g x e₀ he₀
  rw [hpos] at hx hy
  change |q.1 - r*z.1| ≤ J at hx
  change |q.2 - r*z.2| ≤ J at hy
  have htime : |q.1| ≤ A*r := calc
    _ = |(q.1 - r*z.1) + r*z.1| := by rw [sub_add_cancel]
    _ ≤ |q.1 - r*z.1| + |r*z.1| := abs_add_le ..
    _ ≤ J + r*|z.1| := by rw [abs_mul, abs_of_pos hr]; exact add_le_add_left hx _
    _ ≤ _ := ht
  refine ⟨O.layout.edge x e₀,q,hx,hy,fun i => (O.meet x e₀ he₀ i).symm,
    fun i => O.bound x _ (O.layout.live x e₀ he₀ i),fun good => ?_⟩
  exact heq ▸ (rowAt_forward O g x w e₀ he₀ _).mpr (hs e₀ he₀ htime good)

end Geometry

/-- The planar site law has bounded Lebesgue density even when the window is not a square. -/
theorem siteLaw_le_volume (W : Window) :
    (W.siteLaw : Measure Plane) ≤ ENNReal.ofReal ((volume W.domain)⁻¹).toReal • volume := by
  rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr W.pos.ne')]
  intro s
  change (volume W.domain)⁻¹ * (volume.restrict W.domain) s ≤ (volume W.domain)⁻¹ * volume s
  exact mul_le_mul_right (Measure.restrict_le_self (s := W.domain) (μ := volume) s) _

/-- Duplicate the passive site into the fixed marginal used for stable row tests. Its joint
law with the ordinary base is *exactly* constant. Thus a test's measurable visibility gate
can use the distance to the time cutoff; no uniform margin on the whole window is needed. -/
def withSite (W : Window) {X H K : Type*} (z : State W X H K) : (X × W.Site) × H × W.Site × K :=
  (baseSite W z, z.2)

section Limits
variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
  {P : ProbabilityMeasure Ω} (O : OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω))
  {H : Type*} [MeasurableSpace H] [TopologicalSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H]
  {D : ℝ} (W : Window) (S : ℕ → Source Ω H (Mark ℕ D)) {R δ : ℕ → ℝ} {A : ℝ}

/-- Stable transfer for the genuine record laws. In aperture `J` we require both local
coordinates bounded by `J` and `|X|+1/(J+1) ≤ A`. This exhausts **every** actual finite
site for `|X|<A`, including windows approaching the time boundary. -/
theorem rows_of_tendsto
    (hdom : ∀ z ∈ W.domain, |z.2| + O.M*|z.1| < 1 ∧ |z.1| < A)
    (hR : ∀ n, 0 < R n) (hLarge : Tendsto R atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (B : ℕ → Ω → Finset ℕ) (hB : ∀ n, Measurable (B n))
    (hc : ∀ n, ∀ᵐ x ∂(P : Measure Ω), ((B n x).card : ℝ) ≤ δ n*R n)
    (hs : ∀ n, ∀ᵐ x ∂(P : Measure Ω), SourceRows O.layout x (R n) A (B n x) ((S n).w x))
    {μ : ProbabilityMeasure (State W Ω H (Mark ℕ D))}
    (hp : Tendsto (fun n => law W (skew O D) P (S n) (R n)) atTop (𝓝 μ)) :
    ∀ᵐ z ∂(μ : Measure (State W Ω H (Mark ℕ D))), ∀ e ∈ O.layout.event z.1,
      rowAt O.layout z.1 e (W.decode z.2.2.1).1 z.2.2.2 := by
  let K := H × W.Site × Mark ℕ D
  let : TopologicalSpace (ProbabilityMeasure ((Ω × W.Site) × K)) := ProbabilityMeasure.instTopologicalSpace
  let lift : State W Ω H (Mark ℕ D) → (Ω × W.Site) × K := withSite W
  have hl : Continuous lift := (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk continuous_snd
  let p n := law W (skew O D) P (S n) (R n)
  let p' n := (p n).map hl.measurable.aemeasurable
  let μ' := μ.map hl.measurable.aemeasurable
  have hp' : Tendsto p' atTop (𝓝 μ') := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp hl
  have hP' n : (p' n).map measurable_fst.aemeasurable = P.prod W.compactSiteLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.fst (Measure.map lift (p n : Measure _)) = _
    rw [Measure.map_map measurable_fst hl.measurable]
    exact congrArg ProbabilityMeasure.toMeasure (law_baseSite W (skew O D) P (S n) O.preserving (R n))
  let root n := lift ∘ record W (skew O D) (S n) (R n)
  have hroot n : MeasurePreserving (root n) ((P : Measure Ω).prod W.siteLaw) (p' n : Measure _) :=
    (show MeasurePreserving lift (p n : Measure _) (p' n : Measure _) from ⟨hl.measurable,rfl⟩).comp
      ⟨measurable_record ..,rfl⟩
  let vis (J e : ℕ) := {x : Ω × W.Site | e ∈ O.layout.box x.1 J ∧ |(W.decode x.2).1| + 1/(J+1 : ℝ) ≤ A}
  have hvis J e : MeasurableSet (vis J e) :=
    (measurable_fst (measurableSet_setOfPred.mpr (measurable_finset_iff.mp (O.layout.measurable_box J) e))).inter
      (measurableSet_le (((W.continuous_decode.measurable.comp measurable_snd).fst.abs).add measurable_const) measurable_const)
  let m (e i) (x : Ω × W.Site) := slope O.layout e i x.1
  let v (e i) (z : (Ω × W.Site) × K) := pair O.layout z.1.1 z.2.2.2 e i
  have mm e i : Measurable (m e i) := (measurable_atName O.layout.hm (O.layout.hedge e i)).comp measurable_fst
  have mv e i : Measurable (v e i) :=
    measurable_atName (fun j => (E101RosterSelect1.continuous_read j).measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))) ((O.layout.hedge e i).comp (measurable_fst.comp measurable_fst))
  have cv e i (x : Ω × W.Site) : Continuous (fun k : K => v e i (x,k)) :=
    (E101RosterSelect1.continuous_read (D := D) (O.layout.edge x.1 e i)).comp (continuous_snd.comp continuous_snd)
  let T (k : K) := (W.decode k.2.1).1
  have cT : Continuous T := (W.continuous_decode.comp (continuous_fst.comp continuous_snd)).fst
  have source_site := (Measure.quasiMeasurePreserving_snd (μ := (P : Measure Ω))).ae W.ae_mem_domain
  have hnδ n : 0 ≤ δ n := by
    obtain ⟨x,hx⟩ := (hc n).exists
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hx) (hR n)
  have hall : ∀ᵐ z ∂(μ' : Measure ((Ω × W.Site) × K)), ∀ (J e : ℕ), z.1 ∈ vis J e →
      rowAt O.layout z.1.1 e (T z.2) z.2.2.2 := by
    refine E101MacroRow1.ae_affine_of_strip_rows (m := m) (u := fun e i z => (v e i z).1)
      (v := fun e i z => (v e i z).2) (T := T) hp' hP' (fun e i => (mv e i).snd)
      (fun e i => (mv e i).fst) mm cT (fun e i x => (cv e i x).snd) (fun e i x => (cv e i x).fst)
      vis hvis (fun J e x h i => O.bound _ _ (O.layout.live _ _ (O.layout.mem_box.mp h.1).1 i))
      (fun e i z => (E101RosterSelect1.read_bounded z.2.2.2 _).1)
      (fun J e x h => slope_ne O _ _ (O.layout.mem_box.mp h.1).1) (P : Measure Ω) W.siteLaw
      (siteLaw_le_volume W) ENNReal.toReal_nonneg W.radius.2 (slopeBound_nonneg O)
      (W.ae_mem_domain.mono fun z hz => ⟨(hdom z hz).1,(W.enclosed hz).1⟩) hR hLarge hnδ hδ
      root hroot (fun _ => source_site.mono fun y hy => congrArg Prod.fst (W.decode_encode_of_mem hy))
      O.layout.m O.layout.b B O.layout.hm O.layout.hb
      (fun n i => measurableSet_setOfPred.mpr (measurable_finset_iff.mp (hB n) i)) hc
      Nat.cast Nat.cast_nonneg ?_
    intro J e
    filter_upwards [hLarge.eventually_ge_atTop ((J : ℝ)*(J+1))] with n hn
    filter_upwards [source_site, (Measure.quasiMeasurePreserving_fst (ν := (W.siteLaw : Measure Plane))).ae (hs n)] with y hy hrow
    dsimp only
    intro hvis'
    have htime := hvis'.2
    change |(W.decode (W.encode y.2)).1| + 1/(J+1 : ℝ) ≤ A at htime
    rw [W.decode_encode_of_mem hy] at htime
    have hJ : (J : ℝ) ≤ R n * (1/(J+1 : ℝ)) := by
      rw [mul_one_div]; exact (le_div_iff₀ (by positivity)).mpr hn
    apply recover_row O (hR n) hrow y.2 J e hvis'.1
    have ht := mul_le_mul_of_nonneg_left htime (hR n).le
    linarith only [hJ,ht]
  have hμl : MeasurePreserving lift (μ : Measure _) (μ' : Measure _) := ⟨hl.measurable,rfl⟩
  have hμsite := measurePreserving_readSite W (limit_passive W (skew O D) P S R hp)
  filter_upwards [hμl.quasiMeasurePreserving.ae hall, hμsite.quasiMeasurePreserving.ae W.ae_mem_domain] with z hz hd
  intro e he
  obtain ⟨j,hj⟩ := exists_nat_ge (max |(O.layout.pos z.1 e).1| |(O.layout.pos z.1 e).2|)
  have ht := (hdom _ hd).2
  obtain ⟨J,hjJ,hJ⟩ := ((eventually_ge_atTop j).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.mpr ht))).exists
  have hxy := hj.trans (Nat.cast_le.mpr hjJ)
  exact hz J e ⟨O.layout.mem_box.mpr ⟨he,(le_max_left ..).trans hxy,(le_max_right ..).trans hxy⟩, by
    change |(W.decode z.2.2.1).1| + 1/(J+1 : ℝ) ≤ A; linarith only [hJ]⟩

/-- All conclusions concern the **same** subsequence and the **same** probability.
The base has exactly `P`, not just an absolutely continuous marginal. The extension
need not be ergodic, even when `P` is: the site is an invariant observable. -/
structure IsRowLimit (R : ℕ → ℝ) (φ : ℕ → ℕ) (μ : ProbabilityMeasure (State W Ω H (Mark ℕ D))) : Prop where
  strict : StrictMono φ
  weak : Tendsto (fun n => law W (skew O D) P (S (φ n)) (R (φ n))) atTop (𝓝 μ)
  base : μ.map measurable_fst.aemeasurable = P
  stationary : ∀ g : Plane, MeasurePreserving (move W (skew O D) (H := H) g) (μ : Measure _) (μ : Measure _)
  baseSiteLaw : μ.map (measurable_baseSite W).aemeasurable = P.prod W.compactSiteLaw
  passiveLaw : μ.map (measurable_passive W).aemeasurable =
    (μ.map (measurable_fst.comp measurable_snd).aemeasurable).prod W.compactSiteLaw
  rows : ∀ᵐ z ∂(μ : Measure (State W Ω H (Mark ℕ D))), ∀ e ∈ O.layout.event z.1,
    rowAt O.layout z.1 e (W.decode z.2.2.1).1 z.2.2.2

/-- Producer: only finite, pre-motion, time- and intercept-gated rows are supplied.
The exceptional roster may be empty; there is no positive lower bound on `δ n`. The
passive data `S.h` can record a success flag or empirical laws from the same sample. -/
theorem exists_row_limit
    (hdom : ∀ z ∈ W.domain, |z.2| + O.M*|z.1| < 1 ∧ |z.1| < A)
    (hR : ∀ n, 0 < R n) (hLarge : Tendsto R atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (B : ℕ → Ω → Finset ℕ) (hB : ∀ n, Measurable (B n))
    (hc : ∀ n, ∀ᵐ x ∂(P : Measure Ω), ((B n x).card : ℝ) ≤ δ n*R n)
    (hs : ∀ n, ∀ᵐ x ∂(P : Measure Ω), SourceRows O.layout x (R n) A (B n x) ((S n).w x)) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (State W Ω H (Mark ℕ D))), IsRowLimit O W S R φ μ := by
  obtain ⟨φ, μ, hφ, hp, hb, hi, hpass⟩ := exists_invariant_limit W (skew O D) P S hLarge O.preserving
  exact ⟨φ, μ, hφ, hp, hb, hi, limit_baseSite W (skew O D) P (S ∘ φ) (R ∘ φ) O.preserving hp, hpass,
    rows_of_tendsto O W (S ∘ φ) hdom (fun n => hR (φ n)) (hLarge.comp hφ.tendsto_atTop)
      (hδ.comp hφ.tendsto_atTop) (B ∘ φ) (fun n => hB (φ n)) (fun n => hc (φ n)) (fun n => hs (φ n)) hp⟩

variable {O W S} {φ : ℕ → ℕ} {μ : ProbabilityMeasure (State W Ω H (Mark ℕ D))}

/-- Exact law on planar sets via the preimage under the site decoder. -/
theorem IsRowLimit.readSite (h : IsRowLimit O W S R φ μ) :
    MeasurePreserving (fun z : State W Ω H (Mark ℕ D) => W.decode z.2.2.1) (μ : Measure _) W.siteLaw :=
  measurePreserving_readSite W h.passiveLaw

theorem IsRowLimit.ae_domain (h : IsRowLimit O W S R φ μ) :
    ∀ᵐ z ∂(μ : Measure (State W Ω H (Mark ℕ D))), W.decode z.2.2.1 ∈ W.domain :=
  h.readSite.quasiMeasurePreserving.ae W.ae_mem_domain

/-- No assumption of lattice ergodicity or ergodicity on marked states. Ergodicity
of the original real-plane factor is preserved exactly (in either direction). -/
theorem IsRowLimit.ergodic_base_iff (h : IsRowLimit O W S R φ μ) :
    ErgodicVAdd Plane Ω (Measure.map Prod.fst (μ : Measure (State W Ω H (Mark ℕ D)))) ↔ ErgodicVAdd Plane Ω (P : Measure Ω) := by
  rw [show Measure.map Prod.fst (μ : Measure (State W Ω H (Mark ℕ D))) = (P : Measure Ω) from congrArg ProbabilityMeasure.toMeasure h.base]

end Limits
end E101OrdinaryMacro1
