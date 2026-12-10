import Submission.CompleteNames24
import Submission.SuspensionRoster24
import Submission.SuspensionKernel24
import Submission.Scratch.DustGlue21

/-!
# Proper-flat dust in a suspended lattice quotient chart

`L` names the physical lattice lines (with a partially defined parent law).
`Chart` supplies their coefficients, clipped finite rosters and projected
columns in a *fixed* `K^d`. A genuine line may project to zero. Completing the
names does not change the count of nonzero projected columns.
-/
noncomputable section
namespace E101DustAdapter24
open Set Function Filter MeasureTheory E101Susp24 E101QuotChart24 Matrix.ProjGenLinGroup
open scoped MatrixGroups E101Minimal24 Topology

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Transport of representatives, allowing a nonzero target rescaling. No
measurable GL lift or choice of scalar is needed, even for zero columns. -/
def RayMap (g : PGL(ι,K)) (u v : ι → K) : Prop :=
  ∃ A : GL ι K, mk A = g ∧ ∃ a : K, a ≠ 0 ∧ v = a • (A • u)

/-- The `≃o` required by `E101Flat.Roster.trans`, for the very same action
on submodules as in `E101Minimal24.testStep`. -/
def flatIso (g : PGL(ι,K)) : Submodule K (ι → K) ≃o Submodule K (ι → K) :=
  Submodule.orderIsoMapComap (linIso (mk_surjective g).choose)

@[simp] theorem flatIso_apply (g : PGL(ι,K)) (W : Submodule K (ι → K)) : flatIso g W = g • W :=
  congrArg (fun c : PGL(ι,K) => c • W) (mk_surjective g).choose_spec

theorem RayMap.mem_iff {g : PGL(ι,K)} {u v : ι → K} (h : RayMap g u v) (W : Submodule K (ι → K)) :
    v ∈ g • W ↔ u ∈ W := by
  obtain ⟨A,rfl,hr⟩ := h
  exact E101Flat.Glue.mem_transport_of_ray (linIso A) hr W

/-- In particular the `RayMap` input for a fixed quotient follows from the
ambient ray identity by applying the actual quotient map, including its kernel. -/
theorem RayMap.project {g : PGL(ι,K)} {u v : ι → K} (h : RayMap g u v) {d : ℕ} (W : Flat K ι d) :
    RayMap (pChange g W) (proj W u) (proj (g • W) v) := by
  obtain ⟨A,rfl,a,ha,rfl⟩ := h
  exact ⟨change A W, (pChange_mk _ _).symm, a, ha, by rw [map_smul, change_apply]⟩

variable {X : Type*} [MeasurableSpace X] (L : E101Names24.Source X) {d : ℕ}
local notation "V" => Fin d → K
local notation "F" => Submodule K (Fin d → K)

/-- All inputs live on the original lattice chart. `clip` counts physical
active names *before* dropping zero quotient columns; no bounds on the
slopes of unused raw slots, no laws for their intercepts, and no topology on
ray representatives are required. The cocycle acts from old to new while
`L.parent` acts from new to old. -/
structure Chart (L : E101Names24.Source X) (K : Type*) [Field K] (d : ℕ) where
  C : Site → X → PGL(d,K)
  hC : ∀ n, Measurable (C n)
  cocycle : ∀ n h x, C (n+h) x = C n (L.T h x) * C h x
  q : X → ℕ → Fin d → K
  hq : ∀ i (W : Submodule K (Fin d → K)), MeasurableSet {x | q x i ∈ W}
  move : ∀ n x i, L.A (L.T n x) i → RayMap (C n x) (q x (L.parent n x i)) (q (L.T n x) i)
  m : X → ℕ → ℝ
  b : X → ℕ → ℝ
  hm : ∀ i, Measurable (m · i)
  hb : ∀ i, Measurable (b · i)
  slope_shift : ∀ n x i, L.A (L.T n x) i → m (L.T n x) i = m x (L.parent n x i)
  intercept_shift : ∀ n x i, L.A (L.T n x) i →
    b (L.T n x) i = b x (L.parent n x i) + m x (L.parent n x i) * n.1 - n.2
  B : ℝ
  Bnonneg : 0 ≤ B
  bound : ∀ x i, L.A x i → |m x i| ≤ B
  clip : ℝ → X → Finset ℕ
  hclip : ∀ R, Measurable (clip R)
  mem_clip : ∀ R x i, i ∈ clip R x ↔ L.A x i ∧ |b x i| ≤ R

/-- Uniform residual phase, independent of the lattice observation. -/
def susLaw (μ : Measure X) [IsProbabilityMeasure μ] : ProbabilityMeasure (Phase × X) :=
  ⟨phase.prod μ, inferInstance⟩

namespace Chart
variable {L} (D : Chart L K d)

/-- Completed data on the lattice, without any phase displacement yet. -/
abbrev col := E101Names24.ray L D.q
abbrev slope := E101Names24.slope L D.m
abbrev intercept := E101Names24.intercept L D.b
abbrev old (R : ℝ) := E101Names24.ids D.q (D.clip R)

theorem measurableSet_col (i : ℕ) (W : F) : MeasurableSet {x | D.col x i ∈ W} := by
  have ht := E101Names24.values_measurable L (fun j => measurableSet_setOfPred.mp (D.hq j W)) (fun _ => True) i
  apply measurableSet_setOfPred.mpr
  convert ht using 1
  funext x
  dsimp only [col,E101Names24.ray,E101Names24.values]
  cases E101Names24.decode L x i with
  | inl _ => rfl
  | inr _ => exact propext (iff_true_intro W.zero_mem)

theorem measurable_old (R : ℝ) : Measurable (D.old R) :=
  E101Names24.measurable_ids (q := D.q) (fun i =>
    (show MeasurableSet {x : X | D.q x i = 0} by simpa only [Submodule.mem_bot] using D.hq i ⊥).compl) (D.hclip R)

theorem mem_old (R : ℝ) (x : X) (i : ℕ) : i ∈ D.old R x ↔ D.col x i ≠ 0 ∧ |D.intercept x i| ≤ R :=
  E101Names24.mem_ids L (D.mem_clip R) x i

theorem slope_bound (x : X) (i : ℕ) : |D.slope x i| ≤ D.B :=
  E101Names24.slope_bound L D.m D.Bnonneg D.bound x i

theorem measurable_slope (i : ℕ) : Measurable (D.slope · i) := E101Names24.values_measurable L D.hm _ i
theorem measurable_intercept (i : ℕ) : Measurable (D.intercept · i) := E101Names24.values_measurable L D.hb _ i

/-- The literal strict full-plane roster: the phase changes intercepts, NOT
columns. A jump carries both the projectivity and the actual completed name
permutation. Every name, including every inserted dummy, satisfies `intercept`. -/
def roster : E101Flat.Roster (Phase × X) K V where
  base := step L.T
  idx := lifted (E101Names24.idx L)
  hbase := step_measurable L.hT
  hidx i := lifted_measurable (fun n => E101Names24.idx_measurable L n i)
  base_add := step_add L.Tadd
  idx_add g t x i := by
    dsimp only [lifted,step]
    rw [E101Names24.idx_add, jump_add]
  q := E101SuspRoster24.static D.col
  hq i W := measurable_snd (D.measurableSet_col i W)
  trans t z := flatIso (lifted D.C t z)
  cov t z i W := by
    rw [flatIso_apply]
    exact E101Names24.ray_cov L D.q (fun U v => v ∈ U) (fun U => U.zero_mem)
      (fun n x U => D.C n x • U) (fun n x j hj U => (D.move n x j hj).mem_iff U) _ _ i W
  m := E101SuspRoster24.static D.slope
  b := E101SuspRoster24.intercept D.slope D.intercept
  intercept := E101SuspRoster24.intercept_cov (T := L.T) (idx := fun n x i => E101Names24.idx L n x i)
    (m := D.slope) (b := D.intercept) (E101Names24.transported L D.m 0 D.slope_shift)
    (E101Names24.intercept_cov L D.m D.b D.intercept_shift)
  M := D.B
  Mnonneg := D.Bnonneg
  mbound z i _ := D.slope_bound z.2 i
  ids := E101SuspRoster24.ids D.slope D.intercept D.B D.old
  hids := E101SuspRoster24.ids_measurable D.measurable_slope D.measurable_intercept D.measurable_old
  mem_ids := E101SuspRoster24.mem_ids D.slope_bound D.mem_old

@[simp] theorem roster_trans (t : Plane) (z : Phase × X) (W : F) : D.roster.trans t z W = lifted D.C t z • W :=
  flatIso_apply _ _

theorem roster_trans_add (g t : Plane) (z : Phase × X) (W : F) :
    D.roster.trans g (D.roster.base t z) (D.roster.trans t z W) = D.roster.trans (g+t) z W := by
  simp only [roster_trans, ← mul_smul]
  exact congrArg (fun a : PGL(d,K) => a • W) (E101SuspRoster24.lifted_comp (· * ·) (fun n h x => (D.cocycle n h x).symm) g t z)

theorem measurable_trans [Countable K] (t : Plane) (W : F) : Measurable (fun z => D.roster.trans t z W) := by
  simp only [roster_trans]
  exact (measurable_of_countable (fun a : PGL(d,K) => a • W)).comp (lifted_measurable D.hC).of_uncurry_left

/-- The *one* integrable raw envelope needed by `Glue.tendsto_badSites`: the
phase can increase the requisite radius by at most `B+1`. -/
theorem integrable_unit {μ : Measure X} [SFinite μ]
    (h : Integrable (fun x => ((D.clip (1+(D.B+1)) x).card : ℝ)) μ) :
    Integrable (fun z => ((D.roster.ids 1 z).card : ℝ)) (phase.prod μ) := by
  apply E101SuspRoster24.integrable_count D.measurable_slope D.measurable_intercept D.measurable_old 1
  apply h.mono' (((measurable_of_countable (fun s : Finset ℕ => (s.card : ℝ))).comp (D.measurable_old _)).aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    change ‖((D.old _ x).card : ℝ)‖ ≤ ((D.clip _ x).card : ℝ)
    rw [Real.norm_natCast]
    exact_mod_cast E101Names24.card_ids_le D.q (D.clip _) x

/-- The lattice dynamics on a potential extra flat (not the original kernel). -/
def latticeStep (n : Site) (z : X × F) : X × F := (L.T n z.1, D.C n z.1 • z.2)

theorem measurable_latticeStep [Countable K] (n : Site) : Measurable (D.latticeStep n) :=
  ((L.hT n).comp measurable_fst).prodMk <|
    (measurable_of_countable (fun z : PGL(d,K) × F => z.1 • z.2)).comp (((D.hC n).comp measurable_fst).prodMk measurable_snd)

/-- An extension-minimal fixed quotient on the lattice. This is a statement
about *all* stationary joint laws with the given marginal, not just sections. -/
def TrivialFlats (μ : Measure X) : Prop :=
  ∀ (ξ : Measure (X × F)) [IsProbabilityMeasure ξ], ξ.map Prod.fst = μ →
    (∀ n, MeasurePreserving (D.latticeStep n) ξ ξ) → ∀ᵐ z ∂ξ, z.2 = ⊥ ∨ z.2 = ⊤

/-- Apply the actual maximal-kernel theorem to this fixed chart. `loc` can be
identity on the selected quotient law, or the factor map from a strict core
or a further lattice presentation. Only the factor identifications may be
a.e.; the line and name identities in `roster` remain pointwise. -/
theorem trivialFlats_of_minimal [Countable K] {Y : Type*} [MeasurableSpace Y]
    {T : Site → Y → Y} {A : Site → Y → PGL(ι,K)} {μ₀ : Measure Y} {μ : Measure X}
    (hN : E101Kernel24.NoFlat T A μ₀ d) (hT : ∀ n, Measurable (T n)) (hA : ∀ n, Measurable (A n))
    (loc : X → Y × Flat K ι d) (hl : Measurable loc) (hm : μ.map (Prod.fst ∘ loc) = μ₀)
    (hbase : ∀ n, loc ∘ L.T n =ᵐ[μ] E101Minimal24.qStep T A d n ∘ loc)
    (hC : ∀ n, D.C n =ᵐ[μ] E101Minimal24.quotientChange A n ∘ loc) : D.TrivialFlats μ := by
  intro ξ _ hξ hs
  have hp : MeasurePreserving Prod.fst ξ μ := ⟨measurable_fst,hξ⟩
  apply E101Kernel24.extension_flat (loc := loc ∘ Prod.fst) hN hT hA hs (hl.comp measurable_fst) _ _ measurable_snd
  · intro n
    filter_upwards [hp.quasiMeasurePreserving.ae (hC n)] with z hz
    exact congrArg (fun a : PGL(d,K) => a • z.2) hz
  · change ξ.map ((Prod.fst ∘ loc) ∘ Prod.fst) = μ₀
    rw [← Measure.map_map (measurable_fst.comp hl) measurable_fst, hξ, hm]
  · exact fun n => hp.quasiMeasurePreserving.ae (hbase n)

/-- Forget the phase of an alleged obstruction, using invariance at embedded
integer times. This keeps the exact lattice marginal even for a nonergodic
base and for a flat law correlated with phase. Never evaluate a law at phase 0. -/
theorem noStationaryFlat [Countable K] {μ : Measure X} [IsProbabilityMeasure μ] (hd : D.TrivialFlats μ) :
    E101Flat.Glue.NoStationaryFlat D.roster (susLaw μ) := by
  intro ν hν hact hpr
  let π (z : (Phase × X) × F) : X × F := (z.1.2,z.2)
  have hm : Measurable π := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  let ξ := (ν : Measure ((Phase × X) × F)).map π
  have hπ : MeasurePreserving π (ν : Measure ((Phase × X) × F)) ξ := ⟨hm,rfl⟩
  have : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hνp : MeasurePreserving Prod.fst (ν : Measure ((Phase × X) × F)) (phase.prod μ) :=
    ⟨measurable_fst,congrArg ProbabilityMeasure.toMeasure hν⟩
  have hξ : ξ.map Prod.fst = μ := (Measure.map_map measurable_fst hm).trans ((measurePreserving_snd (μ := phase)).comp hνp).map_eq
  have hs (n : Site) : MeasurePreserving (D.latticeStep n) ξ ξ := by
    apply hπ.of_semiconj (hact (emb n)) _ (D.measurable_latticeStep n)
    intro z
    change ((step L.T (emb n) z.1).2, D.roster.trans (emb n) z.1 z.2) = (L.T n z.1.2, D.C n z.1.2 • z.2)
    simp only [step_emb, roster_trans, lifted_emb]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hπ.quasiMeasurePreserving.ae (hd ξ hξ hs),hpr] with z hz htop
  exact fun h => h (hz.resolve_right htop)

/-- Actual original (pre-completion) IDs in a quotient flat, discarding
zero projected vectors but retaining line multiplicities. -/
def inFlat (R : ℝ) (x : X) (W : F) : Finset ℕ := by
  classical exact (D.clip R x).filter (fun i => D.q x i ≠ 0 ∧ D.q x i ∈ W)

theorem copy_inFlat (R : ℝ) (x : X) (W : F) :
    E101Names24.copy (D.inFlat R x W) = E101Flat.Glue.idsIn (D.old R x) (D.col x) W := by
  classical
  ext i
  simp only [E101Flat.Glue.mem_idsIn, old, E101Names24.ids, E101Names24.mem_copy, inFlat, Finset.mem_filter]
  constructor
  · rintro ⟨j,⟨hj,hq,hW⟩,rfl⟩
    exact ⟨⟨j,⟨hj,hq⟩,rfl⟩, by simpa only [col,E101Names24.ray,E101Names24.values_true L _ _ ((D.mem_clip R x j).mp hj).1] using hW⟩
  · rintro ⟨⟨j,⟨hj,hq⟩,rfl⟩,hW⟩
    exact ⟨j,⟨hj,hq,by simpa only [col,E101Names24.ray,E101Names24.values_true L _ _ ((D.mem_clip R x j).mp hj).1] using hW⟩,rfl⟩

theorem measurable_inFlat (R : ℝ) (W : F) : Measurable (fun x => D.inFlat R x W) := by
  classical
  apply measurable_finset_iff.mpr
  intro i
  apply measurableSet_setOfPred.mp
  simp only [inFlat, Finset.mem_filter]
  have hz : MeasurableSet {x | D.q x i = 0} := by simpa only [Submodule.mem_bot] using D.hq i ⊥
  exact ((D.hclip R) (measurableSet_mem_finset i)).inter (hz.compl.inter (D.hq i W))

/-- `W` is chosen *inside* the event, after seeing the radius and the site. -/
def latticeBad (ε R : ℝ) : Set X := {x | ∃ W : F, W ≠ ⊤ ∧ ε*R ≤ ((D.inFlat R x W).card : ℝ)}

theorem measurableSet_latticeBad [Countable K] (ε R : ℝ) : MeasurableSet (D.latticeBad ε R) := by
  change MeasurableSet {x | ∃ W : F, W ≠ ⊤ ∧ ε*R ≤ ((D.inFlat R x W).card : ℝ)}
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun W => (MeasurableSet.const _).inter ?_
  exact measurableSet_le measurable_const ((measurable_of_countable (fun s : Finset ℕ => (s.card : ℝ))).comp (D.measurable_inFlat R W))

section Dust
variable [Countable K] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable (hd : 0 < d) (hp : ∀ n, MeasurePreserving (L.T n) μ μ)
    (hint : Integrable (fun x => ((D.clip (1+(D.B+1)) x).card : ℝ)) μ) (hmin : D.TrivialFlats μ)
include hd hp hint hmin

/-- Literal application of prover 21's full-plane theorem, not a lattice
Følner substitute. A compatible Polish topology is used only inside the proof. -/
theorem suspended_dust {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun R : ℝ => (phase.prod μ).real (E101Flat.Glue.badSites D.roster ε R)) atTop (𝓝 0) := by
  let := upgradeStandardBorel X
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  exact E101Flat.Glue.tendsto_badSites D.roster (susLaw μ) (step_preserving hp) (D.integrable_unit hint)
    D.measurable_trans (D.noStationaryFlat hmin) hε

/-- For every positive ε, the lattice probability that *some* proper flat
contains εR nonzero genuinely named columns in the original intercept clip
tends to zero, for real radii tending to infinity. -/
theorem lattice_dust {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun R : ℝ => μ.real (D.latticeBad ε R)) atTop (𝓝 0) := by
  classical
  let test (x : X) (U : {W : F // W ≠ ⊤}) (i : ℕ) := D.col x i ∈ U.1
  have sus (δ R : ℝ) : {z : Phase × X | ∃ U, δ*R ≤ (((D.roster.ids R z).filter (test z.2 U)).card : ℝ)} =
      E101Flat.Glue.badSites D.roster δ R := by
    ext z
    exact ⟨fun ⟨U,h⟩ => ⟨U.1,U.2,h⟩, fun ⟨W,hw,h⟩ => ⟨⟨W,hw⟩,h⟩⟩
  have lat (δ R : ℝ) : {x | ∃ U, δ*R ≤ (((D.old R x).filter (test x U)).card : ℝ)} = D.latticeBad δ R := by
    ext x
    have hh (U : {W : F // W ≠ ⊤}) : ((D.old R x).filter (test x U)).card = (D.inFlat R x U.1).card :=
      (congrArg Finset.card (D.copy_inFlat R x U.1)).symm.trans (E101Names24.card_copy _)
    simp only [hh, latticeBad, mem_ofPred_eq, Subtype.exists, exists_prop]
  simp_rw [← lat]
  apply E101SuspRoster24.lattice_dust D.slope_bound D.mem_old test _ _ hε
  · intro δ hδ
    change Tendsto (fun R : ℝ => (phase.prod μ).real {z | ∃ U, δ*R ≤ (((D.roster.ids R z).filter (test z.2 U)).card : ℝ)}) atTop (𝓝 0)
    simp only [sus]
    exact D.suspended_dust hd hp hint hmin hδ
  · intro δ R
    rw [lat]
    exact D.measurableSet_latticeBad δ R

/-- Simultaneous good sites for all proper flats on the unsuspended base. -/
theorem eventually_good_lattice {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∃ G : Set X, MeasurableSet G ∧ μ.real Gᶜ < η ∧
      ∀ x ∈ G, ∀ W : F, W ≠ ⊤ → ((D.inFlat R x W).card : ℝ) < ε*R := by
  filter_upwards [(D.lattice_dust hd hp hint hmin hε).eventually_lt_const hη] with R hR
  exact ⟨(D.latticeBad ε R)ᶜ,(D.measurableSet_latticeBad ε R).compl,by simpa only [compl_compl] using hR,
    fun _ hx W hw => lt_of_not_ge (fun h => hx ⟨W,hw,h⟩)⟩

end Dust

section CanonicalQuotient
variable [Countable K]
open E101Minimal24 E101MaxFlat24

/-- The original partial names lift to a strict `Source` over the actual
codimension-`e` kernel chart. A physical label need not survive projection. -/
def quotientSource (e : ℕ) : E101Names24.Source (X × Flat K (Fin d) e) where
  T := qStep L.T D.C e
  A z := L.A z.1
  parent n z := L.parent n z.1
  hT n := qStep_measurable _ _ _ _ (L.hT n) (D.hC n)
  hA i := measurable_fst (L.hA i)
  hparent n i := (L.hparent n i).comp measurable_fst
  Tzero z := by
    have h := D.cocycle 0 0 z.1
    rw [add_zero,L.Tzero] at h
    exact Prod.ext (L.Tzero _) (by change D.C 0 z.1 • z.2 = z.2; rw [mul_eq_left.mp h.symm,one_smul])
  Tadd g h z := Prod.ext (L.Tadd ..) (by dsimp only [qStep]; rw [D.cocycle, mul_smul])
  prior n z i := L.prior n z.1 i
  pzero z i := L.pzero z.1 i
  padd n h z i := L.padd n h z.1 i

/-- Concrete quotient overlay: the columns are `proj W (q x i)` in `K^e`,
the projectivity is `pChange (C n x) W`, and all physical data and raw counts
are pulled back unchanged. -/
def quotient (e : ℕ) : Chart (D.quotientSource e) K e where
  C := quotientChange D.C
  hC n := quotientChange_measurable _ _ (D.hC n)
  cocycle g h z := by dsimp only [quotientChange, quotientSource, qStep]; rw [D.cocycle, pChange_mul]
  q z i := proj z.2 (D.q z.1 i)
  hq i W := measurableSet_setOfPred.mpr <| measurable_from_prod_countable_left fun U =>
    measurableSet_setOfPred.mp (D.hq i (pre U W))
  move n z i h := (D.move n z.1 i h).project z.2
  m z := D.m z.1
  b z := D.b z.1
  hm i := (D.hm i).comp measurable_fst
  hb i := (D.hb i).comp measurable_fst
  slope_shift n z i := D.slope_shift n z.1 i
  intercept_shift n z i := D.intercept_shift n z.1 i
  B := D.B
  Bnonneg := D.Bnonneg
  bound z i := D.bound z.1 i
  clip R z := D.clip R z.1
  hclip R := (D.hclip R).comp measurable_fst
  mem_clip R z i := D.mem_clip R z.1 i

/-- On the canonical chart the lattice minimality hypothesis is supplied by
f438 with NO additional cocycle identification or flat-law assumption. -/
theorem quotient_trivialFlats {μ : Measure X} {e : ℕ} {η : Measure (X × Flat K (Fin d) e)}
    (hN : E101Kernel24.NoFlat L.T D.C μ e) (hη : η.map Prod.fst = μ) : (D.quotient e).TrivialFlats η :=
  (D.quotient e).trivialFlats_of_minimal hN L.hT D.hC id measurable_id hη (fun _ => .rfl) (fun _ => .rfl)

/-- End-to-end use of the lattice maximal-kernel selection. The same law `η`
on actual kernel charts supplies the obstruction-free suspended roster and
dust for the original clipped lattice counts, at every positive threshold. -/
theorem exists_quotient_dust [StandardBorelSpace X] [Nonempty (Fin d)] (μ : Measure X) [IsProbabilityMeasure μ]
    (herg : JointErgodic μ L.T) (hp : ∀ n, MeasurePreserving (L.T n) μ μ)
    (hint : Integrable (fun x => ((D.clip (1+(D.B+1)) x).card : ℝ)) μ) :
    ∃ (e : ℕ) (_ : 0 < e) (η : ProbabilityMeasure (X × Flat K (Fin d) e)),
      IsLift μ (qStep L.T D.C e) η ∧ E101Kernel24.NoFlat L.T D.C μ e ∧
      E101Flat.Glue.NoStationaryFlat (D.quotient e).roster (susLaw (η : Measure _)) ∧
      ∀ ε > (0 : ℝ), Tendsto (fun R : ℝ => (η : Measure _).real ((D.quotient e).latticeBad ε R)) atTop (𝓝 0) := by
  obtain ⟨e,he,η,hη,hN⟩ := exists_minimal_quotient L.T D.C μ herg hp D.hC
  have : IsProbabilityMeasure η := hη.1
  have hπ : MeasurePreserving Prod.fst η μ := ⟨measurable_fst,hη.2.1⟩
  have hmin := D.quotient_trivialFlats hN hη.2.1
  exact ⟨e,he,⟨η,inferInstance⟩,hη,hN,(D.quotient e).noStationaryFlat (μ := η) hmin,
    fun _ hε => (D.quotient e).lattice_dust (μ := η) he hη.2.2 (hπ.integrable_comp_of_integrable hint) hmin hε⟩

end CanonicalQuotient
end Chart
end E101DustAdapter24
