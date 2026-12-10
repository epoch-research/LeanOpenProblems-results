import Submission.E101AllMenus23
import Submission.E101SyncPort23

/-! From a synchronized quotient chart over a fixed ordinary full-column diagram to
contradiction. The display chart is built *after* the terminal has made its choice
of finite menu, on the very same already-fixed strict stationary extension. `Away`
may be witnessed by an arbitrary projective representative; a consistent actual
GL representative for the exact quotient/full descent is constructed internally. -/
set_option maxHeartbeats 1000000
noncomputable section
namespace Erdos101.SyncTerminal
open Function Filter Set NumberField MeasureTheory Matrix.ProjGenLinGroup
open E101Minimal24 E101Kernel24 E101QuotChart24 E101Fiber24 E101Gauge24
open scoped E101Minimal24 MatrixGroups
open Ordinary29 PackBridge PackModel GaugeTransport OrdinaryTerminal GainObstruction
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Some representative (no choice measurable in either variable). -/
def rep {n : Type*} [Fintype n] [DecidableEq n] (A : PGL(n,K)) : GL n K := (mk_surjective A).choose

@[simp] theorem mk_rep {n : Type*} [Fintype n] [DecidableEq n] (A : PGL(n,K)) : mk (rep A) = A :=
  (mk_surjective A).choose_spec

/-- Recharted stage uses `F` on the left, after the rational quotient map `proj W`. -/
def π (W : Flat K ι d) (F : PGL(d,K)) : (ι → K) →ₗ[K] (Fin d → K) :=
  (linear (rep F)).toLinearMap.comp (proj W)

omit [DecidableEq ι] in
theorem π_surj (W : Flat K ι d) (F : PGL(d,K)) : Surjective (π W F) :=
  (linear (rep F)).surjective.comp (proj_surjective W)

omit [DecidableEq ι] in
/-- The positive quotient rank ensures the actual map is nonzero at every state. -/
theorem π_ne_zero (hd : 0 < d) (W : Flat K ι d) (F : PGL(d,K)) : π W F ≠ 0 := by
  obtain ⟨v,hv⟩ := π_surj W F (fun _ ↦ 1)
  intro h
  have he := congrFun hv (⟨0,hd⟩ : Fin d)
  simp [h] at he

/-- The change of the recharted quotient is induced by the *same* matrix as the full
name permutation, not a separately chosen projective representative. -/
def transfer (F F' : PGL(d,K)) (A : GL ι K) (W : Flat K ι d) : GL (Fin d) K :=
  rep F' * change A W * (rep F)⁻¹

@[simp] theorem mk_transfer (F F' : PGL(d,K)) (A : GL ι K) (W : Flat K ι d) :
    mk (transfer F F' A W) = F' * pChange (mk A) W * F⁻¹ := by
  simp only [transfer,map_mul,map_inv,mk_rep,pChange_mk]

theorem transfer_descends (F F' : PGL(d,K)) (A : GL ι K) (W : Flat K ι d) (v : ι → K) :
    π (mk A • W) F' (linear A v) = linear (transfer F F' A W) (π W F v) := by
  change rep F' • proj (mk A • W) (A • v) = (rep F' * change A W * (rep F)⁻¹) • (rep F • proj W v)
  rw [mul_smul,inv_smul_smul,mul_smul,change_apply]

variable [NumberField K]

/-- Outside-place similarities are unchanged by replacing the witness by an arbitrary
representative of the same projective class, also without positive quotient rank. -/
theorem away_of_mk_eq {n : Type*} [Fintype n] [DecidableEq n] {P : Finset (FinitePlace K)}
    {A A' : GL n K} (h : Away P A) (he : mk A = mk A') : Away P A' := by
  obtain ⟨u,rfl⟩ := mk_eq_mk_iff.mp he
  intro p hp
  obtain ⟨c,hc⟩ := h p hp
  refine ⟨p (u : K) * c,fun v ↦ ?_⟩
  have hs : (Matrix.GeneralLinearGroup.scalar n u) • v = (u : K) • v := by simp [Units.smul_def]
  change placeSup p ((A * Matrix.GeneralLinearGroup.scalar n u) • v) = _
  rw [mul_smul,hs]
  change placeSup p (linear A ((u : K) • v)) = _
  rw [map_smul,placeSup_smul,hc,mul_assoc]

/-- Cofinite place control on the projective element, with unrestricted scalar gauge. -/
def ProjectiveAway (P : Finset (FinitePlace K)) (C : PGL(ι,K)) : Prop :=
  ∃ A : GL ι K, mk A = C ∧ Away P A

theorem ProjectiveAway.apply {P : Finset (FinitePlace K)} {C : PGL(ι,K)} (h : ProjectiveAway P C)
    (A : GL ι K) (he : mk A = C) : Away P A := by
  obtain ⟨B,hB,hb⟩ := h
  exact away_of_mk_eq hb (hB.trans he.symm)

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Site X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure Y} {S : Site → Y → Y} {M : Site → X → PGL(ι,K)}
    {loc : Y → X × Flat K ι d} {frame : Y → PGL(d,K)} {H : Y → Prop}
    (E : Extension allMenuPlace ν S M loc frame H)

/-- The terminal chart reads all full rows at the unaltered original observer and uses
only the recharted quotient (not the rank-capped full columns) for its gauge. -/
def chart (P : Finset (FinitePlace K)) (q : X → ℕ → ι → K) (z : E.State) : Chart K (Fin d) (ι → K) ℕ P :=
  ⟨E.menu P z,π (loc z.val.1).2 (frame z.val.1),q (loc z.val.1).1⟩

variable [Countable K] [StandardBorelSpace Y]

omit [StandardBorelSpace X] [StandardBorelSpace Y] in
/-- Per-column singleton fibres upstairs suffice for Borel numerical values on the
full pullback (and `loc`/`frame` for every projected evaluation). -/
theorem measurable_chart [MeasurableSpace K] [MeasurableSingletonClass K] {q : X → ℕ → ι → K}
    (hq : ∀ i v, MeasurableSet {x | q x i = v}) (hl : Measurable loc) (hf : Measurable frame)
    (P : Finset (FinitePlace K)) : MeasurableCharts (chart E P q) := by
  let read : E.State → Y := fun z ↦ z.val.1
  have hm : Measurable read := measurable_fst.comp measurable_subtype_coe
  apply MeasurableCharts.of_evals (C := chart E P q) (E.measurable_menu P)
  · intro i
    have hqi : Measurable (fun x ↦ q x i) := measurable_to_countable' (fun v ↦ hq i v)
    exact hqi.comp (hl.fst.comp hm)
  · intro v
    let eval : Flat K ι d × PGL(d,K) → (Fin d → K) := fun x ↦ π x.1 x.2 v
    change Measurable (eval ∘ (fun y ↦ ((loc y).2,frame y)) ∘ read)
    exact (measurable_of_countable eval).comp ((hl.snd.prodMk hf).comp hm)


theorem forward_chart (O : OrdinaryModel lattice μ)
    (hp : MeasurePreserving (fun y ↦ (loc y).1) (ν : Measure Y) μ) {q : X → ℕ → ι → K}
    {R : ℕ} (B : FullData O M q R) {P₀ P : Finset (FinitePlace K)} (hP : P₀ ⊆ P)
    (hA : ∀ g, ∀ᵐ y ∂(ν : Measure Y), ProjectiveAway P₀ (rechartChange S M loc frame g y)) :
    Forward (E.model O hp) (chart E P q) := by
  classical
  let read (z : E.State) := (loc z.val.1).1
  have hread : MeasurePreserving read E.core.law μ := hp.comp E.projects
  intro g
  filter_upwards [hread.quasiMeasurePreserving.ae (B.carries g),E.projects.quasiMeasurePreserving.ae (hA g)] with z hfull hQ
  let y := z.val.1
  let W := (loc y).2
  obtain ⟨A,hA,hq⟩ := hfull
  change mk A = M g (loc y).1 at hA
  let mat := transfer (frame y) (frame (S g y)) A W
  have hmat : mk mat = rechartChange S M loc frame g y := by simp only [mat,mk_transfer,hA,rechartChange,quotientChange,W]
  have hloc := E.loc_cov g z
  have hbase := congrArg Prod.fst hloc
  have hflat := congrArg Prod.snd hloc
  change (loc (S g y)).1 = g +ᵥ read z at hbase
  change (loc (S g y)).2 = M g (loc y).1 • W at hflat
  rw [← hA] at hflat
  let unit (i : ℕ) := if hi : i ∈ O.layout.line (read z) then (hq i hi).choose else 1
  refine ⟨⟨mat,(linear A).toLinearMap,?_,(hQ.apply mat hmat).mono hP,?_,unit,?_⟩,(linear A).bijective⟩
  · intro v
    change π (loc (S g y)).2 (frame (S g y)) (linear A v) = linear mat (π W (frame y) v)
    rw [hflat]
    exact transfer_descends ..
  · exact (E.menu_cov P g z).trans (congrArg (fun c ↦ packAction (placeValue (S := P)) c (E.menu P z)) hmat.symm)
  · intro i hi
    change i ∈ O.layout.line (read z) at hi
    change q (loc (S g y)).1 (O.lineMove.perm g (read z) i) = (unit i : K) • (A • q (read z) i)
    rw [hbase]
    simpa only [unit,dif_pos hi] using (hq i hi).choose_spec

include E in
/-- At fixed `E.State`, after `no_spanning_chart` supplies `P`, make its finite-pack
chart on this very state. The map is nonzero everywhere by rank; full cap, names and
participation come directly from the original law and are never projected. -/
theorem no_sync_of_extension (O : OrdinaryModel lattice μ) {q : X → ℕ → ι → K}
    {R : ℕ} (B : FullData O M q R) (hd : 0 < d) (hl : Measurable loc) (hf : Measurable frame)
    (hp : MeasurePreserving (fun y ↦ (loc y).1) (ν : Measure Y) μ) {P₀ : Finset (FinitePlace K)}
    (hA : ∀ g, ∀ᵐ y ∂(ν : Measure Y), ProjectiveAway P₀ (rechartChange S M loc frame g y)) : False := by
  let : MeasurableSpace K := ⊤
  let : MeasurableSingletonClass K := ⟨fun _ ↦ trivial⟩
  let O' := E.model O hp
  let read (z : E.State) := (loc z.val.1).1
  have hread : MeasurePreserving read E.core.law μ := hp.comp E.projects
  obtain ⟨P,hPP,kill⟩ := no_spanning_chart (K := K) (V := ι → K) (d := Fin d) O' P₀
    (hread.quasiMeasurePreserving.ae B.participates)
  let C := chart E P q
  exact kill C (measurable_chart E B.measurable_fiber hl hf P) (forward_chart E O hp B hPP hA)
    (ae_of_all _ fun z _ _ hv ↦ E.menu_notMem_ker P z hv)
    (hread.quasiMeasurePreserving.ae B.rows) (hread.quasiMeasurePreserving.ae B.distinct)
    (hread.quasiMeasurePreserving.ae B.spans) (ae_of_all _ fun z ↦ π_ne_zero hd _ _).frequently
    R (hread.quasiMeasurePreserving.ae B.cap)

/-- The input contains neither stationary norm marks nor a chart nor GL composition
nor compatibility of independently chosen linear lifts. Genuine stationary pack
existence, simultaneous kernel avoidance and full-space transport are applied here. -/
theorem no_synchronized (O : OrdinaryModel lattice μ) {q : X → ℕ → ι → K} {R : ℕ}
    (B : FullData O M q R) (hd : 0 < d) (ν : ProbabilityMeasure Y)
    (S : Site → Y → Y) (loc : Y → X × Flat K ι d) (frame : Y → PGL(d,K))
    (hN : NoFlat T M μ d) (hM : ∀ g, Measurable (M g))
    (hS : ∀ g, MeasurePreserving (S g) (ν : Measure Y) ν) (hl : Measurable loc)
    (hμ : (ν : Measure Y).map (fun y ↦ (loc y).1) = μ)
    (hpos : ∀ g, loc ∘ S g =ᵐ[(ν : Measure Y)] qStep T M d g ∘ loc) (hf : Measurable frame)
    (h0 : S 0 =ᵐ[(ν : Measure Y)] id) (hadd : ∀ g h, S g ∘ S h =ᵐ[(ν : Measure Y)] S (g+h))
    (hMadd : ∀ g h, ∀ᵐ x ∂μ, M (g+h) x = M g (T h x) * M h x) {P₀ : Finset (FinitePlace K)}
    (hA : ∀ g, ∀ᵐ y ∂(ν : Measure Y), ProjectiveAway P₀ (rechartChange S M loc frame g y)) : False := by
  obtain ⟨E⟩ := exists_extension O allMenuPlace hd ν S M loc frame (fun _ ↦ True) hN hM hS hl hμ hpos hf
    (ae_of_all _ fun _ ↦ trivial) h0 hadd hMadd
  exact no_sync_of_extension E O B hd hl hf ⟨hl.fst,hμ⟩ hA

end Erdos101.SyncTerminal
