import Submission.FiberGauge24

/-!
# Transport of full normalized lifts back to a reference chart
-/

noncomputable section

open NumberField E101Gauge24 E101Fiber24 E101FiberGauge24
open scoped MatrixGroups

namespace Erdos101.GaugeTransport

variable {K d : Type*} [Field K] [NumberField K] [Fintype d] [DecidableEq d]

structure Chart (K d V I : Type*) [Field K] [NumberField K] [Fintype d] [DecidableEq d]
    [AddCommGroup V] [Module K V] (P : Finset (FinitePlace K)) where
  pack : ChartFiber K d P
  proj : V →ₗ[K] (d → K)
  raw : I → V

variable {V W I J : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {P : Finset (FinitePlace K)}

def Chart.column (C : Chart K d V I P) (i : I) : d → K := C.proj (C.raw i)

def Chart.Genuine (C : Chart K d V I P) (i : I) : Prop := ∀ p, C.column i ∉ ker (C.pack p)

def Away (P : Finset (FinitePlace K)) (M : GL d K) : Prop :=
  ∀ p ∉ P, ∃ c : ℝ, ∀ v, placeSup p (linear M v) = c * placeSup p v

theorem Away.mono {Q : Finset (FinitePlace K)} {M : GL d K} (h : Away P M) (hPQ : P ⊆ Q) :
    Away Q M := fun p hp => h p (fun hp' => hp (hPQ hp'))

structure Rechart (src : Chart K d V I P) (dst : Chart K d W J P)
    (name : I → J) (active : I → Prop) where
  mat : GL d K
  full : V →ₗ[K] W
  descends : ∀ v, dst.proj (full v) = linear mat (src.proj v)
  away : Away P mat
  pack_eq : dst.pack = packAction (placeValue (S := P)) (.mk mat : PGL(d,K)) src.pack
  unit : I → Kˣ
  raw_eq : ∀ i, active i → dst.raw (name i) = (unit i : K) • full (src.raw i)

variable {C : Chart K d V I P} {D : Chart K d W J P} {name : I → J} {active : I → Prop}

theorem Rechart.column_eq (r : Rechart C D name active) {i} (hi : active i) :
    D.column (name i) = (r.unit i : K) • linear r.mat (C.column i) := by
  rw [Chart.column, r.raw_eq _ hi, map_smul, r.descends]; rfl

omit [NumberField K] in
/-- The action of the inverse matrix is the inverse linear equivalence. -/
private theorem linear_inv (M : GL d K) (v : d → K) :
    linear M⁻¹ v = (linear M).symm v := by
  apply (linear M).injective
  simp [linear]

theorem Away.inv {M : GL d K} (h : Away P M) : Away P M⁻¹ := by
  intro p hp
  obtain ⟨c, hc⟩ := h p hp
  have H (v) : placeSup p v = c * placeSup p (linear M⁻¹ v) := by
    simpa only [linear_inv, LinearEquiv.apply_symm_apply] using hc (linear M⁻¹ v)
  by_cases hz : c = 0
  · have allzero (v : d → K) : placeSup p v = 0 := by simpa only [hz, zero_mul] using H v
    exact ⟨1, fun v => by rw [allzero, allzero, one_mul]⟩
  · exact ⟨c⁻¹, fun v => by rw [H v, inv_mul_cancel_left₀ hz]⟩

def Rechart.reverse {e : I ≃ J} (r : Rechart C D e active) (hfull : Function.Bijective r.full)
    (active' : J → Prop) (ha : ∀ j, active' j → active (e.symm j)) : Rechart D C e.symm active' := by
  let L := LinearEquiv.ofBijective r.full hfull
  refine ⟨r.mat⁻¹, L.symm.toLinearMap, ?_, r.away.inv, ?_, fun j => (r.unit (e.symm j))⁻¹, ?_⟩
  · intro w
    rw [linear_inv]
    apply (linear r.mat).injective
    rw [LinearEquiv.apply_symm_apply, ← r.descends]
    exact congrArg D.proj (L.apply_symm_apply w)
  · rw [r.pack_eq, map_inv, map_inv]
    exact (Homeomorph.symm_apply_apply _ _).symm
  · intro j hj
    have he := r.raw_eq (e.symm j) (ha j hj)
    rw [e.apply_symm_apply] at he
    change _ = _ • L.symm (D.raw j)
    rw [he, map_smul]
    change _ = _ • (r.unit _ : K) • L.symm (L _)
    simp [smul_smul]

theorem Rechart.genuine (r : Rechart C D name active) {i : I} (hi : active i)
    (h : C.Genuine i) : D.Genuine (name i) := by
  intro p
  rw [r.column_eq hi, r.pack_eq]
  change (move (linear r.mat) (C.pack p)).val ((r.unit i : K) • linear r.mat (C.column i)) ≠ 0
  rw [move_apply, map_smul, LinearEquiv.symm_apply_apply, eval_smul]
  exact div_ne_zero (mul_ne_zero ((map_ne_zero _).mpr (r.unit i).ne_zero) (h p)) (mass_pos _ _).ne'

structure Gauge (K d : Type*) [Field K] [NumberField K] [Fintype d] [DecidableEq d]
    (P : Finset (FinitePlace K)) where
  scale : ChartFiber K d P → (d → K) → Kˣ
  measurable_fiber : ∀ v k, MeasurableSet {N | scale N v = k}
  menu : Finset K
  zero_notMem : 0 ∉ menu
  inv_mem : ∀ s ∈ menu, s⁻¹ ∈ menu

def Gauge.localNorm (g : Gauge K d P) (C : Chart K d V I P) (i : I) : V :=
  (g.scale C.pack (C.column i) : K) • C.raw i

theorem Gauge.span_localNorm (g : Gauge K d P) (C : Chart K d V I P) (i : I) :
    Submodule.span K {g.localNorm C i} = Submodule.span K {C.raw i} :=
  Submodule.span_singleton_smul_eq (g.scale C.pack (C.column i)).isUnit _


def Gauge.Sound (g : Gauge K d P) (V W I J : Type*) [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] : Prop :=
  ∀ {src : Chart K d V I P} {dst : Chart K d W J P} {name : I → J} {active : I → Prop},
    Rechart src dst name active → (∀ i, active i → src.Genuine i) →
    ∀ i j k, active i → active j → active k → ∀ a b : Kˣ,
    g.localNorm src k = (a : K) • g.localNorm src i + (b : K) • g.localNorm src j →
    ∃ s ∈ g.menu, ∃ t ∈ g.menu, g.localNorm dst (name k) =
      ((a : K) * s) • g.localNorm dst (name i) + ((b : K) * t) • g.localNorm dst (name j)

private def symmetricMenu (T : Finset Kˣ) : Finset K := by
  classical
  exact (T.image fun u : Kˣ => (u : K)) ∪ (T.image fun u : Kˣ => (u : K)⁻¹)

omit [NumberField K] in
private theorem menu_val {T : Finset Kˣ} {u : Kˣ} (h : u ∈ T) : (u : K) ∈ symmetricMenu T := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem (fun a : Kˣ => (a : K)) h)

omit [NumberField K] in
private theorem menu_zero (T : Finset Kˣ) : 0 ∉ symmetricMenu T := by
  classical
  simp [symmetricMenu]

omit [NumberField K] in
private theorem menu_inv {T : Finset Kˣ} {s : K} (h : s ∈ symmetricMenu T) : s⁻¹ ∈ symmetricMenu T := by
  classical
  simp only [symmetricMenu, Finset.mem_union, Finset.mem_image] at h ⊢
  rcases h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact Or.inr ⟨u, hu, rfl⟩
  · exact Or.inl ⟨u, hu, (inv_inv _).symm⟩

universe uV uW uI uJ

theorem exists_gauge (P₀ : Finset (FinitePlace K)) :
    ∃ P, P₀ ⊆ P ∧ ∃ g : Gauge K d P,
      ∀ {V : Type uV} {W : Type uW} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
        {I : Type uI} {J : Type uJ}, g.Sound V W I J := by
  obtain ⟨P, hP, scale, T, hscale, hT⟩ := E101FiberGauge24.exists_triple_menu (ι := d) P₀
  let g : Gauge K d P := ⟨scale, hscale, symmetricMenu T, menu_zero T, fun _ hs => menu_inv hs⟩
  refine ⟨P, hP, g, ?_⟩
  intro V W _ _ _ _ I J src dst name active r genuine i j k hi hj hk a b h
  let idx : Fin 3 → I := ![i, j, k]
  have hidx (l : Fin 3) : active (idx l) := by fin_cases l <;> assumption
  have eq_after (l : Fin 3) : g.localNorm dst (name (idx l)) =
      (scale (packAction (placeValue (S := P)) (.mk r.mat : PGL(d,K)) src.pack)
        ((r.unit (idx l) : K) • linear r.mat (src.column (idx l))) : K) •
      ((r.unit (idx l) : K) • r.full (src.raw (idx l))) := by
    rw [Gauge.localNorm, r.pack_eq, r.column_eq (hidx l), r.raw_eq _ (hidx l)]
  obtain ⟨s, hs, t, ht, he⟩ := hT r.mat r.away src.pack (fun l => src.column (idx l))
    (fun l => genuine _ (hidx l)) (fun l => r.unit (idx l)) r.full (fun l => src.raw (idx l)) a b h
  exact ⟨(s : K), menu_val hs, (t : K), menu_val ht, by
    change g.localNorm dst (name (idx 2)) = ((a : K) * (s : K)) • g.localNorm dst (name (idx 0)) +
      ((b : K) * (t : K)) • g.localNorm dst (name (idx 1))
    simpa only [eq_after, Units.val_mul] using he⟩


theorem Gauge.Sound.of_forward {g : Gauge K d P} (hg : g.Sound V W I J) {parent : I ≃ J}
    {oldActive : J → Prop} (r : Rechart D C parent.symm oldActive) (hf : Function.Bijective r.full)
    (ha : ∀ i, active i → oldActive (parent i)) (hn : ∀ j, oldActive j → D.Genuine j) :
    ∀ i j k, active i → active j → active k → ∀ a b : Kˣ,
    g.localNorm C k = (a : K) • g.localNorm C i + (b : K) • g.localNorm C j →
    ∃ s ∈ g.menu, ∃ t ∈ g.menu, g.localNorm D (parent k) =
      ((a : K) * s) • g.localNorm D (parent i) + ((b : K) * t) • g.localNorm D (parent j) := by
  apply hg (r.reverse hf active ha)
  intro i hi
  simpa only [parent.symm_apply_apply] using r.genuine (ha i hi) (hn _ (ha i hi))

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace K] [MeasurableSingletonClass K]
variable [MeasurableSpace V]

structure MeasurableCharts (C : Ω → Chart K d V I P) : Prop where
  pack : Measurable fun x => (C x).pack
  raw : ∀ i, Measurable fun x => (C x).raw i
  column : ∀ i, Measurable fun x => (C x).column i

omit [MeasurableSingletonClass K] in
/-- For a countable full space it suffices to test the varying projections at fixed full
vectors. For a fixed projection into a countable-coordinate space these tests are constant. -/
theorem MeasurableCharts.of_evals [Countable V] [MeasurableSingletonClass V]
    {C : Ω → Chart K d V I P} (hp : Measurable fun x => (C x).pack)
    (hr : ∀ i, Measurable fun x => (C x).raw i) (hq : ∀ v, Measurable fun x => (C x).proj v) :
    MeasurableCharts C := by
  refine ⟨hp, hr, fun i => ?_⟩
  have H : Measurable (fun z : Ω × V => (C z.1).proj z.2) := measurable_from_prod_countable_left hq
  exact H.comp (measurable_id.prodMk (hr i))

theorem Gauge.measurable_scale_val (g : Gauge K d P) :
    Measurable (fun z : ChartFiber K d P × (d → K) => (g.scale z.1 z.2 : K)) := by
  let : Countable K := countable_numberField K
  apply measurable_from_prod_countable_left
  intro v
  apply measurable_to_countable
  intro N
  change MeasurableSet {N' : ChartFiber K d P | (g.scale N' v : K) = (g.scale N v : K)}
  simpa only [Units.val_inj] using g.measurable_fiber v (g.scale N v)

theorem Gauge.measurable_localNorm [MeasurableConstSMul K V] (g : Gauge K d P)
    {C : Ω → Chart K d V I P} (hC : MeasurableCharts C) (i : I) :
    Measurable fun x => g.localNorm (C x) i := by
  let : Countable K := countable_numberField K
  have hs := g.measurable_scale_val.comp (hC.pack.prodMk (hC.column i))
  have hm : Measurable (fun z : K × V => z.1 • z.2) :=
    measurable_from_prod_countable_right fun k => measurable_const_smul k
  exact hm.comp (hs.prodMk (hC.raw i))

theorem Gauge.measurableSet_relation [MeasurableConstSMul K V] [MeasurableAdd₂ V] [MeasurableEq V]
    (g : Gauge K d P) {C : Ω → Chart K d V I P} (hC : MeasurableCharts C) (i j k : I) (a b : K) :
    MeasurableSet {x | g.localNorm (C x) k = a • g.localNorm (C x) i + b • g.localNorm (C x) j} :=
  measurableSet_eq_fun (g.measurable_localNorm hC k)
    (((g.measurable_localNorm hC i).const_smul a).add ((g.measurable_localNorm hC j).const_smul b))

theorem Gauge.measurableSet_relation_countable [Countable V] [MeasurableSingletonClass V]
    (g : Gauge K d P) {C : Ω → Chart K d V I P} (hC : MeasurableCharts C) (i j k : I) (a b : K) :
    MeasurableSet {x | g.localNorm (C x) k = a • g.localNorm (C x) i + b • g.localNorm (C x) j} := by
  let : MeasurableConstSMul K V := ⟨fun _ => measurable_of_countable _⟩
  let : MeasurableAdd₂ V := ⟨measurable_of_countable _⟩
  exact g.measurableSet_relation hC i j k a b

end Measurability
end Erdos101.GaugeTransport
