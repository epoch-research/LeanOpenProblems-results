import Submission.AtlasSpatial8
import Submission.GainLift24
/-! On the algebraic branch, pass a stationary primary law to its actual good conull support.
All fields, switches, and true incidence tests remain those of the original sample. -/
namespace Erdos101.Stationary8
open PrimaryType8 Stencil8 ActiveChart8 MeasureTheory SquareErgodic15 Set Filter
open scoped Classical ENNReal
noncomputable section
variable {Ω ι Γ Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {A : FieldFamily Ω ι}

def pull (C : Coordinates A Γ) (f : Ξ → Ω) (mf : Measurable f) : Coordinates (A.pull f mf) Γ where
  name := C.name
  marked z := f ⁻¹' C.marked z
  mm z := (C.mm z).preimage mf

variable (C : Coordinates A Γ) (f : Ξ → Ω) (mf : Measurable f)

@[simp] theorem point_pull (u : Row Γ) (x : Ξ) : (pull C f mf).point u x = C.point u (f x) := rfl

@[simp] theorem trail_pull (x : Ξ) (u : Row Γ) (s : List (Arrow Γ)) (v : Row Γ) :
    (pull C f mf).trail x u s v ↔ C.trail (f x) u s v := by
  induction s generalizing u with
  | nil => rfl
  | cons a s ih => exact and_congr_right fun _ => and_congr_right fun _ => ih a.right

variable [Countable ι] [Countable Γ] [AddCommGroup Γ]

@[simp] theorem K_pull (x : Ξ) : (pull C f mf).system.K x = C.system.K (f x) := rfl

omit [Countable ι] in
@[simp] theorem gauge_pull (u : Row Γ) (x : Ξ) : (pull C f mf).gauge u x = C.gauge u (f x) := by
  let paths : ℕ → List (Arrow Γ) := (exists_surjective_nat (List (Arrow Γ))).choose
  let rows : ℕ → Row Γ := (exists_surjective_nat (Row Γ)).choose
  unfold Coordinates.gauge
  apply congrArg (fun n => C.valPath (paths n) (f x))
  apply Nat.find_congr'
  intro n
  rw [trail_pull]
  apply iff_of_eq
  apply congrArg (fun m => C.trail (f x) (rows m) (paths n) u)
  apply Nat.find_congr'
  intro m
  exact exists_congr fun p => trail_pull C f mf x _ p _

omit [Countable ι] in
@[simp] theorem live_pull (x : Ξ) (u : Row Γ) : live (pull C f mf) x u = live C (f x) u := by
  by_cases h : f x ∈ C.marked u.1
  · have h' : x ∈ (pull C f mf).marked u.1 := h
    simp only [live,if_pos h,if_pos h',Coordinates.ray,gauge_pull,point_pull]; rfl
  · have h' : x ∉ (pull C f mf).marked u.1 := h
    simp only [live,if_neg h,if_neg h']; rfl

@[simp] theorem seed_pull (x : Ξ) : HasSeed (pull C f mf) x ↔ HasSeed C (f x) := by
  unfold HasSeed
  simp only [live_pull]
  rfl

omit [Countable ι] [Countable Γ] [AddCommGroup Γ] in
@[simp] theorem connected_pull (x : Ξ) : Moves.Connected (pull C f mf) x ↔ Moves.Connected C (f x) := by
  unfold Moves.Connected Coordinates.reached
  simp only [trail_pull]; rfl

private local instance algA (w : Ω) : Algebra ℚ (F (A:=A) w) := OreLocalization.instAlgebra

/-- The active parental coordinate field can be a non-number-field. Its being of finite
type suffices to turn algebraicity of the true cyclic-word field into finiteness. -/
theorem nf (w : Ω) (fg : Algebra.EssFiniteType ℚ (F (A:=A) w)) (alg : C.system.alg w) : NumberField (E C w) := by
  let := fg
  have hL := GainDescent24.intermediate_fg (C.system.K w)
  have ft : @Algebra.EssFiniteType ℚ (E C w) _ _ (C.system.K w).algebra' := IntermediateField.essFiniteType_iff.mpr hL
  have ha : @Algebra.IsAlgebraic ℚ (E C w) _ _ (C.system.K w).algebra' := alg
  rw [show (C.system.K w).algebra' = DivisionRing.toRatAlgebra from Subsingleton.elim _ _] at ft ha
  let := ft; let := ha
  exact @NumberField.mk _ _ inferInstance (Algebra.finite_of_essFiniteType_of_isAlgebraic (F:=ℚ) (E:=E C w))

section Core
variable {μ : Measure Ω} (B : ZAction μ)

/-- A measurable exactly invariant support of full original measure. -/
structure Support where
  s : Set Ω
  ms : MeasurableSet s
  full : ∀ᵐ w ∂μ, w ∈ s
  stable : ∀ g w, w ∈ s → B.run g w ∈ s

/-- Arbitrary a.e. certificates (they need not themselves be measurable) hold pointwise
on some measurable, *exactly* invariant conull support. -/
theorem Support.exists_good (P : Ω → Prop) (aeP : ∀ᵐ w ∂μ, P w) : ∃ U : Support B, ∀ w : U.s, P w.val := by
  obtain ⟨Q,hQ,mQ,zQ⟩ := exists_measurable_superset_of_null (ae_iff.mp aeP)
  let Y : Set Ω := ⋂ g, B.run g ⁻¹' Qᶜ
  have h (w : Ω) : w ∈ Y ↔ ∀g, B.run g w ∉ Q := mem_iInter
  have hQ' : ∀ᵐ w ∂μ, w ∉ Q := (ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using zQ))
  refine ⟨⟨Y,.iInter fun g => mQ.compl.preimage (B.preserves g).measurable,?_,?_⟩,?_⟩
  · exact (ae_all_iff.mpr (fun g => (B.preserves g).quasiMeasurePreserving.ae hQ')).mono fun w hw => (h w).mpr hw
  · intro g w hw; exact (h _).mpr fun k => by rw [← B.add_run]; exact (h _).mp hw (g+k)
  · intro w; by_contra hn
    have hh := (h w.val).mp w.property 0
    rw [B.zero_run] at hh
    exact hh (hQ hn)

namespace Support
variable {B} (U : Support B)

abbrev μ' := Measure.comap (Subtype.val : U.s → Ω) μ

theorem projection : MeasurePreserving Subtype.val U.μ' μ := by
  simpa only [Measure.restrict_eq_self_of_ae_mem U.full] using (measurePreserving_subtype_coe (μa:=μ) U.ms)

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure U.μ' := by
  constructor; rw [← Set.preimage_univ (f:=Subtype.val),U.projection.measure_preimage MeasurableSet.univ.nullMeasurableSet,measure_univ]

@[reducible] def move (g : Lattice) (w : U.s) : U.s := ⟨B.run g w.val,U.stable g w.val w.2⟩

def action : ZAction U.μ' where
  run := U.move
  zero_run := by funext w; exact Subtype.ext (congrFun B.zero_run w.val)
  add_run p q w := Subtype.ext (B.add_run p q w.val)
  preserves g := by
    let π : U.s → Ω := Subtype.val
    have hπ : MeasurableEmbedding π := .subtype_coe U.ms
    have e : π ∘ U.move g = B.run g ∘ π := rfl
    have mm : Measurable (U.move g) := hπ.measurable_comp_iff.mp (e ▸ (B.preserves g).measurable.comp measurable_subtype_coe)
    refine ⟨mm,hπ.map_injective ?_⟩
    rw [Measure.map_map hπ.measurable mm,e,← Measure.map_map (B.preserves g).measurable hπ.measurable]
    rw [show Measure.map π U.μ' = μ from U.projection.map_eq]
    exact (B.preserves g).map_eq

variable (D : Coordinates A Lattice)

abbrev coords := pull D (Subtype.val : U.s → Ω) measurable_subtype_coe

def moves (T : Moves D B.run) : Moves (U.coords D) U.action.run where
  move g x := T.move g x.val
  le g x := T.le g x.val
  hx g x := T.hx g x.val
  hm g z := congrArg (Subtype.val ⁻¹' ·) (T.hm g z)

end Support

variable (D : Coordinates A Lattice) (P : Ω → Prop)

/-- Honest pointwise version of all original a.e. source properties. `P` may encode
any additional geometric or frequency facts, even if the chosen certificates are not
Borel. Only the original law is used to make the restriction. -/
structure Chamber where
  support : Support B
  number : ∀ w : support.s, NumberField (E (support.coords D) w)
  conn : ∀ w : support.s, Moves.Connected (support.coords D) w
  seed : ∀ w : support.s, HasSeed (support.coords D) w
  valid : ∀ w : support.s, P w.val

/-- Pulling back the chosen finite seed does not change the least path or the word field. -/
theorem Chamber.make (fg : ∀ᵐ w ∂μ, Algebra.EssFiniteType ℚ (F (A:=A) w))
    (alg : ∀ᵐ w ∂μ, D.system.alg w) (conn : ∀ᵐ w ∂μ, Moves.Connected D w)
    (seed : ∀ᵐ w ∂μ, HasSeed D w) (ok : ∀ᵐ w ∂μ,P w) : Nonempty (Chamber B D P) := by
  obtain ⟨U,h⟩ := Support.exists_good B (fun w => NumberField (E D w) ∧ Moves.Connected D w ∧ HasSeed D w ∧ P w)
    (by filter_upwards [fg,alg,conn,seed,ok] with w f a c s p; exact ⟨nf D w f a,c,s,p⟩)
  exact ⟨⟨U,fun w => (h w).1,fun w => (connected_pull D Subtype.val _ w).mpr (h w).2.1,
    fun w => (seed_pull D Subtype.val _ w).mpr (h w).2.2.1,fun w => (h w).2.2.2⟩⟩

namespace Chamber
variable {B D P} (J : Chamber B D P)
private local instance (w : J.support.s) : NumberField (E (J.support.coords D) w) := J.number w
private local instance nums : ∀w : J.support.s, NumberField (E (J.support.coords D) w) := J.number

/-- Concrete fixed-field, fixed-rank sample space. Its three forgetful projections
are literal inclusions. The bottom projection pulls the law of the support back
from the original one, not from an unrelated recoding. -/
abbrev Sample (K : OrderModel30.Model) (d : ℕ) := dimFiber (J.support.coords D) K d

/-- The data consumed by the terminal arithmetic/valuation routines. Every condition
indexed by *all* samples is genuinely true on this new sample space. -/
structure Law (T : Moves D B.run) where
  K : OrderModel30.Model
  d : ℕ
  ν : Measure (J.Sample K d)
  prob : IsProbabilityMeasure ν
  atlas : Atlas (J.support.coords D) K d
  pos : 0 < ν {w | w.val.val.val ∈ D.marked 0}
  station : ∀g, MeasurePreserving ((J.support.moves D T).moveD K J.conn (AtlasSpatial8.undo_shift J.support.action) d g) ν ν
  inherited : ∀ {Q : Ω → Prop}, (∀ᵐ w ∂μ,Q w) → ∀ᵐ w ∂ν,Q w.val.val.val

variable {T : Moves D B.run} (Z : J.Law T)

/-- Rerooting in this law lifts the exact input shift. No choice of underlying
number-field embedding changes the world at which a certified property is used. -/
def Law.action : ZAction Z.ν := AtlasSpatial8.action J.support.action (J.support.moves D T) J.conn _ Z.station

@[simp] theorem Law.run (g : Lattice) (x : J.Sample Z.K Z.d) :
    ((Z.action J).run g x).val.val.val = B.run g x.val.val.val := rfl

/-- The true label model exposes every source-side rank/incidence input of f428.
The later pointwise mixed rarity estimate is not assumed here. -/
theorem Law.source (g : Lattice) (w : J.Sample Z.K Z.d) :
    let M := AtlasSpatial8.model Z.atlas
    M.MeasTests ∧ M.Covariant g w ((Z.action J).run g w) ∧
    (∀x y,Relation.ReflTransGen (M.web w).linked x y) ∧
    Submodule.span Z.K.1 {v | ∃ x : M.Live w, ∃i, M.q w ((M.web w).row x i) = v} = ⊤ := by
  exact ⟨AtlasSpatial8.measTests Z.atlas,AtlasSpatial8.covariant Z.atlas (J.support.moves D T) J.conn (AtlasSpatial8.undo_shift J.support.action) g w,
    AtlasSpatial8.connected Z.atlas w (J.conn _),AtlasSpatial8.spanning Z.atlas w⟩

theorem law_exists [IsProbabilityMeasure μ] (T : Moves D B.run) (pos : 0 < μ (D.marked 0)) : Nonempty (J.Law T) := by
  let H : Set J.support.s := Subtype.val ⁻¹' D.marked 0
  have p : 0 < J.support.μ' H := by rw [show J.support.μ' H=μ (D.marked 0) from J.support.projection.measure_preimage (D.mm 0).nullMeasurableSet]; exact pos
  obtain ⟨K,d,ν,prob,pos',⟨atlas⟩,pres,inh⟩ := positive_chart (J.support.coords D) J.support.μ' H p (.of_forall J.seed)
    J.support.action.preserves (J.support.moves D T) J.conn (AtlasSpatial8.undo_shift J.support.action)
  exact ⟨⟨K,d,ν,prob,atlas,pos',pres,fun h => inh (J.support.projection.quasiMeasurePreserving.ae h)⟩⟩
end Chamber

/-- Exhaustive dichotomy for a positive retained component: either the nonalgebraic
stencil extraction has its literal positive-probability input, or the stationary
number-field atlas, action and positive true marks are available together. -/
theorem branches [IsProbabilityMeasure μ] (T : Moves D B.run) (pos : 0 < μ (D.marked 0))
    (fg : ∀ᵐ w ∂μ, Algebra.EssFiniteType ℚ (F (A:=A) w)) (conn : ∀ᵐ w ∂μ,Moves.Connected D w)
    (seed : ∀ᵐ w ∂μ,HasSeed D w) (ok : ∀ᵐ w ∂μ,P w) :
    0 < μ {w | ¬ D.system.alg w} ∨ ∃ J : Chamber B D P, Nonempty (J.Law T) := by
  by_cases p : 0 < μ {w | ¬ D.system.alg w}
  · exact Or.inl p
  · have a : ∀ᵐ w ∂μ, D.system.alg w := ae_iff.mpr (nonpos_iff_eq_zero.mp (not_lt.mp p))
    obtain ⟨J⟩ := Chamber.make B D P fg a conn seed ok
    exact Or.inr ⟨J,J.law_exists T pos⟩

end Core
end
end Erdos101.Stationary8
