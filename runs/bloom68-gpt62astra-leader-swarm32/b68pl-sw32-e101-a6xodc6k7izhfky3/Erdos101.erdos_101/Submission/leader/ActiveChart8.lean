import Submission.PathGauge8
import Submission.OrderModel30
/-! Active projective charts over one concrete ordered number field and one fixed finite rank.
Inactive raw labels are padded by zero, so neither generate extra rays nor enlarge the rank. -/
namespace Erdos101.PrimaryType8.FieldFamily
open MeasureTheory
variable {Ξ Ω ι : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] (A : FieldFamily Ω ι)

def pull (f : Ξ → Ω) (m : Measurable f) : FieldFamily Ξ ι where
  D := A.D ∘ f
  S := fun w => A.S (f w)
  mz := fun p => (A.mz p).preimage m
  ms := fun p => (A.ms p).preimage m

theorem pull_section {u : A.V} (h : A.Section u) (f : Ξ → Ω) (m : Measurable f) :
    (A.pull f m).Section (fun x => u (f x)) := by
  obtain ⟨a,ha,ea⟩ := h
  refine ⟨a ∘ f,fun j => (ha j).preimage m,fun x => ea (f x)⟩
end Erdos101.PrimaryType8.FieldFamily

namespace Erdos101.ActiveChart8
open MeasureTheory Set PrimaryType8 Stencil8
open scoped Classical ENNReal
noncomputable section
variable {Ω ι Γ : Type*} [MeasurableSpace Ω] [Countable ι] [Countable Γ] [AddCommGroup Γ]
  {A : FieldFamily Ω ι} (C : Coordinates A Γ)

abbrev F (w : Ω) := (A.D w).CoordField
abbrev E (w : Ω) := ↥(C.system.K w)
private local instance ordA (A : FieldFamily Ω ι) (w : Ω) : LinearOrder (F (A:=A) w) := (A.S w).order
private local instance strictA (A : FieldFamily Ω ι) (w : Ω) : IsStrictOrderedRing (F (A:=A) w) := (A.S w).strictOrdered

def live (w : Ω) (u : Row Γ) : Fin 3 → F (A:=A) w := if w ∈ C.marked u.1 then C.ray u w else 0

theorem live_section (u : Row Γ) (i : Fin 3) : A.Section (fun w => live C w u i) := by
  have h := A.cond (B := fun w => w ∈ C.marked u.1) (C.mm u.1) (C.ray_section u i) (by simpa only [map_zero] using A.qconst 0)
  convert h using 2 with w; by_cases hw : w ∈ C.marked u.1
  · rw [live, if_pos hw,if_pos hw]
  · rw [live,if_neg hw,if_neg hw]; rfl

/-- Explicit measurable rational strict cuts in the intrinsic primary order. -/
theorem rat_cut (s : ∀ w,E C w) (h : A.Section (fun w => (s w : F (A:=A) w))) (q : ℚ) :
    MeasurableSet {w | (q : E C w) < s w} := by
  apply (A.le h (A.qconst q)).compl.congr; ext w
  change ¬ (A.S w).order.le (s w) _ ↔ _
  have ct (m : ℚ →+* F (A := A) w) : m q = (q : F (A:=A) w) := by simpa using map_ratCast m q
  rw [ct]; change (¬ (s w : F (A:=A) w) ≤ (q : F (A:=A) w)) ↔ _
  rw [not_le]; rfl

theorem field_list : ∃ a : ℕ → ∀ w, E C w, (∀ n, A.Section (fun w => (a n w : F (A:=A) w))) ∧
    ∀ w, Function.Surjective (fun n => a n w) := by
  obtain ⟨a,ha,hr⟩ := C.system.enumerate
  let b (n : ℕ) (w : Ω) : E C w := ⟨a n w,by rw [← SetLike.mem_coe,← hr]; exact Set.mem_range_self n⟩
  exact ⟨b,ha,fun w y => by
    have hy : (y:F (A:=A) w) ∈ Set.range (fun n => a n w) := hr w ▸ y.property
    obtain ⟨n,hn⟩ := hy; exact ⟨n,Subtype.ext hn⟩⟩

private local instance eField : ∀ w, Field (E C w) := fun w => inferInstanceAs (Field ↥(C.system.K w))
private local instance eOrd : ∀ w, LinearOrder (E C w) := fun w => inferInstanceAs (LinearOrder ↥(C.system.K w))
private local instance eRing : ∀ w, IsStrictOrderedRing (E C w) := fun w => inferInstanceAs (IsStrictOrderedRing ↥(C.system.K w))
variable [∀ w, NumberField (E C w)]
/-- A concrete, literal number field inside `ℝ` selected by the prescribed primary order. -/
abbrev fiber (M : OrderModel30.Model) : Set Ω := OrderModel30.fiber (E C) M

theorem model_fiber (μ : Measure Ω) (H : Set Ω) (h : 0 < μ H) :
    ∃ M, MeasurableSet (fiber C M) ∧ 0 < μ (H ∩ fiber C M) := by
  obtain ⟨M,hM⟩ := OrderModel30.positive_fiber (E C) μ H h
  obtain ⟨a,ha,hfull⟩ := field_list C
  exact ⟨M,OrderModel30.measurable_fiber (E C) a hfull (fun n => rat_cut C _ (ha n)) M,hM⟩

variable (M : OrderModel30.Model)
/-- The concrete field embeds canonically in the ambient primary field on its fiber. -/
def coeff (w : fiber C M) : M.1 →+* F (A:=A) w.val :=
  { toFun := fun x => ((OrderModel30.identify (E C) M w).symm x).val
    map_zero' := congrArg Subtype.val (map_zero _)
    map_one' := congrArg Subtype.val (map_one _)
    map_add' x y := congrArg Subtype.val (map_add (OrderModel30.identify (E C) M w).symm x y)
    map_mul' x y := congrArg Subtype.val (map_mul (OrderModel30.identify (E C) M w).symm x y) }

@[instance_reducible] def scalar (w : fiber C M) : Algebra M.1 (F (A:=A) w.val) := (coeff C M w).toAlgebra
abbrev Plane (w : fiber C M) := Fin 3 → F (A:=A) w.val
@[instance_reducible] private def pmod (w : fiber C M) : Module M.1 (Plane C M w) :=
  Module.compHom (Plane C M w) (coeff C M w)
private local instance msEach : ∀ w, Module M.1 (Plane C M w) := pmod C M
attribute [local instance] scalar pmod

/-- Concrete coefficient constants pull back to genuine measurable primary-field sections,
by countably searching the exhaustive holonomy list. -/
theorem coeff_section (c : M.1) :
    (A.pull (Subtype.val : fiber C M → Ω) measurable_subtype_coe).Section (fun w => coeff C M w c) := by
  let f := fun w : fiber C M => w.val
  let A' := A.pull f measurable_subtype_coe
  obtain ⟨a,ha,hfull⟩ := field_list C
  apply A'.recover (f := fun n w => (a n (f w) : F (A:=A) (f w))) (fun n => A.pull_section (ha n) _ measurable_subtype_coe)
  · intro w; obtain ⟨n,hn⟩ := hfull (f w) ((OrderModel30.identify (E C) M w).symm c); exact ⟨n,congrArg Subtype.val hn⟩
  · intro n
    have m := OrderModel30.identify_measurable (E C) (a n) (rat_cut C _ (ha n)) M
    apply (measurableSet_eq_fun m (measurable_const (a := c))).congr
    ext w; change _ = _ ↔ _ = _
    exact (OrderModel30.identify (E C) M w).toEquiv.apply_eq_iff_eq_symm_apply.trans Subtype.ext_iff

theorem relations : OrderModel30.BorelRelations (A := Plane C M) (k := M.1) (fun w : fiber C M => live C w.val) := by
  intro n u c
  simp_rw [OrderModel30.syn_apply,funext_iff]; rw [Set.ofPred_forall]; apply MeasurableSet.iInter
  intro i
  simp only [Finset.sum_apply,Pi.zero_apply]
  let f := fun w : fiber C M => w.val
  let A' := A.pull f measurable_subtype_coe
  change MeasurableSet {w : fiber C M | (∑ j, coeff C M w (c j) * live C w.val (u j) i) = 0}
  have hz : A'.Section (fun w => (0 : (A'.D w).CoordField)) := by simpa only [map_zero] using A'.qconst 0
  exact A'.eq (A'.sum Finset.univ fun j _ => A'.mul (coeff_section C M (c j)) (A.pull_section (live_section C ..) _ measurable_subtype_coe))
    hz

/-- Sample-wise finite generation by named active lifts, statement invariant under inactive
padding and using values in the intrinsic holonomy field, before picking a concrete `M`. -/
def HasSeed (w : Ω) : Prop := ∃ n, ∃ b : Fin n → Row Γ, ∀ u, ∃ r : Fin n → E C w,
  (∑ j, (r j : F (A:=A) w) • live C w (b j)) = live C w u

def dimFiber (d : ℕ) : Set (fiber C M) := {w | ∃ b : Fin d → Row Γ, OrderModel30.Good (V:=Plane C M w) (k:=M.1) (live C w.val) b}

/-- Positive mass in the number-field fiber survives selecting one finite rank. -/
theorem rank_fiber (μ : Measure (fiber C M)) (H : Set (fiber C M)) (h : 0 < μ H) (hs : ∀ᵐ w ∂μ, HasSeed C w.val) :
    ∃ d, MeasurableSet (dimFiber C M d) ∧ 0 < μ (H ∩ dimFiber C M d) := by
  have cover (w : fiber C M) (hw : HasSeed C w.val) : ∃ d, w ∈ dimFiber C M d := by
    obtain ⟨n,b,hb⟩ := hw
    letI := pmod C M w
    have hh : Submodule.span M.1 (Set.range (live C w.val)) = Submodule.span M.1 (Set.range (live C w.val ∘ b)) := by
      apply le_antisymm
      · apply Submodule.span_le.mpr; rintro _ ⟨u,rfl⟩; obtain ⟨r,hr⟩ := hb u
        apply (Submodule.mem_span_range_iff_exists_fun M.1).mpr
        refine ⟨fun i => OrderModel30.identify (E C) M w (r i),?_⟩
        convert hr using 1; refine Finset.sum_congr rfl fun i _ => ?_
        change (coeff C M w ((OrderModel30.identify (E C) M w) (r i))) • live C w.val (b i) = _
        change (((OrderModel30.identify (E C) M w).symm ((OrderModel30.identify (E C) M w) (r i)) : E C w.val) : F (A:=A) w.val) • _ = _
        rw [AlgEquiv.symm_apply_apply]
      · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
    have hfg := Submodule.fg_span (Set.finite_range (live C w.val ∘ b)) (R := M.1)
    rw [← hh] at hfg
    letI := Module.Finite.iff_fg.mpr hfg
    exact ⟨_,OrderModel30.exists_good (k:=M.1) (live C w.val)⟩
  have md (d : ℕ) : MeasurableSet (dimFiber C M d) := by
    unfold dimFiber; rw [Set.ofPred_exists]; exact .iUnion fun b => (relations C M).good b
  by_contra! hn
  have hzero : μ (⋃ d, H ∩ dimFiber C M d) = 0 := measure_iUnion_null fun d => nonpos_iff_eq_zero.mp (hn d (md d))
  apply h.ne' (measure_mono_null_ae ?_ hzero)
  filter_upwards [hs] with w hw
  intro hH; obtain ⟨d,hd⟩ := cover w hw; exact mem_iUnion.mpr ⟨d,hH,hd⟩

/-- Shift of an occurrence label, without transporting any actual field value. -/
def addr (g : Γ) : Row Γ ≃ Row Γ where
  toFun := fun i => (g+i.1,i.2)
  invFun := fun i => (-g+i.1,i.2)
  left_inv := fun i => by simp
  right_inv := fun i => by simp

def moveArrow (g : Γ) (a : Arrow Γ) : Arrow Γ := {a with off := g+a.off}

/-- Coordinate-type law for shifts only; all holonomy transport and unary
transitions are deduced from it rather than assumed as further inputs. -/
private local instance algA (A : FieldFamily Ω ι) (w : Ω) : Algebra ℚ (F (A:=A) w) := OreLocalization.instAlgebra

structure Moves (τ : Γ → Ω → Ω) where
  move : ∀ g w, F (A:=A) (τ g w) ≃ₐ[ℚ] F (A:=A) w
  le : ∀ g w x y, (A.S w).order.le (move g w x) (move g w y) ↔ (A.S (τ g w)).order.le x y
  hx : ∀ g w (r : Row Γ) c, move g w (C.point r (τ g w) c) = C.point (addr g r) w c
  hm : ∀ g z, C.marked (g+z)= τ g ⁻¹' C.marked z

namespace Moves
variable {C} {τ : Γ → Ω → Ω} (T : Moves C τ)
include T

private theorem transfer (g : Γ) (w : Ω) (y : F (A:=A) (τ g w)) : T.move g w y ∈ C.system.K w ↔ y ∈ C.system.K (τ g w) := by
  have he := C.field_map g (τ g) (T.move g) (fun w' z i c => T.hx g w' (z,i) c) (T.hm g) w
  rw [←he,IntermediateField.mem_map]; constructor
  · rintro ⟨x,h,hx⟩; exact (T.move g w).injective hx ▸ h
  · intro h; exact ⟨y,h,rfl⟩

/-- Order-preserving transport of the true intrinsic holonomy field itself. -/
def orderIso (g : Γ) (w : Ω) : E C (τ g w) ≃+*o E C w where
  toFun := fun y => ⟨T.move g w y,(T.transfer g w y).mpr y.2⟩
  invFun := fun y => ⟨(T.move g w).symm y,(T.transfer g w _).mp (by rw [AlgEquiv.apply_symm_apply]; exact y.2)⟩
  left_inv := fun y => Subtype.ext ((T.move g w).symm_apply_apply _)
  right_inv := fun y => Subtype.ext ((T.move g w).apply_symm_apply _)
  map_mul' := fun x y => Subtype.ext (map_mul (T.move g w) x.val y.val)
  map_add' := fun x y => Subtype.ext (map_add (T.move g w) x.val y.val)
  map_le_map_iff' := T.le g w _ _

private theorem good_move {a : Arrow Γ} (g : Γ) (w : Ω) (h : C.good a (τ g w)) : C.good (moveArrow g a) w := by
  have eqx (u v : Row Γ) (hn : C.point u (τ g w) 0 ≠ C.point v (τ g w) 0) :
      C.point (addr g u) w 0 ≠ C.point (addr g v) w 0 := fun hh => hn ((T.move g w).injective ((T.hx g w u 0).trans (hh.trans (T.hx g w v 0).symm)))
  have mk : w ∈ C.marked (g+a.off) := by rw [T.hm]; exact h.1
  exact ⟨mk,h.2.1,eqx a.left a.witness h.2.2.1,eqx a.right a.witness h.2.2.2⟩

private theorem weight_move (a : Arrow Γ) (g : Γ) (w : Ω) : T.move g w (C.weight a (τ g w)) = C.weight (moveArrow g a) w := by
  simp only [Coordinates.weight,map_div₀,map_sub,T.hx]; rfl

private def rate (g : Γ) (w : Ω) (u : Row Γ) := C.gauge (addr g u) w / T.move g w (C.gauge u (τ g w))
private theorem rate_ne (g : Γ) (w : Ω) (u : Row Γ) : T.rate g w u ≠ 0 :=
  div_ne_zero (C.gauge_ne _ _) ((map_ne_zero _).mpr (C.gauge_ne _ _))
private theorem rate_same (g : Γ) (w : Ω) {u v : Row Γ} (h : C.point u (τ g w)=C.point v (τ g w)) :
    T.rate g w u = T.rate g w v := by
  have hh : C.point (addr g u) w = C.point (addr g v) w := funext fun c => by rw [← T.hx,← T.hx,h]
  simp only [rate,C.gauge_same hh,C.gauge_same h]

private theorem hop {a : Arrow Γ} (g : Γ) (w : Ω) (h : C.good a (τ g w)) :
    T.rate g w a.right / T.rate g w a.left ∈ C.system.K w := by
  have hs := (C.system.K w).div_mem ((T.transfer g w _).mpr (C.switched_mem h)) (C.switched_mem (T.good_move g w h))
  have hg : C.weight (moveArrow g a) w ≠ 0 := (map_ne_zero (T.move g w)).mpr (div_ne_zero (sub_ne_zero.mpr h.2.2.1) (sub_ne_zero.mpr h.2.2.2)) |> fun hne => T.weight_move a g w ▸ hne
  convert hs using 1
  unfold rate Coordinates.switched
  rw [map_div₀,map_mul,T.weight_move]
  change (_ / _) / (_ / _) = (_ * C.weight (moveArrow g a) w / _) / (C.gauge (addr g a.left) w * _ / C.gauge (addr g a.right) w)
  field_simp [hg,C.gauge_ne]

/-- The ratio of any two rerooting scale changes inside one connected component
is defined over the intrinsic arithmetic field. -/
theorem relative (g : Γ) (w : Ω) {u v : Row Γ} (h : C.reached (τ g w) u v) :
    T.rate g w v / T.rate g w u ∈ C.system.K w := by
  obtain ⟨l,hl⟩ := h
  induction l generalizing u with
  | nil => rw [T.rate_same g w hl,div_self (T.rate_ne _ _ _)]; exact (C.system.K w).one_mem
  | cons a l ih =>
    have h1 := T.hop g w hl.2.1; have h2 := ih hl.2.2
    have e : T.rate g w u = T.rate g w a.left := T.rate_same g w hl.1
    rw [e]; convert (C.system.K w).mul_mem h2 h1 using 1
    field_simp [T.rate_ne]

theorem invariant_model (g : Γ) : τ g ⁻¹' fiber C M = fiber C M := OrderModel30.preserves_fiber (E C) _ (T.orderIso g) M

@[reducible] def moveF (g : Γ) (w : fiber C M) : fiber C M := ⟨τ g w.val,Set.mem_preimage.mp (show w.val ∈ τ g ⁻¹' fiber C M from (T.invariant_model M g).symm ▸ w.property)⟩

private theorem coeff_move (g : Γ) (w : fiber C M) (c : M.1) : T.move g w.val (coeff C M (T.moveF M g w) c) = coeff C M w c := by
  let a := OrderModel30.identify (E C) M (T.moveF M g w)
  let b := OrderModel30.identify (E C) M w
  have e : b ((T.orderIso g w.val) (a.symm c)) = a (a.symm c) := OrderModel30.identify_transport (E C) M (T.moveF M g w) w (T.orderIso g w.val) (a.symm c)
  change T.move g w.val ((a.symm c).val) = (b.symm c).val
  have e' : (T.orderIso g w.val) (a.symm c) = b.symm c := b.injective (by simpa only [AlgEquiv.apply_symm_apply] using e)
  exact congrArg Subtype.val e'

private def lin (g : Γ) (w : fiber C M) (b : F (A:=A) w.val) : Plane C M (T.moveF M g w) →ₗ[M.1] Plane C M w where
  toFun := fun v j => b * T.move g w.val (v j)
  map_add' := fun x y => funext fun j => by
    change b * T.move g w.val (x j + y j) = b * _ + b * _
    rw [map_add,mul_add]
  map_smul' := fun c v => funext fun j => by
    change b * T.move g w.val (coeff C M (T.moveF M g w) c * v j) = coeff C M w c * (b * _)
    rw [map_mul,T.coeff_move]; ring

private theorem lin_inj (g : Γ) (w : fiber C M) {b : F (A:=A) w.val} (hb : b ≠ 0) : Function.Injective (T.lin M g w b) := by
  intro u v h; exact funext fun j => (T.move g w.val).injective (mul_left_cancel₀ hb (congrFun h j))

/-- Only rows occurring at active events have to be connected. Inactive
occurrences play no role in the generation or covariance statements. -/
def Connected (C : Coordinates A Γ) (w : Ω) := ∀ u v : Row Γ, w ∈ C.marked u.1 → w ∈ C.marked v.1 → C.reached w u v

private theorem factors (g : Γ) (w : fiber C M) (conn : Connected C (τ g w.val)) :
    ∃ b : F (A:=A) w.val, b ≠ 0 ∧ ∃ s : Row Γ → M.1, (∀ r,s r ≠ 0) ∧
      ∀ u,τ g w.val ∈ C.marked u.1 → coeff C M w (s u) = b / T.rate g w.val u := by
  classical
  by_cases ex : ∃ r : Row Γ, τ g w.val ∈ C.marked r.1
  · obtain ⟨r,hr⟩ := ex
    let b := T.rate g w.val r
    let v (i : Row Γ) : E C w.val := if h : τ g w.val ∈ C.marked i.1 then ⟨b / T.rate g w.val i, T.relative g w.val (conn i r h hr)⟩ else 1
    let φ := OrderModel30.identify (E C) M w
    refine ⟨b,T.rate_ne _ _ _,fun i => φ (v i),fun i => (map_ne_zero φ).mpr ?_,fun i hi => ?_⟩
    · dsimp only [v]; split_ifs
      · intro hz; exact (div_ne_zero (T.rate_ne _ _ _) (T.rate_ne _ _ _)) (congrArg Subtype.val hz)
      · exact one_ne_zero
    · change ((φ.symm (φ (v i)) : E C w.val) : F (A:=A) w.val) = _
      rw [AlgEquiv.symm_apply_apply]; exact congrArg Subtype.val (dif_pos hi : v i = _)
  · exact ⟨1,one_ne_zero,fun _ => 1,fun _ => one_ne_zero,fun i hi => (ex ⟨i,hi⟩).elim⟩

/-- The marked switched coefficient converted to the fixed concrete field. -/
def kGain (C : Coordinates A Γ) [∀ w,NumberField (E C w)] (a : Arrow Γ) (w : fiber C M) : M.1 :=
  if h : C.good a w.val then OrderModel30.identify (E C) M w ⟨C.switched a w.val,C.switched_mem h⟩ else 0

omit T in
private theorem kGain_val {a : Arrow Γ} {w : fiber C M} (h : C.good a w.val) : coeff C M w (kGain M C a w) = C.switched a w.val := by
  rw [kGain,dif_pos h]; change ((OrderModel30.identify (E C) M w).symm ((OrderModel30.identify (E C) M w) _) : E C w.val).val = _
  rw [AlgEquiv.symm_apply_apply]

omit T in
theorem meas_kGain (a : Arrow Γ) : Measurable (kGain M C a) := by
  have hg : MeasurableSet {w | C.good a w} := (C.mm _).inter ((MeasurableSet.const _).inter
    ((A.eq (C.point_section ..) (C.point_section ..)).compl.inter (A.eq (C.point_section ..) (C.point_section ..)).compl))
  let s (w : Ω) : E C w := if h : C.good a w then ⟨C.switched a w,C.switched_mem h⟩ else 0
  have h : A.Section (fun w => (s w : F (A:=A) w)) := by
    have h0 : A.Section (fun w => (0 : F (A:=A) w)) := by simpa only [map_zero] using A.qconst 0
    convert A.cond (B := C.good a) hg (C.switched_section a) h0 using 2 with w
    by_cases hw : C.good a w
    · simp only [s,dif_pos hw,if_pos hw]
    · simp only [s,dif_neg hw,if_neg hw]; rfl
  have he : kGain M C a = (fun w => OrderModel30.identify (E C) M w (s w.val)) := by
    funext w; by_cases hw : C.good a w.val
    · rw [kGain,dif_pos hw]; simp only [s,dif_pos hw]
    · rw [kGain,dif_neg hw]; simp only [s,dif_neg hw,map_zero]
  rw [he]; exact OrderModel30.identify_measurable (E C) s (rat_cut C s h) M

/-- A single injective map of the active ambient vector families realizes the
coordinate reanchor, up to concrete nonzero unary factors. On every good
arrow, the true κ-valued coefficient transforms by the SAME factors. -/
theorem semantic (g : Γ) (w : fiber C M) (conn : Connected C (τ g w.val)) :
    ∃ (s : Row Γ → M.1) (f : Plane C M (T.moveF M g w) →ₗ[M.1] Plane C M w),
      (∀i,s i ≠ 0) ∧ Function.Injective f ∧
        (∀i, f (live C (τ g w.val) i) = (coeff C M w (s i)) • live C w.val (addr g i)) ∧
        ∀a : Arrow Γ, C.good a (τ g w.val) → kGain M C (moveArrow g a) w = (s a.right / s a.left)*kGain M C a (T.moveF M g w) := by
  obtain ⟨b,hb,s,hs,hr⟩ := T.factors M g w conn
  refine ⟨s,T.lin M g w b,hs,T.lin_inj M g w hb,?_,?_⟩
  · intro i; by_cases hi : τ g w.val ∈ C.marked i.1
    · have hi' : w.val ∈ C.marked (addr g i).1 := by change w.val ∈ C.marked (g+i.1); rw [T.hm]; exact hi
      simp only [live,if_pos hi,if_pos hi']
      have hb' : b * T.move g w.val (C.gauge i (τ g w.val)) = coeff C M w (s i) * C.gauge (addr g i) w.val := by
        rw [hr i hi]; dsimp only [rate]; field_simp [C.gauge_ne]
      ext c
      let p (w' : Ω) (j : Row Γ) : Fin 3 → F (A:=A) w' := ![C.point j w' 0,C.point j w' 1,1]
      have ep : T.move g w.val (p (τ g w.val) i c) = p w.val (addr g i) c := by
        fin_cases c; exacts [T.hx g w.val i 0,T.hx g w.val i 1,map_one _]
      change b * T.move g w.val (C.gauge i (τ g w.val) * p _ i c) = coeff C M w (s i) * (C.gauge (addr g i) w.val * p _ _ c)
      rw [map_mul,ep,←mul_assoc,hb',mul_assoc]
    · have hi' : w.val ∉ C.marked (addr g i).1 := by change w.val ∉ C.marked (g+i.1); rw [T.hm]; exact hi
      simp only [live,if_neg hi,if_neg hi',map_zero,smul_zero]
  · intro a ha
    apply (coeff C M w).injective
    rw [kGain_val M (T.good_move g w.val ha), map_mul,map_div₀,hr a.right ha.1,hr a.left ha.1, ← T.coeff_move M g w, kGain_val M ha]
    simp only [Coordinates.switched,rate,map_div₀,map_mul,T.weight_move]
    change _ * C.weight (moveArrow g a) w.val / _ = (_ / (_ / _)) / (_ / (_ / _)) * (_ * _ / _)
    change C.gauge (addr g a.left) w.val * _ / C.gauge (addr g a.right) w.val = _
    field_simp [hb,C.gauge_ne]

omit [∀ w,NumberField (E C w)] T in
private theorem sendGood {k V V' I J : Type*} [Field k] [AddCommGroup V] [AddCommGroup V'] [Module k V] [Module k V']
    {p : I→V} {q : J→V'} {d : ℕ} {b : Fin d → I} (hb : OrderModel30.Good (k:=k) p b)
    (j : I≃J) (s : I→k) (hs : ∀i,s i ≠ 0) (f : V →ₗ[k] V') (hi : Function.Injective f) (hf : ∀ i,f (p i) = s i • q (j i)) :
    OrderModel30.Good (k:=k) q (j ∘ b) := by
  have dec (c : Fin d→k) : f (OrderModel30.syn p b c) = OrderModel30.syn q (j ∘ b) (fun i => c i * s (b i)) := by
    simp only [OrderModel30.syn_apply,map_sum,map_smul,hf,smul_smul,Function.comp_apply]
  constructor
  · intro c hc
    let a (i : Fin d) := c i / s (b i)
    have hh (i) : a i * s (b i) = c i := div_mul_cancel₀ _ (hs _)
    have ha := (hb.1 a) (hi (by rw [dec,funext hh,hc,map_zero]))
    exact funext fun i => (div_eq_zero_iff.mp (congrFun ha i)).resolve_right (hs _)
  · intro y; obtain ⟨x,rfl⟩ := j.surjective y
    obtain ⟨c,he⟩ := hb.2 x
    refine ⟨(s x)⁻¹ • fun i => c i * s (b i),?_⟩
    rw [map_smul,←dec,he,hf,inv_smul_smul₀ (hs _)]

private theorem pushDim (conn : ∀w,Connected C w) (g : Γ) (w : fiber C M) {d} (h : T.moveF M g w ∈ dimFiber C M d) : w ∈ dimFiber C M d := by
  obtain ⟨s,f,hs,hi,hv,_⟩ := T.semantic M g w (conn _)
  obtain ⟨b,hb⟩ := h; exact ⟨addr g ∘ b, sendGood (V:=Plane C M (T.moveF M g w)) (V':=Plane C M w) hb (addr g) s hs f hi hv⟩

theorem invariant_dim (conn : ∀w,Connected C w) (undo : ∀g w,τ (-g) (τ g w)=w) (g : Γ) (d : ℕ) :
    T.moveF M g ⁻¹' dimFiber C M d = dimFiber C M d := by
  ext w; constructor
  · exact T.pushDim M conn g w
  · intro hw; apply T.pushDim M conn (-g) (T.moveF M g w)
    simpa only [show T.moveF M (-g) (T.moveF M g w) = w from Subtype.ext (undo g w.val)] using hw

@[reducible] def moveD (conn : ∀ w,Connected C w) (undo : ∀g w,τ (-g) (τ g w)=w) (d : ℕ) (g : Γ)
    (w : dimFiber C M d) : dimFiber C M d := ⟨T.moveF M g w.val,Set.mem_preimage.mp
    (show w.val ∈ T.moveF M g ⁻¹' dimFiber C M d from (T.invariant_dim M conn undo g d).symm ▸ w.property)⟩

end Moves

variable [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- Measurable simultaneous realization in the concrete number-field chart.
`syn` gives the faithful injective decoder into the primary homogeneous space,
so no cap or incidence property is imposed on an accidental real shadow. -/
structure Atlas (d : ℕ) where
  basis : dimFiber C M d → Fin d → Row Γ
  q : Row Γ → dimFiber C M d → Fin d → M.1
  mb : Measurable basis
  mq : ∀ i,Measurable (q i)
  good : ∀ w : dimFiber C M d, OrderModel30.Good (V:=Plane C M w.val) (k:=M.1) (live C w.val.val) (basis w)
  read : ∀ (i : Row Γ) (w : dimFiber C M d),OrderModel30.syn (V:=Plane C M w.val) (live C w.val.val) (basis w) (q i w) = live C w.val.val i

theorem chart (d : ℕ) : Nonempty (Atlas C M d) := by
  let U := dimFiber C M d
  letI : ∀ w : U,Module M.1 (Plane C M w.val) := fun w => pmod C M w.val
  have hh : OrderModel30.BorelRelations (k:=M.1) (A:=fun w : U => Plane C M w.val) (fun w : U => live C w.val.val) :=
    fun n u c => ((relations C M) n u c).preimage measurable_subtype_coe
  obtain ⟨b,q,mb,mq,hb,hq⟩ := hh.chart (fun w => w.property)
  exact ⟨⟨b,q,mb,mq,hb,hq⟩⟩

namespace Atlas
variable {C M} {d : ℕ} (H : Atlas C M d)

/-- The concrete chart has one global invertible reanchor shared by all rows,
and Borel numerical tagged coefficients satisfy the same switching formula. -/
theorem transition {τ : Γ → Ω → Ω} (T : Moves C τ) (conn : ∀w,Moves.Connected C w) (undo : ∀g w,τ (-g) (τ g w)=w)
    (g : Γ) (w : dimFiber C M d) : ∃ (s : Row Γ → M.1) (G : (Fin d → M.1) ≃ₗ[M.1] (Fin d → M.1)),
      (∀ i,s i ≠ 0) ∧ (∀ i,G (H.q i (T.moveD M conn undo d g w)) = s i • H.q (addr g i) w) ∧
      ∀a : Arrow Γ, C.good a (τ g w.val.val) → Moves.kGain M C (moveArrow g a) w.val = (s a.right/s a.left)*Moves.kGain M C a (T.moveF M g w.val) := by
  obtain ⟨s,f,hs,hi,hp,hg⟩ := T.semantic M g w.val (conn _)
  let w' := T.moveD M conn undo d g w
  obtain ⟨G,hG⟩ := OrderModel30.between (V:=Plane C M w'.val) (W:=Plane C M w.val) (H.good w') (H.good w)
    (fun i => H.read i w') (fun i => H.read i w) (addr g) s f hi hp
  exact ⟨s,G,hs,hG,hg⟩

theorem actual_coeff (w : dimFiber C M d) (a : Arrow Γ) (ha : C.good a w.val.val)
    (hd : C.point a.left w.val.val 0 ≠ C.point a.right w.val.val 0)
    (line : (C.point a.left w.val.val 1-C.point a.witness w.val.val 1)*(C.point a.right w.val.val 0-C.point a.witness w.val.val 0)=
      (C.point a.left w.val.val 0-C.point a.witness w.val.val 0)*(C.point a.right w.val.val 1-C.point a.witness w.val.val 1)) :
    ∃z : M.1, z≠0 ∧ H.q a.left w = Moves.kGain M C a w.val • H.q a.right w + z • H.q a.witness w := by
  letI := pmod C M w.val
  letI : SMul M.1 (Plane C M w.val) := (pmod C M w.val).toSMul
  obtain ⟨r,s,he,_,hs,hh⟩ := C.ternary ha hd line
  let φ := OrderModel30.identify (E C) M w.val
  refine ⟨φ s,(map_ne_zero φ).mpr hs,(H.good w).injective ?_⟩
  rw [map_add,map_smul,map_smul,H.read,H.read,H.read]
  simp only [live,show w.val.val ∈ C.marked a.left.1 from ha.1,show w.val.val ∈ C.marked a.right.1 from ha.1,
    show w.val.val ∈ C.marked a.witness.1 from ha.1,if_true]
  change C.ray a.left w.val.val = coeff C M w.val (Moves.kGain M C a w.val) • C.ray a.right w.val.val + coeff C M w.val (φ s) • C.ray a.witness w.val.val
  rw [Moves.kGain_val M ha,←he,show coeff C M w.val (φ s) = s.val from congrArg Subtype.val (φ.symm_apply_apply s)]
  exact hh

/-- Inactive names truly carry zero in the arithmetic chart. -/
theorem idle (w : dimFiber C M d) (u : Row Γ) (hu : w.val.val ∉ C.marked u.1) : H.q u w=0 := by
  apply (H.good w).injective; rw [H.read,map_zero,live,if_neg hu]

end Atlas

section Prob
variable {Ξ : Type*} [MeasurableSpace Ξ]

def law (μ : Measure Ξ) (s : Set Ξ) : Measure s := (μ s)⁻¹ • Measure.comap Subtype.val μ

private theorem law_apply (μ : Measure Ξ) {s : Set Ξ} (hs : MeasurableSet s) (H : Set Ξ) :
    law μ s (Subtype.val ⁻¹' H) = (μ s)⁻¹ * μ (H ∩ s) := by
  rw [law,Measure.smul_apply,(MeasurableEmbedding.subtype_coe hs).comap_apply,Set.image_preimage_eq_inter_range,Subtype.range_val]; rfl

private theorem law_prob (μ : Measure Ξ) [IsFiniteMeasure μ] {s : Set Ξ} (hs : MeasurableSet s) (p : 0 < μ s) : IsProbabilityMeasure (law μ s) := by
  constructor; rw [law,Measure.smul_apply,(MeasurableEmbedding.subtype_coe hs).comap_apply,Set.image_univ,Subtype.range_val]
  exact ENNReal.inv_mul_cancel p.ne' (measure_ne_top _ _)

private theorem law_pos (μ : Measure Ξ) [IsFiniteMeasure μ] {s : Set Ξ} (hs : MeasurableSet s) {H : Set Ξ} (p : 0 < μ (H ∩ s)) :
    0 < law μ s (Subtype.val ⁻¹' H) := by
  rw [law_apply μ hs H]; exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (measure_ne_top _ _)).ne' p.ne'

theorem law_ae (μ : Measure Ξ) {s : Set Ξ} (hs : MeasurableSet s) {p : Ξ→Prop} (hp : ∀ᵐ w ∂μ,p w) : ∀ᵐ w ∂law μ s,p w.val := by
  rw [ae_iff] at hp ⊢; change law μ s (Subtype.val ⁻¹' {w | ¬p w}) = _
  rw [law_apply μ hs, measure_mono_null Set.inter_subset_left hp,mul_zero]

private theorem law_pres (μ : Measure Ξ) {s : Set Ξ} (hs : MeasurableSet s) {f : Ξ→Ξ} (hf : MeasurePreserving f μ μ)
    (hinv : f ⁻¹' s=s) (g : s→s) (h : ∀x,(g x).val=f x.val) : MeasurePreserving g (law μ s) (law μ s) := by
  let π := (Subtype.val : s → Ξ)
  have e : π ∘ g = f ∘ π := funext h
  have mg : Measurable g := (MeasurableEmbedding.subtype_coe hs).measurable_comp_iff.mp (e ▸ hf.measurable.comp measurable_subtype_coe)
  have h0 := hf.restrict_preimage hs; rw [hinv] at h0
  apply MeasurePreserving.smul_measure (μa := Measure.comap π μ) (μb := Measure.comap π μ) _ _
  refine ⟨mg,(MeasurableEmbedding.subtype_coe hs).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe mg,e,← Measure.map_map hf.measurable measurable_subtype_coe,(measurePreserving_subtype_coe hs).map_eq,h0.map_eq]

end Prob

/-- Restrict a law with positive active intensity and finite active row-span to a
single *literal* arithmetic field and finite-rank chart, retaining a positive
incidence probability. Exact measure preservation, not just invariance of a
coordinate signature, holds on the resulting sample space. -/
theorem positive_chart (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Set Ω) (p : 0 < μ H) (hs : ∀ᵐ w ∂μ,HasSeed C w)
    {τ : Γ → Ω → Ω} (inv : ∀g, MeasurePreserving (τ g) μ μ) (T : Moves C τ)
    (conn : ∀w,Moves.Connected C w) (undo : ∀g w,τ (-g) (τ g w)=w) :
    ∃ (K : OrderModel30.Model) (d : ℕ) (ν : Measure (dimFiber C K d)),
      IsProbabilityMeasure ν ∧ 0 < ν {w | w.val.val ∈ H} ∧ Nonempty (Atlas C K d) ∧
      (∀g,MeasurePreserving (T.moveD K conn undo d g) ν ν) ∧
      ∀ {P : Ω→Prop}, (∀ᵐ w ∂μ,P w) → ∀ᵐ w ∂ν,P w.val.val := by
  obtain ⟨K,mf,pf⟩ := model_fiber C μ H p
  let μ' := law μ (fiber C K)
  letI : IsProbabilityMeasure μ' := law_prob μ mf (pf.trans_le (measure_mono Set.inter_subset_right))
  obtain ⟨d,md,pd⟩ := rank_fiber C K μ' (Subtype.val ⁻¹' H) (law_pos μ mf pf) (law_ae μ mf hs)
  let ν := law μ' (dimFiber C K d)
  refine ⟨K,d,ν,law_prob μ' md (pd.trans_le (measure_mono Set.inter_subset_right)),law_pos μ' md pd,chart C K d,?_,fun h => law_ae μ' md (law_ae μ mf h)⟩
  intro g
  have mov : MeasurePreserving (T.moveF K g) μ' μ' := law_pres μ mf (inv g) (T.invariant_model K g) _ (fun _ => rfl)
  exact law_pres μ' md mov (T.invariant_dim K conn undo g d) _ (fun _ => rfl)

end
end Erdos101.ActiveChart8
