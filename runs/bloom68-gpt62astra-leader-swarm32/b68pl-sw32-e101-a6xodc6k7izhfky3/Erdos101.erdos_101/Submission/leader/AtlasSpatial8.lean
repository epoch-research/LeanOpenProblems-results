import Submission.ActiveChart8
import Submission.SpatialPath15

/-! # The active arithmetic atlas as the spatial web

True row labels are the actual primary points. Cold slots use disjoint occurrence names;
no cold slot can create a link between two true sites. The readout of a true point is
well-defined because equal primaries have the same path gauge and the atlas decoder is
injective. The rank and reachability conclusions below are for `SpatialPath15.Model` itself.
-/
namespace Erdos101.AtlasSpatial8
open ActiveChart8 PrimaryType8 Stencil8 MeasureTheory Set Relation
open scoped Classical BigOperators
noncomputable section

abbrev Site := SpatialPath15.Site
variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
  {A : FieldFamily Ω ι} {C : Coordinates A Site}

abbrev TrueSite (C : Coordinates A Site) (w : Ω) := {x : Site // w ∈ C.marked x}
abbrev Label (A : FieldFamily Ω ι) (w : Ω) := (Fin 2 → F (A := A) w) ⊕ Row Site

/-- The first summand is a primary, not a point of an arbitrary projective rechart.
The second summand remembers the address of an idle slot. -/
def label (C : Coordinates A Site) (w : Ω) (u : Row Site) : Label A w :=
  if w ∈ C.marked u.1 then Sum.inl (C.point u w) else Sum.inr u

omit [Countable ι] in
theorem label_eq_iff (w : Ω) (u v : Row Site) : label C w u = label C w v ↔
    (w ∈ C.marked u.1 ∧ w ∈ C.marked v.1 ∧ C.point u w = C.point v w) ∨
    (w ∉ C.marked u.1 ∧ w ∉ C.marked v.1 ∧ u = v) := by
  by_cases hu : w ∈ C.marked u.1 <;> by_cases hv : w ∈ C.marked v.1 <;> simp [label,hu,hv]

private theorem meas_point_eq (u v : Row Site) :
    MeasurableSet {w | C.point u w = C.point v w} := by
  simp_rw [funext_iff]; rw [Set.ofPred_forall]
  exact .iInter fun _ => A.eq (C.point_section ..) (C.point_section ..)

private theorem meas_label_eq (u v : Row Site) : Measurable (fun w => label C w u = label C w v) := by
  simp_rw [label_eq_iff]
  have h x := measurableSet_setOfPred.mp (C.mm x)
  exact ((h _).and ((h _).and (measurableSet_setOfPred.mp (meas_point_eq u v)))).or
    ((h _).not.and ((h _).not.and measurable_const))

omit [Countable ι] in
private theorem label_move {τ : Site → Ω → Ω} (T : Moves C τ) (g : Site) (w : Ω) (u v : Row Site) :
    label C (τ g w) u = label C (τ g w) v ↔ label C w (addr g u) = label C w (addr g v) := by
  have hm (x : Row Site) : τ g w ∈ C.marked x.1 ↔ w ∈ C.marked (addr g x).1 := by
    change _ ↔ w ∈ C.marked (g+x.1); rw [T.hm]; rfl
  have hp : C.point u (τ g w) = C.point v (τ g w) ↔ C.point (addr g u) w = C.point (addr g v) w := by
    constructor <;> intro h <;> funext k
    · rw [← T.hx, ← T.hx,h]
    · apply (T.move g w).injective; rw [T.hx,T.hx,h]
  simp only [label_eq_iff,hm,hp,(addr g).injective.eq_iff]

omit [Countable ι] in
/-- Compose the actual tagged-arrow lists (an empty list is equality of primaries). -/
private theorem append_reached {w : Ω} {u v t : Row Site}
    (p : C.reached w u v) (q : C.reached w v t) : C.reached w u t := by
  obtain ⟨a,ha⟩ := p; obtain ⟨b,hb⟩ := q
  refine ⟨a++b,?_⟩
  induction a generalizing u with
  | nil => cases b with
    | nil => exact ha.trans hb
    | cons z b => exact ⟨ha.trans hb.1,hb.2⟩
  | cons z a ih => exact ⟨ha.1,ha.2.1,ih ha.2.2⟩

omit [Countable ι] in
private theorem within_site {w : Ω} (x : TrueSite C w)
    (sep : Function.Injective (fun i => C.point (x.val,i) w 0)) (i j : Fin 4) :
    C.reached w (x.val,i) (x.val,j) := by
  by_cases h : i = j
  · subst j; exact ⟨[],rfl⟩
  obtain ⟨k,hki,hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  exact ⟨[⟨x.val,i,j,k⟩],rfl,⟨x.2,h,sep.ne hki.symm,sep.ne hkj.symm⟩,rfl⟩

omit [Countable ι] in
/-- Discharge the *raw* all-row connectivity used by `Atlas.transition` from a single
orbit of genuine retained sites. Separation is needed here only for hopping between two
slots of one mark: a third slot is a valid tag. This uses no line or no-five assumption. -/
theorem trails_of_orbit {L : Type*} (w : Ω) (name : TrueSite C w → Fin 4 → L)
    (sep : ∀ x : TrueSite C w, Function.Injective (fun i => C.point (x.val,i) w 0))
    (same : ∀ x i y j, name x i = name y j → C.point (x.val,i) w = C.point (y.val,j) w)
    (orbit : ∀ x y, ReflTransGen (fun a b => ∃ i j, name a i = name b j) x y) :
    Moves.Connected C w := by
  have lift {x y : TrueSite C w} (hp : ReflTransGen (fun a b => ∃ i j, name a i = name b j) x y) :
      ∀ i j, C.reached w (x.val,i) (y.val,j) := by
    induction hp with
    | refl => exact within_site x (sep x)
    | @tail a b _ hab ih =>
      obtain ⟨k,l,he⟩ := hab; intro i j
      have cross : C.reached w (a.val,k) (b.val,l) := ⟨[],same a k b l he⟩
      exact append_reached (ih i k) (append_reached cross (within_site b (sep b) l j))
  intro u v hu hv
  exact lift (orbit ⟨u.1,hu⟩ ⟨v.1,hv⟩) u.2 v.2

omit [Countable ι] in
/-- Concrete input for a selected component of the old same-slot row graph. The
membership equivalence is the shape returned by `Component15.saturated`. Unlike assuming
connectivity of the new web, this allows the supplied paths to be in the old graph;
saturation forces every prefix endpoint back into the selected mask. -/
theorem trails_of_component (w : Ω) (old : Site → Prop)
    (keep : ∀ x : TrueSite C w, ∀ y, w ∈ C.marked y ↔ old y ∧
      ReflTransGen (fun a b => old a ∧ old b ∧ ∃ i, C.point (a,i) w = C.point (b,i) w) x.val y)
    (sep : ∀ x : TrueSite C w, Function.Injective (fun i => C.point (x.val,i) w 0)) :
    Moves.Connected C w := by
  let name (x : TrueSite C w) (i : Fin 4) := C.point (x.val,i) w
  apply trails_of_orbit w name sep (fun _ _ _ _ h => h)
  intro x y
  let r (a b : Site) := old a ∧ old b ∧ ∃ i, C.point (a,i) w = C.point (b,i) w
  have go {z : Site} (p : ReflTransGen r x.val z) : ∃ hz : w ∈ C.marked z,
      ReflTransGen (fun a b => ∃ i j, name a i = name b j) x ⟨z,hz⟩ := by
    induction p with
    | refl => exact ⟨x.2,.refl⟩
    | @tail a b p ab ih =>
      obtain ⟨ha,hp⟩ := ih
      have hb := (keep x b).mpr ⟨ab.2.1,p.tail ab⟩
      obtain ⟨i,hi⟩ := ab.2.2; exact ⟨hb,hp.tail ⟨i,i,hi⟩⟩
  exact (go ((keep x y).mp y.2).2).choose_spec

variable [∀ w, NumberField (E C w)] {M : OrderModel30.Model} {d : ℕ} (H : Atlas C M d)

-- The same scalar restriction as in `Atlas.good` and `Atlas.read`.
private local instance planeModule (w : fiber C M) : Module M.1 (Plane C M w) :=
  Module.compHom (Plane C M w) (coeff C M w)

/-- At true slots equality of primaries implies literal equality of atlas columns,
not just equality up to a scalar. -/
theorem column_eq_of_point (w : dimFiber C M d) {u v : Row Site}
    (hu : w.val.val ∈ C.marked u.1) (hv : w.val.val ∈ C.marked v.1)
    (h : C.point u w.val.val = C.point v w.val.val) : H.q u w = H.q v w := by
  apply (H.good w).injective
  rw [H.read,H.read]; simp only [live,if_pos hu,if_pos hv,Coordinates.ray,C.gauge_same h,h]

private def pointQ (w : dimFiber C M d) (p : Fin 2 → F (A := A) w.val.val) : Fin d → M.1 :=
  if h : ∃ u : Row Site, w.val.val ∈ C.marked u.1 ∧ C.point u w.val.val = p
  then H.q h.choose w else 0

/-- No measurably chosen representative of the primary label space is necessary. -/
def model : SpatialPath15.Model (dimFiber C M d) M.1 (Fin 4) (fun w => Label A w.val.val) d where
  hot w x := w.val.val ∈ C.marked x
  row w x i := label C w.val.val (x,i)
  q w := Sum.elim (pointQ H w) (fun _ => 0)

/-- All slot readouts, including the idle ones, are exactly those of the supplied atlas. -/
@[simp] theorem q_row (w : dimFiber C M d) (x : Site) (i : Fin 4) :
    (model H).q w ((model H).row w x i) = H.q (x,i) w := by
  by_cases hx : w.val.val ∈ C.marked x
  · have he : ∃ u : Row Site, w.val.val ∈ C.marked u.1 ∧ C.point u w.val.val = C.point (x,i) w.val.val :=
      ⟨(x,i),hx,rfl⟩
    simp only [model,label,if_pos hx,Sum.elim_inl,pointQ,dif_pos he]
    exact column_eq_of_point H w he.choose_spec.1 hx he.choose_spec.2
  · simpa only [model,label,if_neg hx,Sum.elim_inr] using (H.idle w (x,i) hx).symm

/-- Each column used by the web really represents a ray. Its switched homogeneous
lift has nonzero last coordinate, independently of the choice of the arithmetic chart. -/
theorem true_column_ne_zero (w : dimFiber C M d) (x : (model H).Live w) (i : Fin 4) :
    (model H).q w (((model H).web w).row x i) ≠ 0 := by
  change (model H).q w ((model H).row w x.val i) ≠ 0; rw [q_row]
  intro hz
  have e := H.read (x.val,i) w
  rw [hz,map_zero,live,if_pos (show w.val.val ∈ C.marked x.val from x.2)] at e
  have h := congrFun e (2 : Fin 3)
  change 0 = C.gauge (x.val,i) w.val.val * 1 at h
  exact C.gauge_ne _ _ (by simpa using h.symm)

/-- The genuine equality flags on occupied sites, in either direction. -/
theorem true_row_eq_iff (w : dimFiber C M d) (x y : (model H).Live w) (i j : Fin 4) :
    ((model H).web w).row x i = ((model H).web w).row y j ↔
      C.point (x.val,i) w.val.val = C.point (y.val,j) w.val.val := by
  change label C _ _ = label C _ _ ↔ _
  simp only [label_eq_iff,show w.val.val ∈ C.marked x.val from x.2,
    show w.val.val ∈ C.marked y.val from y.2,not_true_eq_false,and_false,false_and,or_false,true_and]

/-- Arbitrary finite-column predicates in the *fixed countable* field are Borel. This
includes every finite independence test and every threshold on a finite matrix rank. -/
theorem finite_test {n : ℕ} (a : Fin n → Row Site) (P : (Fin n → Fin d → M.1) → Prop) :
    Measurable (fun w => P (fun j => (model H).q w ((model H).row w (a j).1 (a j).2))) := by
  simp only [q_row]
  exact (Measurable.of_discrete (f:=P)).comp (measurable_pi_iff.mpr fun j => H.mq (a j))

theorem measTests : (model H).MeasTests := by
  apply SpatialPath15.Model.tests_of_coordinates
  · intro x; exact (measurableSet_setOfPred.mp (C.mm x)).comp (measurable_subtype_coe.comp measurable_subtype_coe)
  · intro x i y j; exact (meas_label_eq (C:=C) (x,i) (y,j)).comp (measurable_subtype_coe.comp measurable_subtype_coe)
  · intro x i; simpa only [q_row] using H.mq (x,i)

/-- A single projectivity with unit scalars for *all* occurrences, oriented as in
`SpatialPath15.Model.covariant_of_rechart`. -/
theorem rechart {τ : Site → Ω → Ω} (T : Moves C τ) (conn : ∀ w, Moves.Connected C w)
    (undo : ∀ g w, τ (-g) (τ g w) = w) (g : Site) (w : dimFiber C M d) :
    let w' := T.moveD M conn undo d g w
    ∃ (G : (Fin d → M.1) ≃ₗ[M.1] (Fin d → M.1)) (s : Site → Fin 4 → M.1ˣ), ∀ x i,
      (model H).q w' ((model H).row w' x i) = s x i • G ((model H).q w ((model H).row w (g+x) i)) := by
  obtain ⟨t,G,ht,hG,_⟩ := H.transition T conn undo g w
  refine ⟨G.symm,fun x i => Units.mk0 (t (x,i)) (ht _),fun x i => ?_⟩
  simp only [q_row]; change H.q (x,i) _ = t (x,i) • G.symm (H.q (addr g (x,i)) w)
  rw [← G.symm_apply_apply (H.q (x,i) (T.moveD M conn undo d g w)),hG,map_smul]

/-- Matrix-unit version in the opposite direction, for the finite-place rechart:
`old translated = unary • (F *ᵥ new)`. This orientation is important for residual normals. -/
theorem matrix_rechart {τ : Site → Ω → Ω} (T : Moves C τ) (conn : ∀ w, Moves.Connected C w)
    (undo : ∀ g w, τ (-g) (τ g w) = w) (g : Site) (w : dimFiber C M d) :
    let w' := T.moveD M conn undo d g w
    (∀ x, (model H).hot w' x ↔ (model H).hot w (g+x)) ∧
      ∃ (F : (Matrix (Fin d) (Fin d) M.1)ˣ) (s : Site → Fin 4 → M.1ˣ), ∀ x i,
        (model H).q w ((model H).row w (g+x) i) =
          s x i • F.val.mulVec ((model H).q w' ((model H).row w' x i)) := by
  constructor
  · intro x; change τ g w.val.val ∈ C.marked x ↔ w.val.val ∈ C.marked (g+x); rw [T.hm]; rfl
  · obtain ⟨t,G,ht,hG,_⟩ := H.transition T conn undo g w
    let F : (Matrix (Fin d) (Fin d) M.1)ˣ :=
      ⟨G.toLinearMap.toMatrix',G.symm.toLinearMap.toMatrix',
        by rw [← LinearMap.toMatrix'_comp]; simp,
        by rw [← LinearMap.toMatrix'_comp]; simp⟩
    refine ⟨F,fun x i => (Units.mk0 (t (x,i)) (ht _))⁻¹,fun x i => ?_⟩
    simp only [q_row]
    change H.q (addr g (x,i)) w = (t (x,i))⁻¹ • G.toLinearMap.toMatrix'.mulVec _
    rw [LinearMap.toMatrix'_mulVec]; change _ = (t (x,i))⁻¹ • G _
    rw [hG,inv_smul_smul₀ (ht _)]

theorem covariant {τ : Site → Ω → Ω} (T : Moves C τ) (conn : ∀ w, Moves.Connected C w)
    (undo : ∀ g w, τ (-g) (τ g w) = w) (g : Site) (w : dimFiber C M d) :
    (model H).Covariant g w (T.moveD M conn undo d g w) := by
  obtain ⟨G,s,h⟩ := rechart H T conn undo g w
  apply (model H).covariant_of_rechart _ _ _ _ _ G s (fun x _ => h x)
  · intro x; change τ g w.val.val ∈ C.marked x ↔ w.val.val ∈ C.marked (g+x); rw [T.hm]; rfl
  · intro x y; exact exists_congr fun i => exists_congr fun j => label_move T g w.val.val (x,i) (y,j)

/-- Full span of the occupied columns only. This works for `d = 0` and even for the
empty active web: the atlas basis expands every column, while idle basis names contribute zero. -/
theorem spanning (w : dimFiber C M d) :
    Submodule.span M.1 {v | ∃ x : (model H).Live w, ∃ i, (model H).q w (((model H).web w).row x i) = v} = ⊤ := by
  let S := Submodule.span M.1 {v | ∃ x : (model H).Live w, ∃ i, (model H).q w (((model H).web w).row x i) = v}
  have mem (u : Row Site) : H.q u w ∈ S := by
    by_cases hu : w.val.val ∈ C.marked u.1
    · exact Submodule.subset_span ⟨⟨u.1,hu⟩,u.2,q_row H w u.1 u.2⟩
    · rw [H.idle w u hu]; exact S.zero_mem
  apply top_unique; intro v _
  have eqv : (∑ j, v j • H.q (H.basis w j) w) = v := by
    let : SMul M.1 (Plane C M w.val) := (planeModule w.val).toSMul
    apply (H.good w).injective
    simp only [map_sum,map_smul,H.read]; exact (OrderModel30.syn_apply ..).symm
  rw [← eqv]; exact S.sum_mem (fun j _ => S.smul_mem (v j) (mem _))

/-- Project an actual tagged list trail to a path *on the subtype of true sites*.
Across-site steps identify literal primary labels. Each within-site arrow is good and
hence its site is marked; no discarded vertex can be used as a bridge. -/
theorem path_of_trail (w : dimFiber C M d) (l : List (Arrow Site)) {u v : Row Site}
    (hu : w.val.val ∈ C.marked u.1) (hv : w.val.val ∈ C.marked v.1) (hl : C.trail w.val.val u l v) :
    ReflTransGen ((model H).web w).linked ⟨u.1,hu⟩ ⟨v.1,hv⟩ := by
  induction l generalizing u with
  | nil => exact .single ⟨u.2,v.2,(true_row_eq_iff H w ⟨u.1,hu⟩ ⟨v.1,hv⟩ ..).mpr hl⟩
  | cons a l ih =>
    have ha : w.val.val ∈ C.marked a.off := hl.2.1.1
    exact .head ⟨u.2,a.src,(true_row_eq_iff H w ⟨u.1,hu⟩ ⟨a.off,ha⟩ ..).mpr hl.1⟩
      (ih (u:=a.right) ha hl.2.2)

theorem connected (w : dimFiber C M d) (hc : Moves.Connected C w.val.val) :
    ∀ x y, ReflTransGen ((model H).web w).linked x y := by
  intro x y; obtain ⟨l,hl⟩ := hc (x.val,0) (y.val,0) x.2 y.2
  exact path_of_trail H w l (u:=(x.val,0)) (v:=(y.val,0)) x.2 y.2 hl

/-- Alternative direct input: a connected overlap orbit of retained row IDs. Only
ID equality ⇒ primary equality is needed here, not a measurable global ID choice. -/
theorem connected_of_orbit {L : Type*} (w : dimFiber C M d) (name : TrueSite C w.val.val → Fin 4 → L)
    (same : ∀ x i y j, name x i = name y j → C.point (x.val,i) w.val.val = C.point (y.val,j) w.val.val)
    (orbit : ∀ x y, ReflTransGen (fun a b => ∃ i j, name a i = name b j) x y) :
    ∀ x y, ReflTransGen ((model H).web w).linked x y := by
  intro x y
  refine ReflTransGen.mono (r := fun a b => ∃ i j, name a i = name b j) ?_ x y (orbit x y)
  rintro a b ⟨i,j,h⟩; exact ⟨i,j,(true_row_eq_iff H w a b i j).mpr (same a i b j h)⟩

section Stationary
open SquareErgodic15 Filter
variable {μ : Measure Ω}

theorem undo_shift (B : ZAction μ) (g : Site) (w : Ω) : B.run (-g) (B.run g w) = w := by
  rw [← B.add_run,add_neg_cancel,B.zero_run]; rfl

/-- Lift the actual action, not merely the invariance of the finite flags. `pres` is
precisely the measure-preservation conclusion of `ActiveChart8.positive_chart`. -/
def action (B : ZAction μ) (T : Moves C B.run) (conn : ∀ w, Moves.Connected C w)
    (ν : Measure (dimFiber C M d))
    (pres : ∀ g, MeasurePreserving (T.moveD M conn (undo_shift B) d g) ν ν) : ZAction ν where
  run := T.moveD M conn (undo_shift B) d
  zero_run := by
    funext w; apply Subtype.ext; apply Subtype.ext
    change B.run 0 w.val.val = w.val.val; rw [B.zero_run]; rfl
  add_run p q w := Subtype.ext (Subtype.ext (B.add_run p q w.val.val))
  preserves := pres

/-- Starting at the original stationary probability law, on a positive arithmetic
chart these are the **actual** input certificates of `SpatialPath15.Model.position`.
The law still transfers almost-sure facts from the original samples. -/
theorem positive_action [IsProbabilityMeasure μ] (B : ZAction μ) (T : Moves C B.run)
    (conn : ∀ w, Moves.Connected C w) (G : Set Ω) (p : 0 < μ G)
    (seed : ∀ᵐ w ∂μ, HasSeed C w) :
    ∃ (K : OrderModel30.Model) (r : ℕ) (ν : Measure (dimFiber C K r)) (H : Atlas C K r) (V : ZAction ν),
      IsProbabilityMeasure ν ∧ 0 < ν {w | w.val.val ∈ G} ∧
      (∀ g w, (V.run g w).val.val = B.run g w.val.val) ∧ (model H).MeasTests ∧
      (∀ g w, (model H).Covariant g w (V.run g w)) ∧
      (∀ w x y, ReflTransGen ((model H).web w).linked x y) ∧
      (∀ w, Submodule.span K.1 {v | ∃ x : (model H).Live w, ∃ i, (model H).q w (((model H).web w).row x i) = v} = ⊤) ∧
      ∀ {P : Ω → Prop}, (∀ᵐ w ∂μ, P w) → ∀ᵐ w ∂ν, P w.val.val := by
  obtain ⟨K,r,ν,hν,hp,⟨H⟩,pres,hAE⟩ := positive_chart C μ G p seed B.preserves T conn (undo_shift B)
  exact ⟨K,r,ν,H,action B T conn ν pres,hν,hp,fun _ _ => rfl,measTests H,
    covariant H T conn (undo_shift B),fun w => connected H w (conn _),spanning H,hAE⟩

/-- Direct consumer of f428. The only input on patches is *its own* sparse mixed-event
bound, not a hyperplane or incidence general-position assumption. -/
theorem position_of_mixed {τ : Site → Ω → Ω} (T : Moves C τ) (conn : ∀ w, Moves.Connected C w)
    (undo : ∀ g w, τ (-g) (τ g w) = w) {ν : Measure (dimFiber C M d)} [IsFiniteMeasure ν]
    (V : ZAction ν) (run : ∀ g w, (V.run g w).val.val = τ g w.val.val)
    (hmix : ∀ᵐ w ∂ν, ∀ t : ℝ, 0 < t → ∀ᶠ R in atTop, ∀ S : Submodule M.1 (Fin d → M.1), S ≠ ⊤ →
      ((((model H).web w).mixedSet ((model H).q w) S ((model H).patch w R)).card : ℝ) ≤ t*(R:ℝ)^2) :
    ∀ᵐ w ∂ν, ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ S : Submodule M.1 (Fin d → M.1), S ≠ ⊤ →
      (((model H).web w).incidence ((model H).q w) S ((model H).patch w R) : ℝ) ≤ ε*(R:ℝ)^2 := by
  apply (model H).position V (measTests H) _ (.of_forall fun w => connected H w (conn _))
    (.of_forall (spanning H)) hmix
  intro g; apply Filter.Eventually.of_forall; intro w
  have h : V.run g w = T.moveD M conn undo d g w := Subtype.ext (Subtype.ext (run g w))
  rw [h]; exact covariant H T conn undo g w

end Stationary

end
end Erdos101.AtlasSpatial8
