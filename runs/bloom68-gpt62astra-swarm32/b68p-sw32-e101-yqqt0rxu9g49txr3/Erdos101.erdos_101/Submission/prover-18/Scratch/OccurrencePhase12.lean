import Submission.Scratch.OccurrenceGrid12

/-! # Real translations of grid pictures
The compact product book has a continuous lattice shift. The suspended real action uses
a Haar phase and a carry; it is jointly Borel. We do not claim the floor section is
continuous at its walls, or that translation is an isometry on the compact book metric. -/
noncomputable section
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
namespace Erdos101.OccurrenceGrid
namespace Phase
abbrev T := UnitAddCircle × UnitAddCircle

def u (t : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 t
def originAt (h : ℝ) (t : T) : Plane := (h*u t.1,h*u t.2)
def rot (h : ℝ) (v : Plane) (t : T) : T := (((v.1/h : ℝ) : UnitAddCircle)+t.1, ((v.2/h : ℝ) : UnitAddCircle)+t.2)
def carry (h : ℝ) (v : Plane) (t : T) : Cell := (⌊v.1/h+u t.1⌋,⌊v.2/h+u t.2⌋)

def haar : Measure T := (@AddCircle.haarAddCircle 1 _).prod (@AddCircle.haarAddCircle 1 _)
instance : IsProbabilityMeasure haar := inferInstanceAs (IsProbabilityMeasure (Measure.prod _ _))

theorem measurable_u : Measurable u := measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
theorem u_bounds (t : UnitAddCircle) : u t ∈ Ico 0 1 := by simpa [u] using (AddCircle.equivIco 1 0 t).prop

theorem measurable_originAt (h : ℝ) : Measurable (originAt h) :=
  (measurable_const.mul (measurable_u.comp measurable_fst)).prodMk (measurable_const.mul (measurable_u.comp measurable_snd))

theorem rot_preserving (h : ℝ) (v : Plane) : MeasurePreserving (rot h v) haar haar :=
  (measurePreserving_add_left _ _).prod (measurePreserving_add_left _ _)

theorem continuous_rot (h : ℝ) : Continuous (uncurry (rot h)) := by unfold rot uncurry; fun_prop

theorem measurable_carry (h : ℝ) : Measurable (uncurry (carry h)) := by
  unfold carry uncurry
  apply Measurable.prodMk <;> apply Measurable.floor <;> apply Measurable.add
  all_goals first | fun_prop | apply measurable_u.comp; fun_prop

theorem u_add (x : ℝ) (a : UnitAddCircle) : u ((x : UnitAddCircle)+a) = x + u a - (⌊x+u a⌋ : ℝ) := by
  have he : (x : UnitAddCircle)+a = ((x+u a : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, show ((u a : ℝ):UnitAddCircle) = a from AddCircle.coe_equivIco]
  rw [he, u,AddCircle.coe_equivIco_mk_apply]; simp only [div_one,mul_one]; rfl

theorem originAt_rot {h : ℝ} (hh : h ≠ 0) (v : Plane) (t : T) :
    originAt h (rot h v t) + origin h (carry h v t) = originAt h t + v := by
  ext <;> simp only [originAt,rot,origin,carry,Prod.fst_add,Prod.snd_add,u_add] <;> field_simp <;> ring

theorem origin_injective {h : ℝ} (hh : h ≠ 0) : Injective (origin h) := by
  intro a b hab; apply Prod.ext
  · exact_mod_cast (mul_left_cancel₀ hh (congrArg Prod.fst hab))
  · exact_mod_cast (mul_left_cancel₀ hh (congrArg Prod.snd hab))

@[simp] theorem rot_zero (h : ℝ) (t : T) : rot h 0 t = t := by simp [rot]
theorem rot_add (h : ℝ) (v w : Plane) (t : T) : rot h v (rot h w t) = rot h (v+w) t := by
  ext <;> simp [rot,add_div,add_assoc]

@[simp] theorem carry_zero (h : ℝ) (t : T) : carry h 0 t = 0 := by
  ext <;> simp [carry,Int.floor_eq_iff] <;> exact u_bounds _

theorem carry_add {h : ℝ} (hh : h ≠ 0) (v w : Plane) (t : T) :
    carry h v (rot h w t) + carry h w t = carry h (v+w) t := by
  apply origin_injective hh; rw [origin_add]
  have H₁ := originAt_rot hh w t
  have H₂ := originAt_rot hh v (rot h w t)
  have H₃ := originAt_rot hh (v+w) t
  rw [rot_add] at H₂; abel_nf at *; grind

/-- Generic suspension; `step` reroots a countable picture by whole grid cells. -/
def act {Y : Type*} (h : ℝ) (step : Cell → Y → Y) (v : Plane) (y : T × Y) : T × Y :=
  (rot h v y.1,step (carry h v y.1) y.2)

theorem act_zero {Y : Type*} (h : ℝ) (step : Cell → Y → Y) (hs : ∀ y, step 0 y = y) (y : T × Y) :
    act h step 0 y = y := by simp [act,hs]

theorem act_add {Y : Type*} {h : ℝ} (hh : h ≠ 0) (step : Cell → Y → Y)
    (hs : ∀ z w y, step z (step w y) = step (z+w) y) (v w : Plane) (y : T × Y) :
    act h step v (act h step w y) = act h step (v+w) y := by simp [act,rot_add,hs,carry_add hh]

theorem measurable_act {Y : Type*} [MeasurableSpace Y] (h : ℝ) {step : Cell → Y → Y} (hm : ∀ z, Measurable (step z)) :
    Measurable (uncurry (act h step)) := by
  have H : Measurable (fun p : Plane × (T × Y) => (p.1,p.2.1)) := by fun_prop
  have hs : Measurable (uncurry step) := measurable_from_prod_countable_right hm
  exact ((continuous_rot h).measurable.comp H).prodMk (hs.comp (((measurable_carry h).comp H).prodMk (measurable_snd.comp measurable_snd)))

theorem act_preserving {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    (h : ℝ) {step : Cell → Y → Y} (hm : ∀ z, MeasurePreserving (step z) μ μ) (v : Plane) :
    MeasurePreserving (act h step v) (haar.prod μ) (haar.prod μ) := by
  apply (rot_preserving h v).skew_product (g := fun p y => step (carry h v p) y)
  · exact ((measurable_act h (fun z => (hm z).measurable)).comp measurable_prodMk_left).snd
  · exact ae_of_all _ fun p => (hm (carry h v p)).map_eq

/-- The physical observer map is genuinely an isometry of the physical plane. -/
def observer (v : Plane) : Plane ≃ᵢ Plane := IsometryEquiv.addRight (-v)
@[simp] theorem observer_apply (v p : Plane) : observer v p = p-v := rfl

end Phase
end Erdos101.OccurrenceGrid
