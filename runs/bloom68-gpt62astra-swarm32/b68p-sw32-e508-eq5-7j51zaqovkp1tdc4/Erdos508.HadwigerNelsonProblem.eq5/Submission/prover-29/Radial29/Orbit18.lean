import Mathlib

/-! Orbit law of (not necessarily measurable) proper finite unit-distance colorings. -/
open Set Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate CompactlySupported
noncomputable section
namespace Orbit18

def properSet (k : ℕ) : Set (ℂ → Fin k) :=
  {c | ∀ x y, ‖x - y‖ = 1 → c x ≠ c y}

lemma isClosed_properSet (k : ℕ) : IsClosed (properSet k) := by
  have he : properSet k = ⋂ (x : ℂ) (y : ℂ) (_h : ‖x-y‖ = 1), {c | c x ≠ c y} := by
    ext c
    simp [properSet]
  rw [he]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_
  let h : (ℂ → Fin k) → Fin k × Fin k := fun c ↦ (c x, c y)
  have hc : Continuous h := (continuous_apply x).prodMk (continuous_apply y)
  exact (isClosed_discrete {w : Fin k × Fin k | w.1 ≠ w.2}).preimage hc

/-- The compact space of proper (unrestricted) colorings, with its Borel measurable structure. -/
def Config (k : ℕ) := properSet k

instance (k : ℕ) : TopologicalSpace (Config k) := inferInstanceAs (TopologicalSpace (properSet k))
instance (k : ℕ) : T2Space (Config k) := inferInstanceAs (T2Space (properSet k))
instance (k : ℕ) : CompactSpace (Config k) := isCompact_iff_compactSpace.mp (isClosed_properSet k).isCompact
instance (k : ℕ) : MeasurableSpace (Config k) := borel _
instance (k : ℕ) : BorelSpace (Config k) := ⟨rfl⟩
instance (k : ℕ) : CoeFun (Config k) (fun _ ↦ ℂ → Fin k) := ⟨Subtype.val⟩

variable {k : ℕ}

@[ext] lemma config_ext {f g : Config k} (h : ∀ x, f x = g x) : f=g := Subtype.ext (funext h)
lemma config_proper (c : Config k) (x y : ℂ) (h : ‖x-y‖=1) : c x ≠ c y := c.property x y h
lemma continuous_color (x : ℂ) : Continuous (fun c : Config k ↦ c x) :=
  (continuous_apply x).comp continuous_subtype_val
@[fun_prop] lemma measurable_color (x : ℂ) : Measurable (fun c : Config k ↦ c x) :=
  (continuous_color x).measurable

/-- Pullback of a coloring by a direct rigid motion. -/
def move (g : Circle × ℂ) (c : Config k) : Config k :=
  ⟨fun x ↦ c ((g.1 : ℂ)*x + g.2), fun x y h ↦ c.property _ _ (by
    rwa [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, Circle.norm_coe, one_mul])⟩

@[simp] lemma move_eval (g : Circle × ℂ) (c : Config k) (x : ℂ) :
    move g c x = c ((g.1 : ℂ)*x + g.2) := rfl

def rightStep (g h : Circle × ℂ) : Circle × ℂ :=
  (g.1 * h.1, (g.1 : ℂ)*h.2 + g.2)

lemma move_comp (g h : Circle × ℂ) (c : Config k) : move h (move g c)=move (rightStep g h) c := by
  ext x
  simp only [move_eval, rightStep, Circle.coe_mul]
  ring_nf

lemma move_id (c : Config k) : move (1,0) c = c := by ext x; simp
def backward (g : Circle × ℂ) : Circle × ℂ := (g.1⁻¹,-((g.1⁻¹ : Circle) : ℂ)*g.2)

lemma move_left_inv (g : Circle × ℂ) (c : Config k) : move (backward g) (move g c) = c := by
  rw [move_comp]; convert move_id c using 2
  apply Prod.ext
  · simp [rightStep, backward]
  · change (g.1:ℂ)*(-((g.1⁻¹:Circle):ℂ)*g.2) + g.2 = 0
    simp [Circle.coe_inv, Circle.coe_ne_zero]

lemma move_right_inv (g : Circle × ℂ) (c : Config k) : move g (move (backward g) c) = c := by
  rw [move_comp]; convert move_id c using 2
  apply Prod.ext <;> simp [rightStep, backward]

lemma continuous_move (g : Circle × ℂ) : Continuous (move (k:=k) g) := by
  exact Continuous.subtype_mk (continuous_pi fun x ↦ continuous_color _) _

def moveHomeo (g : Circle × ℂ) : Config k ≃ₜ Config k where
  toFun := move g
  invFun := move (backward g)
  left_inv := move_left_inv g
  right_inv := move_right_inv g
  continuous_toFun := continuous_move g
  continuous_invFun := continuous_move _

/-- A countably additive invariant color law. -/
structure Law (k : ℕ) where
  μ : Measure (Config k)
  isProb : IsProbabilityMeasure μ
  invariant (g : Circle × ℂ) : MeasurePreserving (move g) μ μ
attribute [instance] Law.isProb

abbrev Frame := Circle × ℂ

def Bdd (f : Frame → ℝ) : Prop := ∃ M : ℝ, ∀ g, |f g| ≤ M

structure FrameMean where
  app : (Frame → ℝ) → ℝ
  add (f h : Frame → ℝ) : Bdd f → Bdd h → app (f+h) = app f + app h
  smul (a : ℝ) (f : Frame → ℝ) : Bdd f → app (a • f) = a * app f
  mono (f h : Frame → ℝ) : Bdd f → Bdd h → (∀g, f g ≤ h g) → app f ≤ app h
  one : app 1=1
  inv (g : Frame) (f : Frame → ℝ) : Bdd f → app (fun h ↦ f (rightStep h g)) = app f

variable (A : FrameMean) (base : Config k)

def observe (f : C_c(Config k, ℝ)) (g : Frame) := f (move g base)

lemma bdd_observe (f : C_c(Config k, ℝ)) : Bdd (observe base f) := by
  have hc : IsCompact (Set.range (fun x : Config k ↦ |f x|)) :=
    isCompact_range f.continuous.abs
  obtain ⟨m,hm⟩ := hc.bddAbove
  exact ⟨m, fun g ↦ hm ⟨move g base,rfl⟩⟩

def expectation : C_c(Config k, ℝ) →ₚ[ℝ] ℝ where
  toFun f := A.app (observe base f)
  map_add' _f _h := A.add _ _ (bdd_observe _ _) (bdd_observe _ _)
  map_smul' a _f := A.smul a _ (bdd_observe _ _)
  monotone' _f _h hh := A.mono _ _ (bdd_observe _ _) (bdd_observe _ _) (fun g ↦ hh (move g base))

def rawLaw : Measure (Config k) := RealRMK.rieszMeasure (expectation A base)

instance : (rawLaw A base).Regular := inferInstanceAs (RealRMK.rieszMeasure _).Regular
instance : IsFiniteMeasure (rawLaw A base) := inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure _))

lemma integral_rawLaw (f : C_c(Config k, ℝ)) :
    ∫ x, f x ∂(rawLaw A base) = A.app (observe base f) :=
  RealRMK.integral_rieszMeasure (expectation A base) f

instance : IsProbabilityMeasure (rawLaw A base) := by
  constructor
  let o : C_c(Config k, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
  have ht := integral_rawLaw A base o
  have ht' : ∫ _ : Config k, (1:ℝ) ∂rawLaw A base = 1 := ht.trans A.one
  simpa [measureReal_def] using congrArg ENNReal.ofReal ht'

def pullObs (g : Frame) (f : C_c(Config k, ℝ)) : C_c(Config k, ℝ) where
  toFun c := f (move g c)
  continuous_toFun := f.continuous.comp (continuous_move _)
  hasCompactSupport' := .of_compactSpace _

lemma rawLaw_invariant (g : Frame) : MeasurePreserving (move g) (rawLaw A base) (rawLaw A base) := by
  refine ⟨(continuous_move _).measurable,?_⟩
  let : ((rawLaw A base).map (move g)).Regular := Measure.Regular.map (moveHomeo g)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_map (continuous_move g).aemeasurable (f := fun x => f x) (by fun_prop)]
  change (∫ x, pullObs g f x ∂rawLaw A base) = _
  rw [integral_rawLaw,integral_rawLaw]
  convert A.inv g (observe base f) (bdd_observe base f) using 1
  congr 1
  funext h
  change f (move g (move h base)) = f (move (rightStep h g) base)
  rw [move_comp]

def lawOfMean : Law k := ⟨rawLaw A base, inferInstance, rawLaw_invariant A base⟩

end Orbit18
