import Submission.HN.Rigidity
import Submission.HN.MomentDual
import Submission.HN.MomentRestriction

/-! # Measurable dyadic lifts on the actual discrete-algebraic-plane dual

The subgroup is `HNAudit.dyadicLiftSubgroup`, not an auxiliary subgroup or a
support hypothesis. On its full event the compatible real lift is unique. We
totalize the resulting random additive form by zero on the invariant complement.
-/
namespace HNFormal
open HNAudit MeasureTheory Set
noncomputable section

/-- Encode a real number by all its dyadic divisions in turns modulo one. -/
def archCode (c : ℝ) (m : ℕ) : UnitAddCircle := ↑(c / 2^m)

/-- Two distinct reals cannot have the same whole sequence of dyadic phases. -/
theorem archCode_injective : Function.Injective archCode := by
  intro c d h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2 * max |c| |d|) (one_lt_two : (1:ℝ) < 2)
  have hp : (0:ℝ) < 2^n := by positivity
  have small (t : ℝ) (ht : |t| ≤ max |c| |d|) : t/2^n ∈ Ico (-(1/2):ℝ) (-(1/2)+1) := by
    constructor
    · apply (le_div_iff₀ hp).mpr
      linarith [neg_abs_le t]
    · apply (div_lt_iff₀ hp).mpr
      linarith [le_abs_self t]
  exact (div_left_inj' hp.ne').mp ((AddCircle.coe_eq_coe_iff_of_mem_Ico
    (small c (le_max_left ..)) (small d (le_max_right ..))).mp (congrFun h n))

/-- In particular one can recover a lift measurably on the image, although it
need not be recoverable by a continuous inverse on the whole dyadic solenoid. -/
theorem archCode_measurableEmbedding : MeasurableEmbedding archCode := by
  apply Measurable.measurableEmbedding _ archCode_injective
  exact measurable_pi_lambda _ (fun n => (AddCircle.continuous_mk' (1:ℝ)).measurable.comp
    (measurable_id.div_const _))

namespace MomentDual

/-- The lift subgroup of a character in the actual dual. -/
abbrev liftGroup (f : MomentDual) : AddSubgroup A := dyadicLiftSubgroup f.toCharacter

theorem measurableSet_mem_liftGroup (z : A) : MeasurableSet {f : MomentDual | z ∈ f.liftGroup} :=
  measurableSet_mem_dyadicLiftSubgroup toCharacter measurable_eval z

theorem measurable_liftGroup : Measurable fun f : MomentDual => (f.liftGroup : Set A) :=
  measurable_set_iff.mpr fun z => measurableSet_setOfPred.mp (measurableSet_mem_liftGroup z)

theorem mem_liftGroup_rotate (f : MomentDual) (u z : A) :
    z ∈ (rotate u f).liftGroup ↔ z*u ∈ f.liftGroup := by
  change (∃ c : ℝ, ∀ n : ℕ, archCode c n = f.val ((z / 2^n)*u)) ↔
    (∃ c : ℝ, ∀ n : ℕ, archCode c n = f.val ((z*u) / 2^n))
  simp only [div_mul_eq_mul_div]

theorem rotationInvariant_liftGroup {μ : Measure MomentDual}
    (hi : ∀ u : A, ‖(u:ℂ)‖ = 1 → μ.map (rotate u) = μ) : RotationInvariant μ liftGroup := by
  intro u hu
  have he : (fun f : MomentDual => {z : A | u*z ∈ f.liftGroup}) =
      (fun f : MomentDual => (f.liftGroup : Set A)) ∘ rotate u := by
    funext f; ext z; exact (mul_comm u z ▸ mem_liftGroup_rotate f u z).symm
  rw [he, ← Measure.map_map measurable_liftGroup (measurable_rotate u), hi u hu]

/-- Joint membership invariance feeds directly into the proved subgroup theorem. -/
theorem ae_liftGroup_bot_or_top (μ : Measure MomentDual) [IsFiniteMeasure μ]
    (hi : ∀ u : A, ‖(u:ℂ)‖ = 1 → μ.map (rotate u) = μ) :
    ∀ᵐ f ∂μ, f.liftGroup = ⊥ ∨ f.liftGroup = ⊤ :=
  subgroup_rigidity μ liftGroup measurableSet_mem_liftGroup (rotationInvariant_liftGroup hi)

theorem measurableSet_liftGroup_top : MeasurableSet {f : MomentDual | f.liftGroup = ⊤} := by
  simp_rw [AddSubgroup.eq_top_iff', ofPred_forall]
  exact MeasurableSet.iInter measurableSet_mem_liftGroup

theorem liftGroup_rotate_top_iff (f : MomentDual) {u : A} (hu : u ≠ 0) :
    (rotate u f).liftGroup = ⊤ ↔ f.liftGroup = ⊤ := by
  simp only [AddSubgroup.eq_top_iff', mem_liftGroup_rotate]
  exact ⟨fun h z => by simpa only [div_mul_cancel₀ _ hu] using h (z/u), fun h z => h _⟩

/-- The unique value on the full event; use zero elsewhere, *for all sites at once*,
so the totalized form remains everywhere additive and equivariant. -/
def liftValue (f : MomentDual) (a : A) : ℝ := by
  classical
  exact if h : f.liftGroup = ⊤ then
    (show ∃ c : ℝ, ∀ n, archCode c n = f.val (a/2^n) from f.liftGroup.eq_top_iff'.mp h a).choose
    else 0

theorem archCode_liftValue (f : MomentDual) (h : f.liftGroup = ⊤) (a : A) (n : ℕ) :
    archCode (f.liftValue a) n = f.val (a/2^n) := by
  rw [liftValue, dif_pos h]
  exact (show ∃ c : ℝ, ∀ m, archCode c m = f.val (a/2^m) from f.liftGroup.eq_top_iff'.mp h a).choose_spec n

theorem liftValue_unique (f : MomentDual) (h : f.liftGroup = ⊤) (a : A) {c : ℝ}
    (hc : ∀ n, archCode c n = f.val (a/2^n)) : f.liftValue a = c :=
  archCode_injective (funext fun n => (archCode_liftValue f h a n).trans (hc n).symm)

theorem measurable_liftValue (a : A) : Measurable fun f : MomentDual => f.liftValue a := by
  classical
  apply archCode_measurableEmbedding.measurable_comp_iff.mp
  apply measurable_pi_lambda; intro n
  have e (f : MomentDual) : archCode (f.liftValue a) n =
      if f.liftGroup = ⊤ then f.val (a/2^n) else 0 := by
    split_ifs with h
    · exact archCode_liftValue f h a n
    · simp [liftValue,h,archCode]
  simpa only [Function.comp_apply, e] using! (Measurable.ite measurableSet_liftGroup_top
    (show Measurable (fun f : MomentDual => f.val (a/2^n)) from measurable_eval _) measurable_const :
      Measurable fun f : MomentDual => if f.liftGroup = ⊤ then f.val (a/2^n) else 0)

/-- The real additive form obtained from all the compatible dyadic lifts. -/
def liftForm (f : MomentDual) : A →+ ℝ where
  toFun := f.liftValue
  map_zero' := by
    by_cases h : f.liftGroup = ⊤
    · apply liftValue_unique f h
      simp [archCode, f.property.1]
    · simp [liftValue,h]
  map_add' := by
    intro a b
    by_cases h : f.liftGroup = ⊤
    · apply liftValue_unique f h
      intro n
      change (↑((f.liftValue a + f.liftValue b)/2^n) : UnitAddCircle) = _
      rw [add_div, AddCircle.coe_add, add_div, f.property.2]
      exact congrArg₂ (·+·) (archCode_liftValue f h a n) (archCode_liftValue f h b n)
    · simp [liftValue,h]

theorem coe_liftForm_of_top (f : MomentDual) (h : f.liftGroup = ⊤) (a : A) :
    ((f.liftForm a : ℝ) : UnitAddCircle) = f.val a := by
  change ((f.liftValue a : ℝ) : UnitAddCircle) = f.val a
  simpa only [archCode, pow_zero, div_one] using archCode_liftValue f h a 0

/-- Simultaneous measurability in the countable product of all real coordinates. -/
theorem measurable_liftForm : Measurable (fun f : MomentDual => fun a : A => f.liftForm a) :=
  measurable_pi_lambda _ measurable_liftValue

private theorem archCode_of_real_lift (f : MomentDual) (L : A →+ ℝ)
    (hL : ∀ a : A, ((L a : ℝ) : UnitAddCircle) = f.val a) (a : A) (n : ℕ) :
    archCode (L a) n = f.val (a/2^n) := by
  have he : L (a/2^n) = L a / 2^n := by
    simpa only [smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul] using
      map_inv_natCast_smul L A ℝ (2^n) a
  simpa only [archCode,he] using hL (a/2^n)

theorem liftGroup_top_of_real_lift (f : MomentDual) (L : A →+ ℝ)
    (hL : ∀ a : A, ((L a : ℝ) : UnitAddCircle) = f.val a) : f.liftGroup = ⊤ :=
  f.liftGroup.eq_top_iff'.mpr fun a => ⟨L a, archCode_of_real_lift f L hL a⟩

/-- Pointwise characterization of the full branch. Even among *all* abstract
additive real lifts (not just continuous ones), the lift is unique. -/
theorem liftGroup_top_iff_existsUnique_real_lift (f : MomentDual) :
    f.liftGroup = ⊤ ↔ ∃! L : A →+ ℝ, ∀ a : A, ((L a : ℝ) : UnitAddCircle) = f.val a := by
  constructor
  · intro h
    refine ⟨f.liftForm, coe_liftForm_of_top f h, fun L hL => ?_⟩
    ext a; exact (liftValue_unique f h a (archCode_of_real_lift f L hL a)).symm
  · rintro ⟨L,hL,_⟩
    exact liftGroup_top_of_real_lift f L hL

theorem liftForm_rotate (f : MomentDual) {u : A} (hu : u ≠ 0) (a : A) :
    (rotate u f).liftForm a = f.liftForm (a*u) := by
  have he := liftGroup_rotate_top_iff f hu
  by_cases h : f.liftGroup = ⊤
  · apply liftValue_unique _ (he.mpr h)
    intro n
    change archCode (f.liftValue (a*u)) n = f.val ((a/2^n)*u)
    simpa only [div_mul_eq_mul_div] using archCode_liftValue f h (a*u) n
  · change (rotate u f).liftValue a = f.liftValue (a*u)
    simp [liftValue,h,he]

/-- The whole law of the real form, not just an individual dyadic phase, is stationary. -/
theorem liftForm_stationary {μ : Measure MomentDual}
    (hi : ∀ u : A, ‖(u:ℂ)‖ = 1 → μ.map (rotate u) = μ) (u : A) (hu : ‖(u:ℂ)‖ = 1) :
    μ.map (fun f : MomentDual => fun a : A => f.liftForm (a*u)) =
      μ.map (fun f : MomentDual => fun a : A => f.liftForm a) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have he : (fun f : MomentDual => fun a : A => f.liftForm (a*u)) =
      (fun f : MomentDual => fun a : A => f.liftForm a) ∘ rotate u := by
    funext f a; exact (liftForm_rotate f hu0 a).symm
  rw [he, ← Measure.map_map measurable_liftForm (measurable_rotate u), hi u hu]

end MomentDual
end
end HNFormal
