import Mathlib
import Submission.HN.O0Law

/-! # O0: invariant laws of proper colorings of the complex algebraic plane

The initial coloring is an arbitrary function, with no measurability hypothesis.
The probability law is on the product measurable space (coinciding here with the
Borel space of the compact product topology), not on the algebraic plane.
-/

open Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace HNFormal.O0

/-- The algebraic numbers as an actual subfield of the complex numbers. -/
abbrev K := ↥(algebraicClosure ℚ ℂ)

instance instCountableK : Countable K := by
  apply Set.countable_coe_iff.mpr
  convert! Algebraic.countable ℚ ℂ using 1
  ext z
  exact mem_algebraicClosure_iff

abbrev Coloring (k : ℕ) := K → Fin k
abbrev UnitK := {u : K // ‖u‖ = 1}

/-- Unit-distance properness, written with a choice of initial endpoint and step. -/
def Proper {k : ℕ} (c : Coloring k) : Prop := ∀ x u : K, ‖u‖ = 1 → c x ≠ c (x+u)

lemma proper_iff_dist {k : ℕ} {c : Coloring k} :
    Proper c ↔ ∀ x y : K, dist x y = 1 → c x ≠ c y := by
  constructor
  · intro h x y hxy
    have hu : ‖y-x‖ = 1 := by simpa only [← dist_eq_norm, dist_comm y x] using hxy
    simpa using h x (y-x) hu
  · intro h x u hu
    apply h x (x+u)
    simpa [dist_eq_norm] using hu

/-- For each unit edge, unequal labels are a closed cylinder (labels are discrete). -/
lemma isClosed_proper (k : ℕ) : IsClosed {c : Coloring k | Proper c} := by
  simp only [Proper, ofPred_forall]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦ ?_
  have h : Continuous (fun d : Coloring k ↦ (d x, d (x+u))) :=
    (continuous_apply x).prodMk (continuous_apply _)
  exact (isClosed_discrete {p : Fin k × Fin k | p.1 ≠ p.2}).preimage h

abbrev ProperSet (k : ℕ) : Set (Coloring k) := {c | Proper c}
abbrev ProperSpace (k : ℕ) := ↥(ProperSet k)

instance instCompactSpaceProperSpace (k : ℕ) : CompactSpace (ProperSpace k) :=
  isCompact_iff_compactSpace.mp (isClosed_proper k).isCompact

/-- Shift the site being observed by `a`. -/
def translate {k : ℕ} (a : K) (c : Coloring k) : Coloring k := fun x ↦ c (x+a)

/-- Multiply the site being observed by `u`. Only norm-one `u` need preserve properness. -/
def rotate {k : ℕ} (u : K) (c : Coloring k) : Coloring k := fun x ↦ c (u*x)

lemma continuous_translate {k : ℕ} (a : K) : Continuous (translate (k := k) a) :=
  continuous_pi fun x ↦ continuous_apply (x+a)

lemma continuous_rotate {k : ℕ} (u : K) : Continuous (rotate (k := k) u) :=
  continuous_pi fun x ↦ continuous_apply (u*x)

lemma Proper.translate {k : ℕ} {c : Coloring k} (hc : Proper c) (a : K) :
    Proper (translate a c) := by
  intro x u hu
  simpa only [HNFormal.O0.translate, add_right_comm x u a] using hc (x+a) u hu

lemma Proper.rotate {k : ℕ} {c : Coloring k} (hc : Proper c) (b : UnitK) :
    Proper (rotate b.val c) := by
  intro x u hu
  simpa only [HNFormal.O0.rotate, mul_add] using hc (b.val*x) (b.val*u) (by simp [norm_mul, b.2, hu])

def transMap (k : ℕ) (a : K) : C(ProperSpace k, ProperSpace k) where
  toFun c := ⟨translate a c.val, c.prop.translate a⟩
  continuous_toFun := ((continuous_translate a).comp continuous_subtype_val).subtype_mk _

def rotMap (k : ℕ) (b : UnitK) : C(ProperSpace k, ProperSpace k) where
  toFun c := ⟨rotate b.val c.val, c.prop.rotate b⟩
  continuous_toFun := ((continuous_rotate b.val).comp continuous_subtype_val).subtype_mk _

/-- A probability law on the compact closed subspace, before forgetting the proof of properness. -/
theorem exists_invariant_on_properSpace {k : ℕ} (c : Coloring k) (hc : Proper c) :
    ∃ μ : ProbabilityMeasure (ProperSpace k),
      (∀ a, MeasurePreserving (transMap k a) (μ : Measure _) μ) ∧
      (∀ b, MeasurePreserving (rotMap k b) (μ : Measure _) μ) := by
  apply exists_invariant_probability_of_normalizes (⟨c, hc⟩ : ProperSpace k)
  · intro a b d
    apply Subtype.ext
    funext x
    change d.val ((x+a)+b) = d.val ((x+b)+a)
    rw [add_right_comm]
  · intro a b d
    apply Subtype.ext
    funext x
    change d.val (b.val*(a.val*x)) = d.val (a.val*(b.val*x))
    rw [mul_left_comm]
  · intro a b
    refine ⟨b.val*a, ?_⟩
    intro d
    apply Subtype.ext
    funext x
    change d.val (b.val*(x+a)) = d.val (b.val*x+b.val*a)
    rw [mul_add]

/-- A convenient record for using the law downstream. -/
structure InvariantProperLaw {k : ℕ} (ν : Measure (Coloring k)) : Prop where
  ae_proper : ∀ᵐ c ∂ν, Proper c
  translation (a : K) : MeasurePreserving (translate a) ν ν
  rotation (u : K) (hu : ‖u‖ = 1) : MeasurePreserving (rotate u) ν ν

theorem exists_invariant_probability {k : ℕ} (c : Coloring k) (hc : Proper c) :
    ∃ ν : ProbabilityMeasure (Coloring k), InvariantProperLaw (ν : Measure (Coloring k)) := by
  obtain ⟨μ, hT, hR⟩ := exists_invariant_on_properSpace c hc
  let v : ProperSpace k → Coloring k := Subtype.val
  have hv : Measurable v := measurable_subtype_coe
  let ν := μ.map hv.aemeasurable
  have hmap : MeasurePreserving v (μ : Measure _) (ν : Measure _) := hv.measurePreserving _
  refine ⟨ν, ⟨?_, fun a ↦ hmap.of_semiconj (hT a) (fun _ ↦ rfl) (continuous_translate a).measurable,
    fun u hu ↦ hmap.of_semiconj (hR ⟨u, hu⟩) (fun _ ↦ rfl) (continuous_rotate u).measurable⟩⟩
  exact (ae_map_iff hv.aemeasurable (isClosed_proper k).measurableSet).mpr
    (Filter.Eventually.of_forall fun d ↦ d.prop)

lemma InvariantProperLaw.unit_null {k : ℕ} {ν : Measure (Coloring k)} (h : InvariantProperLaw ν)
    (x u : K) (hu : ‖u‖ = 1) : ν {d | d x = d (x+u)} = 0 := by
  simpa only [ae_iff, not_not] using h.ae_proper.mono (fun _ hd ↦ hd x u hu)

/-- **O0**, unbundled interface on the full product space. The quantifier order in
`ae_proper` says that almost every coloring is proper on *all* edges at once. -/
theorem exists_invariant_proper_law {k : ℕ} (c : K → Fin k) (hc : Proper c) :
    ∃ ν : Measure (K → Fin k), IsProbabilityMeasure ν ∧ (∀ᵐ d ∂ν, Proper d) ∧
      (∀ x u : K, ‖u‖ = 1 → ν {d | d x = d (x+u)} = 0) ∧
      (∀ a : K, MeasurePreserving (translate a) ν ν) ∧
      (∀ u : K, ‖u‖ = 1 → MeasurePreserving (rotate u) ν ν) := by
  obtain ⟨ν, h⟩ := exists_invariant_probability c hc
  exact ⟨ν, inferInstance, h.ae_proper, h.unit_null, h.translation, h.rotation⟩

end HNFormal.O0
