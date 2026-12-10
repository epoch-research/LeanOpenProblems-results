import Submission.E101.Field.GaugePoly
import Submission.E101.Linear.BundleField

/-! # The gauge image is a measurable profile membership test

Take the basis in the fixed **coefficient** space, not in a random image.
Its lab columns generate the image even when they are dependent or zero.
For algebra on a single drawing no countability assumption is necessary.
-/

namespace E101.Gauge
open MeasureTheory Matrix Set Submodule
noncomputable section

variable {b : ℕ} {W : Type*}

/-- Constant and time coefficient on every wire; use on the symbol space for
actual affine profiles. A zero feature pads both slots with zero. -/
def profileMap (h v : W → ℝ) (z : W → Vec b) : QPoly b →ₗ[ℝ] (W × Fin 2 → ℝ) where
  toFun P lc := if lc.2 = 0 then P.offset (h lc.1) (z lc.1) else P.slope (h lc.1) (v lc.1) (z lc.1)
  map_add' P Q := by
    funext ⟨l,c⟩; fin_cases c <;> simp [QPoly.offset,QPoly.slope,QPoly.wireL,dotProduct_add] <;> ring
  map_smul' r P := by
    funext ⟨l,c⟩; fin_cases c <;> simp [QPoly.offset,QPoly.slope,QPoly.wireL,dotProduct_smul] <;> ring

@[simp] theorem profileMap_k (h v : W → ℝ) (z : W → Vec b) (P : QPoly b) (l : W) :
    profileMap h v z P (l,0) = P.offset (h l) (z l) := rfl
@[simp] theorem profileMap_a (h v : W → ℝ) (z : W → Vec b) (P : QPoly b) (l : W) :
    profileMap h v z P (l,1) = P.slope (h l) (v l) (z l) := rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite Borel generators, indexed by a basis of the public test space `S`
(e.g. `QPoly.symbolSpace C` on the joint code supports). -/
def generators (S : Submodule ℝ (QPoly b)) (h v : Ω → W → ℝ) (z : Ω → W → Vec b)
    (mh : ∀ l, Measurable (h · l)) (mv : ∀ l, Measurable (v · l)) (mz : ∀ l, Measurable (z · l)) :
    Bundle.Generators Ω (Fin (Module.finrank ℝ S)) (W × Fin 2) where
  col x j := profileMap (h x) (v x) (z x) (Module.finBasis ℝ S j).val
  meas j := by
    rintro ⟨l,c⟩; by_cases hc : c = 0 <;> simp [profileMap,hc,QPoly.offset,QPoly.slope,QPoly.wireL,dotProduct] <;> fun_prop

theorem generators_space (S : Submodule ℝ (QPoly b)) (h v : Ω → W → ℝ) (z : Ω → W → Vec b)
    (mh mv mz) (x : Ω) : (generators S h v z mh mv mz).space x = S.map (profileMap (h x) (v x) (z x)) := by
  let f := (profileMap (h x) (v x) (z x)).domRestrict S
  change span ℝ (range (f ∘ Module.finBasis ℝ S)) = _
  rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, LinearMap.range_domRestrict]

/-- Measurable membership in the *actual image*, not just testing a supplied
polynomial witness. In particular there is no quantified projection of an
arbitrary Borel set here. -/
theorem measurableSet_profile_membership [Countable W] (S : Submodule ℝ (QPoly b))
    (h v : Ω → W → ℝ) (z : Ω → W → Vec b)
    (mh : ∀ l, Measurable (h · l)) (mv : ∀ l, Measurable (v · l)) (mz : ∀ l, Measurable (z · l)) :
    MeasurableSet {p : Ω × (W × Fin 2 → ℝ) | ∃ P ∈ S, profileMap (h p.1) (v p.1) (z p.1) P = p.2} := by
  have H := (generators S h v z mh mv mz).finiteField.graph
  change MeasurableSet {p : Ω × (W × Fin 2 → ℝ) | p.2 ∈ (generators S h v z mh mv mz).space p.1} at H
  simpa only [generators_space,Submodule.mem_map] using H

end
end E101.Gauge
