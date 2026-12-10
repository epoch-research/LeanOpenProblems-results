import Submission.TwinBootstrap104

/-! Finite output from three simultaneous polynomial supports on actual twinned marks.
Both branches keep the original sites as indices. Only the physical center and the
third primary change in the opposite branch. -/

namespace Erdos104.SupportBootstrap
open Finset TwinTransfer
open scoped EuclideanGeometry
noncomputable section

/-- Pointwise tail of `ThreeEstimate`: this is the hypothesis available at `n` after
specializing `ThreeEstimate` at `D, k` and passing its eventual threshold. -/
abbrev ThreeEstimateAt (D k n : ℕ) : Prop :=
  ∀ M : Array, Size M n → ∀ F : Fin 3 → Poly, (∀ i, Good D (F i)) →
    (∀ i, All M i (F i)) → k * M.sites.card ≤ n ^ 2

/-- One polynomial per role, shared by all actual sites in `S`. The tests are in
ordinary real coordinates, not in split coordinates or at a projected label. -/
def ThreeSupportedOn (D : ℕ) (S : Finset ℝ²) (p : Fin 3 → ℝ² → ℝ²) : Prop :=
  ∃ F : Fin 3 → Poly, (∀ i, Good D (F i)) ∧
    ∀ i q, q ∈ S → MvPolynomial.eval ![(p i q) 0, (p i q) 1] (F i) = 0

/-- Transport the marked domain through `toPlane.symm`. The role functions and the
injective physical center `o` are all evaluated at the same original site. -/
theorem bound_three_on {D k n : ℕ} (H : ThreeEstimateAt D k n)
    (S : Finset ℝ²) (o : ℝ² → ℝ²) (p : Fin 3 → ℝ² → ℝ²)
    (hi : Set.InjOn o (↑S : Set ℝ²)) (hp : ∀ q ∈ S, Function.Injective (p · q))
    (hu : ∀ i q, q ∈ S → dist (o q) (p i q) = 1)
    (hsize : ∀ i, (S.image (p i)).card ≤ n) (hsupp : ThreeSupportedOn D S p) :
    k * S.card ≤ n ^ 2 := by
  classical
  let e := toPlane.symm
  let T := S.map e.toEmbedding
  have source {x : Pt} (hx : x ∈ T) : toPlane x ∈ S :=
    (mem_map_equiv (f := toPlane.symm)).mp hx
  let M : Array := {
    sites := T
    center := fun x => e (o (toPlane x))
    p := fun i x => e (p i (toPlane x))
    center_inj := by
      intro x hx y hy h
      exact toPlane.injective (hi (source hx) (source hy) (e.injective h))
    proper := fun x hx => e.injective.comp (hp (toPlane x) (source hx))
    unit := fun i x hx => (inc_coords_iff _ _).2 (hu i (toPlane x) (source hx)) }
  have size : Size M n := by
    intro i
    have sub : M.sites.image (M.p i) ⊆ (S.image (p i)).map e.toEmbedding := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_map_of_mem _ (mem_image_of_mem (p i) (source hx))
    exact (card_le_card sub).trans (by simpa only [card_map] using hsize i)
  obtain ⟨F, hF, van⟩ := hsupp
  have allOn : ∀ i, All M i (F i) := fun i x hx => van i (toPlane x) (source hx)
  simpa only [M, T, card_map] using H M size F hF allOn

private lemma injective_three {α : Type*} {f : Fin 3 → α}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) : Function.Injective f := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h01 h).elim | exact (h02 h).elim | exact (h12 h).elim
    | exact (h01 h.symm).elim | exact (h02 h.symm).elim | exact (h12 h.symm).elim

/-- Three simultaneous supports for `a,b,c` at the sites `q ∈ S`. -/
theorem bound_three_abc {D k n : ℕ} (H : ThreeEstimateAt D k n)
    (m : CleanTwin.Marks) (hn : m.Budget n) (proper : m.Proper)
    {S : Finset ℝ²} (hS : S ⊆ m.sites) (hsupp : ThreeSupportedOn D S ![m.a, m.b, m.c]) :
    k * S.card ≤ n ^ 2 := by
  have cap := hn.restrict hS
  refine bound_three_on H S id ![m.a, m.b, m.c] Function.injective_id.injOn ?_ ?_ ?_ hsupp
  · intro q hq
    exact injective_three (m.ab_ne q (hS hq)) (proper q (hS hq)).1 (proper q (hS hq)).2
  · intro i q hq; fin_cases i
    · exact m.unit_a q (hS hq)
    · exact (dist_comm ..).trans (m.unit_b q (hS hq))
    · exact m.unit_c q (hS hq)
  · intro i; fin_cases i
    · exact cap.1
    · exact cap.2.1
    · exact cap.2.2

/-- Three simultaneous supports for `a,b,twin(c)`. The opposite is a center map
on the original sites, not a reindexing by a chosen inverse. The twin itself need
not be injective; its labels are charged to the original distinct `c` labels. -/
theorem bound_three_ab_twin {D k n : ℕ} (H : ThreeEstimateAt D k n)
    (m : CleanTwin.Marks) (hn : m.Budget n) {S : Finset ℝ²} (hS : S ⊆ m.sites)
    (hi : Set.InjOn (fun q => m.a q + m.b q - q) (↑S : Set ℝ²))
    (hd : ∀ q ∈ S, m.a q ≠ m.twin (m.c q) ∧ m.b q ≠ m.twin (m.c q))
    (hsupp : ThreeSupportedOn D S ![m.a, m.b, m.twin ∘ m.c]) : k * S.card ≤ n ^ 2 := by
  have cap := hn.restrict hS
  refine bound_three_on H S _ ![m.a, m.b, m.twin ∘ m.c] hi ?_ ?_ ?_ hsupp
  · intro q hq
    exact injective_three (m.ab_ne q (hS hq)) (hd q hq).1 (hd q hq).2
  · intro i q hq; fin_cases i
    · change dist (m.a q + m.b q - q) (m.a q) = 1
      rw [dist_eq_norm, show m.a q + m.b q - q - m.a q = m.b q - q by abel, ← dist_eq_norm]
      exact m.unit_b q (hS hq)
    · change dist (m.a q + m.b q - q) (m.b q) = 1
      rw [dist_eq_norm, show m.a q + m.b q - q - m.b q = m.a q - q by abel, ← dist_eq_norm]
      exact (dist_comm ..).trans (m.unit_a q (hS hq))
    · exact m.unit_twin q (hS hq)
  · intro i; fin_cases i
    · exact cap.1
    · exact cap.2.1
    · change (S.image (m.twin ∘ m.c)).card ≤ n
      rw [← image_image]
      exact card_image_le.trans cap.2.2

end
end Erdos104.SupportBootstrap
