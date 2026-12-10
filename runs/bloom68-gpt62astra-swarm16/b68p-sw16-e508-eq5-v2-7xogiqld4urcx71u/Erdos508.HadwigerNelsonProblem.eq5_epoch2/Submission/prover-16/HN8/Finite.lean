import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.UnitDistancePlaneGraph
import Submission.HN13Join

/-!
# A transverse finite unit-distance obstruction

The close-circles theorem is an explicit input, in either its complex or its
Euclidean-plane formulation. Delete the three points `0, 2*a, 2*b` before
asking for its finite obstruction. On the remaining unit circles, every
incidence with either unit center is transverse.
-/

namespace HN8

open Set
open scoped ComplexConjugate

/-- The complex form of the close-circles input. The finite set is chosen
*before* the coloring. This is the type of `@R16Circles.finite_obstruction_complex`
after unfolding its three predicates. -/
def CloseCircleObstruction : Prop :=
  ∀ {a b : ℂ}, (0 < dist a b ∧ dist a b < 1 / 8) → ∀ {P : Set ℂ}, P.Finite →
    ∃ S : Set ℂ, S.Finite ∧ S ⊆ (Metric.sphere a 1 ∪ Metric.sphere b 1) \ P ∧
      ∀ f : ℂ → Fin 2, ¬ (∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → dist x y = 1 → f x ≠ f y)

/-- The same input using the original unit-distance graph on `EuclideanSpace`.
This is the type of `@R16Circles.exists_finite_nonbipartite_two_circles`. -/
def PlaneCloseCircleObstruction : Prop :=
  ∀ {a b : EuclideanSpace ℝ (Fin 2)}, 0 < dist a b → dist a b < 1 / 8 →
    ∀ {P : Set (EuclideanSpace ℝ (Fin 2))}, P.Finite →
      ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite ∧
        S ⊆ (Metric.sphere a 1 ∪ Metric.sphere b 1) \ P ∧
        ¬ (SimpleGraph.UnitDistancePlaneGraph S).IsBipartite

/-- Transport the graph version to the complex plane using the standard
real-linear isometry. No graph compactness or extension of a plane coloring is needed. -/
theorem closeCircleObstruction_of_plane (H : PlaneCloseCircleObstruction) :
    CloseCircleObstruction := by
  intro a b hd P hP
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨S, hS, hsub, hbad⟩ := H (a := e a) (b := e b)
    (by simpa only [e.dist_map] using hd.1) (by simpa only [e.dist_map] using hd.2)
    (P := e '' P) (hP.image _)
  refine ⟨e.symm '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hrim, hclean⟩ := hsub hv
    have he (c : ℂ) : dist (e.symm v) c = dist v (e c) := by
      rw [← e.dist_map (e.symm v) c, e.apply_symm_apply]
    refine ⟨?_, fun hp ↦ hclean ⟨_, hp, e.apply_symm_apply _⟩⟩
    rcases hrim with ha | hb
    · exact Or.inl (Metric.mem_sphere.mpr ((he a).trans (Metric.mem_sphere.mp ha)))
    · exact Or.inr (Metric.mem_sphere.mpr ((he b).trans (Metric.mem_sphere.mp hb)))
  · intro f hf
    apply hbad
    refine ⟨SimpleGraph.Coloring.mk (fun w : S ↦ f (e.symm w.val)) ?_⟩
    intro x y hxy
    exact hf (mem_image_of_mem _ x.property) (mem_image_of_mem _ y.property)
      ((e.symm.dist_map x.val y.val).trans (show dist x.val y.val = 1 from hxy))

/-- Properness of a label assignment on the *finite vertex type* `W`, with
edges exactly the unit chords. -/
def FinUnitProper (W : Finset ℂ) {κ : Type*} (f : W → κ) : Prop :=
  ∀ w v : W, ‖(w : ℂ) - (v : ℂ)‖ = 1 → f w ≠ f v

/-- On the unit circle about a unit center `c`, the only radial incidences
are at the two endpoints of the diameter through the origin: `0` and `2*c`. -/
theorem im_mul_conj_ne_zero_of_ne_endpoints {w c : ℂ} (hc : ‖c‖ = 1)
    (hd : ‖w - c‖ = 1) (h0 : w ≠ 0) (h2 : w ≠ 2 * c) : (w * conj c).im ≠ 0 := by
  intro him
  let r := (w * conj c).re
  have hreal : w * conj c = (r : ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using him)
  have hw : w = (r : ℂ) * c := by rw [← hreal, mul_assoc, Complex.conj_mul', hc]; simp
  have hr : |r - 1| = 1 := calc
    |r - 1| = ‖((r - 1 : ℝ) : ℂ) * c‖ := by rw [norm_mul, hc, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖w - c‖ := by rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, ← hw]
    _ = 1 := hd
  rcases eq_or_eq_neg_of_abs_eq hr with h | h
  · exact h2 (by simpa only [show r = 2 by linarith, Complex.ofReal_ofNat] using hw)
  · exact h0 (by simpa only [show r = 0 by linarith, Complex.ofReal_zero, zero_mul] using hw)

/-- A small positive angular separation gives a nonzero chord in the range
of the close-circles theorem. -/
theorem small_chord_one_exp {t : ℝ} (ht : 0 < t) (ht16 : t < 1 / 16) :
    0 < dist (1 : ℂ) (Circle.exp t : ℂ) ∧ dist (1 : ℂ) (Circle.exp t : ℂ) < 1 / 8 := by
  have ht' : 0 < t / 2 := by positivity
  have hs := Real.sin_pos_of_pos_of_lt_pi ht' (by linarith [Real.two_le_pi])
  rw [dist_comm (1 : ℂ), Complex.dist_eq, Circle.coe_exp, mul_comm (t : ℂ) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_of_pos (mul_pos two_pos hs)]
  exact ⟨mul_pos two_pos hs, by linarith [Real.sin_le ht'.le]⟩

/-- Pack the finite obstruction for two close *unit* centers. No vertex or
incidence depends on the eventual `Fin 2` assignment. -/
theorem exists_transverse_finset_of_centers (H0 : CloseCircleObstruction) {a b : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : 0 < dist a b ∧ dist a b < 1 / 8) :
    ∃ W : Finset ℂ,
      (∀ w : W, ∃ c ∈ ({a, b} : Set ℂ), ‖(w : ℂ) - c‖ = 1 ∧ ((w : ℂ) * conj c).im ≠ 0) ∧
      ∀ f : W → Fin 2, ¬ FinUnitProper W f := by
  classical
  let P : Set ℂ := {0, 2 * a, 2 * b}
  obtain ⟨S, hS, hsub, hbad⟩ := H0 hd (P := P) (by simp [P])
  let W := hS.toFinset
  have hmem {w : ℂ} : w ∈ W ↔ w ∈ S := hS.mem_toFinset
  refine ⟨W, ?_, ?_⟩
  · intro w
    obtain ⟨hrim, hclean⟩ := hsub (hmem.mp w.property)
    have hne : (w : ℂ) ≠ 0 ∧ (w : ℂ) ≠ 2 * a ∧ (w : ℂ) ≠ 2 * b := by simpa [P] using hclean
    rcases hrim with hra | hrb
    · have hdist : ‖(w : ℂ) - a‖ = 1 := (Complex.dist_eq _ _).symm.trans (Metric.mem_sphere.mp hra)
      exact ⟨a, by simp, hdist, im_mul_conj_ne_zero_of_ne_endpoints ha hdist hne.1 hne.2.1⟩
    · have hdist : ‖(w : ℂ) - b‖ = 1 := (Complex.dist_eq _ _).symm.trans (Metric.mem_sphere.mp hrb)
      exact ⟨b, by simp, hdist, im_mul_conj_ne_zero_of_ne_endpoints hb hdist hne.1 hne.2.2⟩
  · intro f hf
    let g (x : ℂ) : Fin 2 := if hx : x ∈ W then f ⟨x, hx⟩ else 0
    apply hbad g
    intro x hx y hy hxy
    have hx' := hmem.mpr hx
    have hy' := hmem.mpr hy
    simpa only [g, dif_pos hx', dif_pos hy'] using
      hf ⟨x, hx'⟩ ⟨y, hy'⟩ ((Complex.dist_eq x y).symm.trans hxy)

/-- The transverse finite complex-graph witness at `1, exp(it)`. -/
theorem exists_transverse_finset (H0 : CloseCircleObstruction) {t : ℝ} (ht : 0 < t)
    (ht16 : t < 1 / 16) :
    ∃ W : Finset ℂ,
      (∀ w : W, ∃ c ∈ ({1, (Circle.exp t : ℂ)} : Set ℂ),
        ‖(w : ℂ) - c‖ = 1 ∧ ((w : ℂ) * conj c).im ≠ 0) ∧
      ∀ f : W → Fin 2, ¬ FinUnitProper W f :=
  exists_transverse_finset_of_centers H0 (norm_one) (Circle.norm_coe _) (small_chord_one_exp ht ht16)

/-- The same witness with one real angle chosen per vertex, for use as a
finite family of shifts. Only the angles `0` and `t` are used. -/
theorem exists_transverse_angle_finset (H0 : CloseCircleObstruction) {t : ℝ} (ht : 0 < t)
    (ht16 : t < 1 / 16) :
    ∃ (W : Finset ℂ) (α : W → ℝ), (∀ w, α w ∈ ({0, t} : Set ℝ)) ∧
      (∀ w : W, ‖(w : ℂ) - (Circle.exp (α w) : ℂ)‖ = 1 ∧
        ((w : ℂ) * conj (Circle.exp (α w) : ℂ)).im ≠ 0) ∧
      ∀ f : W → Fin 2, ¬ FinUnitProper W f := by
  obtain ⟨W, hattach, hbad⟩ := exists_transverse_finset H0 ht ht16
  have hangle (w : W) : ∃ θ ∈ ({0, t} : Set ℝ), ‖(w : ℂ) - (Circle.exp θ : ℂ)‖ = 1 ∧
      ((w : ℂ) * conj (Circle.exp θ : ℂ)).im ≠ 0 := by
    obtain ⟨c, hc, h⟩ := hattach w
    simp only [mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, by simp, by simpa only [Circle.exp_zero, Circle.coe_one] using h⟩
    · exact ⟨t, by simp, h⟩
  choose α hα hgeom using hangle
  exact ⟨W, α, hα, hgeom, hbad⟩

/-- A single forbidden palette of at least three of the five labels leaves at
most two. Relabel on any index type, preserving and reflecting equality. -/
theorem exists_two_labels_of_avoid_three {ι : Type*} {P : Finset (Fin 5)} (hP : 3 ≤ P.card)
    (f : ι → Fin 5) (havoid : ∀ i, f i ∉ P) :
    ∃ g : ι → Fin 2, ∀ i j, g i = g j ↔ f i = f j := by
  have hcard : Fintype.card ↥Pᶜ ≤ Fintype.card (Fin 2) := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let k (i : ι) : ↥Pᶜ := ⟨f i, Finset.mem_compl.mpr (havoid i)⟩
  exact ⟨fun i ↦ emb (k i), fun i j ↦ emb.injective.eq_iff.trans Subtype.ext_iff⟩

/-- A proper labeling of the witness in `Fin 5` cannot avoid a common
forbidden palette of cardinality at least three. -/
theorem false_of_avoid_three {W : Finset ℂ} (hbad : ∀ g : W → Fin 2, ¬ FinUnitProper W g)
    {P : Finset (Fin 5)} (hP : 3 ≤ P.card) (f : W → Fin 5) (hf : FinUnitProper W f)
    (havoid : ∀ w, f w ∉ P) : False := by
  obtain ⟨g, hg⟩ := exists_two_labels_of_avoid_three hP f havoid
  exact hbad g (fun w v hunit heq ↦ hf w v hunit ((hg w v).mp heq))

/-- Direct application to a translated and rotated copy of the witness.
Neither the proper coloring nor the common displacement needs any regularity. -/
theorem false_of_avoid_three_on_pose {W : Finset ℂ} (hbad : ∀ g : W → Fin 2, ¬ FinUnitProper W g)
    {P : Finset (Fin 5)} (hP : 3 ≤ P.card) (C : ℂ → Fin 5)
    (hC : ∀ z z', ‖z - z'‖ = 1 → C z ≠ C z') {x e : ℂ} {u : Circle}
    (havoid : ∀ w : W, C (x + (u : ℂ) * ((w : ℂ) + e)) ∉ P) : False := by
  apply false_of_avoid_three hbad hP (fun w ↦ C (x + (u : ℂ) * ((w : ℂ) + e))) ?_ havoid
  intro w v hwv
  apply hC
  calc
    _ = ‖(u : ℂ) * ((w : ℂ) - (v : ℂ))‖ := by congr 1; ring
    _ = 1 := by rw [norm_mul, Circle.norm_coe, hwv, one_mul]

end HN8
