import Submission.Proof.SectorGraph
import Submission.Proof.SectorAveraging
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Hereditary density controls ACTUAL ordered incidences, including the double
count on the intersection. Fixed-size averaging constructs distinct vertices. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Sector713
open Finset SimpleGraph
universe u
variable {V : Type u}
attribute [local instance] Classical.propDecidable
noncomputable section
variable (G : SimpleGraph V)

theorem cross_sub_le {A B : Finset V} (hBA : B ⊆ A) :
    cross G A B ≤ edgesOn G A + edgesOn G B := by
  classical
  have hd : Disjoint B (A \ B) := sdiff_disjoint.symm
  have hu : B ∪ (A \ B) = A := union_sdiff_of_subset hBA
  have he := edgesOn_union G hd
  rw [hu] at he
  have hc := cross_union_left G hd B
  rw [hu, cross_self G B, cross_comm G (A \ B) B] at hc
  omega

/-- The intersection correction is necessary even for chorded squares. -/
theorem cross_overlap_bound (A B : Finset V) :
    cross G A B ≤ edgesOn G (A ∪ B) + edgesOn G (A ∩ B) := by
  classical
  have hd : Disjoint A (B \ A) := sdiff_disjoint.symm
  have hu : A ∪ (B \ A) = A ∪ B := by ext x; simp only [mem_union,mem_sdiff]; tauto
  have hb : B = (B \ A) ∪ (A ∩ B) := by ext x; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  have he := edgesOn_union G hd
  rw [hu] at he
  have hd' : Disjoint (B \ A) (A ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hi
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hi).1
  have hc : cross G A B = cross G A (B \ A) + cross G A (A ∩ B) := by
    conv_lhs => rw [hb]
    exact cross_union_right G A hd'
  have hs := cross_sub_le G (show A ∩ B ⊆ A from inter_subset_left)
  omega

/-- sqrt form of |U|^(3/2), valid also on an empty induced graph. -/
def HereditaryDensity (A : ℝ) : Prop :=
  ∀ U : Finset V, (edgesOn G U : ℝ) ≤ A * (U.card : ℝ) * Real.sqrt U.card

theorem pow_three_halves (x : ℝ) (hx : 0 ≤ x) :
    x ^ (3/2:ℝ) = x * Real.sqrt x := by
  rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num),Real.rpow_one,← Real.sqrt_eq_rpow]

theorem hereditary_iff_rpow (A : ℝ) : HereditaryDensity G A ↔
    ∀ U : Finset V, (edgesOn G U : ℝ) ≤ A * (U.card : ℝ) ^ (3/2:ℝ) := by
  simp only [HereditaryDensity,pow_three_halves _ (Nat.cast_nonneg _),mul_assoc]

/-- Exact rational controls can certify this squared version without evaluating sqrt. -/
theorem hereditary_of_squared {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ U : Finset V, (edgesOn G U:ℝ)^2 ≤ A^2*(U.card:ℝ)^3) :
    HereditaryDensity G A := by
  intro U
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity : 0 ≤ A*(U.card:ℝ)*Real.sqrt U.card)).mp
  calc
    _ ≤ A^2*(U.card:ℝ)^3 := h U
    _ = (A*(U.card:ℝ)*Real.sqrt U.card)^2 := by
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg U.card)]
      ring

theorem edgesOn_mono {J G : SimpleGraph V} (hJG : J ≤ G) (U : Finset V) :
    edgesOn J U ≤ edgesOn G U := by
  classical
  apply card_le_card
  apply edgeFinset_mono
  intro x y h
  exact hJG h

theorem hereditary_mono {J G : SimpleGraph V} (hJG : J ≤ G) {A : ℝ}
    (h : HereditaryDensity G A) : HereditaryDensity J A := by
  intro U
  exact (Nat.cast_le.mpr (edgesOn_mono hJG U)).trans (h U)

/-- No independence or disjointness of the two sets is assumed. -/
theorem cross_density {A : ℝ} (hA : 0 ≤ A) (hher : HereditaryDensity G A)
    (Z W : Finset V) :
    (cross G Z W : ℝ) ≤ A * (Z.card + W.card : ℕ) * Real.sqrt (Z.card + W.card : ℕ) := by
  classical
  let a : ℝ := (Z ∪ W).card
  let b : ℝ := (Z ∩ W).card
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hab : a+b = (Z.card + W.card : ℕ) := by
    dsimp [a,b]
    exact_mod_cast card_union_add_card_inter Z W
  have hsa : Real.sqrt a ≤ Real.sqrt (a+b) := Real.sqrt_le_sqrt (by linarith)
  have hsb : Real.sqrt b ≤ Real.sqrt (a+b) := Real.sqrt_le_sqrt (by linarith)
  have h1 := hher (Z ∪ W)
  have h2 := hher (Z ∩ W)
  have h3 : (cross G Z W : ℝ) ≤ (edgesOn G (Z ∪ W):ℝ)+(edgesOn G (Z ∩ W):ℝ) := by
    exact_mod_cast cross_overlap_bound G Z W
  have h4 := mul_le_mul_of_nonneg_left hsa (mul_nonneg hA ha)
  have h5 := mul_le_mul_of_nonneg_left hsb (mul_nonneg hA hb)
  change (edgesOn G (Z ∪ W):ℝ) ≤ A*a*Real.sqrt a at h1
  change (edgesOn G (Z ∩ W):ℝ) ≤ A*b*Real.sqrt b at h2
  rw [← hab]
  nlinarith

/-- Squared form makes the sharp coefficient 8 explicit without irrational rounding. -/
theorem cross_density_sq {A : ℝ} (hA : 0 ≤ A) (hher : HereditaryDensity G A)
    (Z W : Finset V) (hm : W.card = Z.card) :
    (cross G Z W : ℝ)^2 ≤ 8*A^2*(Z.card:ℝ)^3 := by
  have h := cross_density G hA hher Z W
  rw [hm] at h
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg (cross G Z W)) h 2
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ (Z.card+Z.card:ℕ) by positivity)
  simp only [Nat.cast_add] at hs hr
  calc
    _ ≤ (A * ((Z.card:ℝ)+(Z.card:ℝ)) * Real.sqrt ((Z.card:ℝ)+(Z.card:ℝ)))^2 := hs
    _ = 8*A^2*(Z.card:ℝ)^3 := by rw [mul_pow,hr]; ring

/-- A genuine finite witness subset of the specified pool. No repetition, and
no probability-space premise, is hidden in the averaging step. -/
theorem exists_incidence_sample (Z P : Finset V) (hsize : Z.card ≤ P.card) :
    ∃ W ⊆ P, W.card = Z.card ∧
      Z.card * cross G Z P ≤ P.card * cross G Z W := by
  classical
  obtain ⟨W,hW,hm,hi⟩ := exists_subset_average P (degreeInto G Z) Z.card hsize
  refine ⟨W,hW,hm,?_⟩
  change Z.card * cross G P Z ≤ P.card * cross G W Z at hi
  simpa only [cross_comm G P Z, cross_comm G W Z] using hi

/-- The actual incidence sum into a pool, paid by its exact cardinality. -/
theorem incidence_square_bound {A : ℝ} (hA : 0 ≤ A) (hher : HereditaryDensity G A)
    (Z P : Finset V) (hsize : Z.card ≤ P.card) :
    (cross G Z P : ℝ)^2 ≤ 8*A^2*(P.card:ℝ)^2*(Z.card:ℝ) := by
  classical
  by_cases hz : Z.card = 0
  · have he : Z = ∅ := card_eq_zero.mp hz
    simp [he]
  have hm : (0:ℝ) < Z.card := Nat.cast_pos.mpr (by omega)
  obtain ⟨W,_hW,hcard,havg⟩ := exists_incidence_sample G Z P hsize
  have hi : (Z.card:ℝ) * (cross G Z P :ℝ) ≤ (P.card:ℝ) * (cross G Z W :ℝ) := by
    exact_mod_cast havg
  have hi2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (Z.card:ℝ)*(cross G Z P:ℝ)) hi 2
  have hc := cross_density_sq G hA hher Z W hcard
  have hc2 := mul_le_mul_of_nonneg_left hc (sq_nonneg (P.card:ℝ))
  have hh : (Z.card:ℝ)^2 * (cross G Z P:ℝ)^2 ≤
      (Z.card:ℝ)^2 * (8*A^2*(P.card:ℝ)^2*(Z.card:ℝ)) := by
    calc
      _ ≤ (P.card:ℝ)^2 * (cross G Z W:ℝ)^2 := by simpa only [mul_pow] using hi2
      _ ≤ (P.card:ℝ)^2 * (8*A^2*(Z.card:ℝ)^3) := hc2
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hm)).mp hh

end
end Sector713
