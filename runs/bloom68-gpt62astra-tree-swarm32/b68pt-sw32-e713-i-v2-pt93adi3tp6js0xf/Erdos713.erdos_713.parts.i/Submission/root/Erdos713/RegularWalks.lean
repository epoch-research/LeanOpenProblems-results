import Submission.Erdos713.WalkBudget

/-! Two-walk stability after degree regularization. -/
open Finset SimpleGraph
open scoped BigOperators
namespace Lac713.Stability
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℕ}

noncomputable def cleanC (P : Profile G L) (x z : V) : Finset V :=
  open scoped Classical in if P.clean x z then cn G x z else ∅

noncomputable abbrev g (P : Profile G L) (x z : V) : ℝ := (cleanC P x z).card

noncomputable def cleanVar (P : Profile G L) (t : ℝ) : ℝ := ∑ x, ∑ z, (g P x z - t)^2

noncomputable def tubeGap (P : Profile G L) : ℝ :=
  ∑ x, ∑ z, ∑ y ∈ cleanC P x z, (((P.tube y z).card:ℝ) - g P x z)

lemma cleanC_subset (P : Profile G L) (x z : V) : cleanC P x z ⊆ cn G x z := by
  classical
  by_cases h : P.clean x z <;> simp [cleanC, h]

lemma cleanC_subset_tube (P : Profile G L) {x y z : V} (hy : y ∈ cleanC P x z) :
    cleanC P x z ⊆ P.tube y z := by
  classical
  by_cases h : P.clean x z
  · rw [cleanC, if_pos h] at hy ⊢
    rw [show cn G x z = cn G z x from Finset.inter_comm _ _] at hy ⊢
    exact P.capture _ _ (P.symm _ _ h) _ hy
  · simp [cleanC, h] at hy

lemma tubeGap_nonneg (P : Profile G L) : 0 ≤ tubeGap P := by
  apply Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun y hy => ?_
  exact sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card (cleanC_subset_tube P hy))

lemma cleanVar_nonneg (P : Profile G L) (t : ℝ) : 0 ≤ cleanVar P t := by unfold cleanVar; positivity

lemma total_g_eq (P : Profile G L) :
    (∑ x, ∑ z, g P x z) + badMass G P.clean = ∑ y, (G.degree y:ℝ)^2 := by
  classical
  rw [← total_cn, badMass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl fun z _ => ?_
  by_cases h : P.clean x z <;> simp [g, cleanC, h]

lemma cleanVar_eq (P : Profile G L) (t : ℝ) : cleanVar P t =
    (∑ x, ∑ z, (g P x z)^2) - 2*t*(∑ x, ∑ z, g P x z) + (Fintype.card V:ℝ)^2*t^2 := by
  simp only [cleanVar, sub_sq, show ∀ a:ℝ, 2 * a * t = 2*t*a by intro; ring, sum_add_distrib,
    sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul]; ring

lemma tubeGap_eq (P : Profile G L) : tubeGap P =
    (∑ x, ∑ z, ∑ y ∈ cleanC P x z, ((P.tube y z).card:ℝ)) - ∑ x, ∑ z, (g P x z)^2 := by
  simp only [tubeGap, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, g, sq]

lemma edge_to_walk_budget (P : Profile G L) (Δ B : ℝ) (hΔ : ∀ y, (G.degree y : ℝ) ≤ Δ)
    (hB : ∑ y, ∑ z ∈ G.neighborFinset y, ((P.tube y z).card:ℝ) ≤ B) (hΔ' : 0 ≤ Δ) :
    ∑ x, ∑ z, ∑ y ∈ cleanC P x z, ((P.tube y z).card:ℝ) ≤ Δ*B := by
  calc _ ≤ ∑ x, ∑ z, ∑ y ∈ cn G x z, ((P.tube y z).card:ℝ) := by
          exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (cleanC_subset P x z) (by intros; positivity)
       _ = ∑ y, (G.degree y:ℝ) * ∑ z ∈ G.neighborFinset y, ((P.tube y z).card:ℝ) := by
          rw [cn_swap (f := fun _ y z => (P.tube y z).card)]; simp
       _ ≤ ∑ y, Δ * ∑ z ∈ G.neighborFinset y, ((P.tube y z).card:ℝ) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hΔ y) (by positivity)
       _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hB hΔ'

lemma degSum_le_cap (Δ : ℝ) (hΔ : ∀ y, (G.degree y:ℝ) ≤ Δ) :
    degSum G ≤ Fintype.card V*Δ := by
  simpa only [degSum, Finset.sum_const, card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := (univ : Finset V)) fun y _ => hΔ y)

lemma deg_tangent (D : ℝ) : 2*D*degSum G - Fintype.card V*D^2 ≤ ∑ y, (G.degree y:ℝ)^2 := by
  have h := Finset.sum_nonneg (s := (univ : Finset V)) fun y _ => sq_nonneg ((G.degree y:ℝ)-D)
  simp only [sub_sq, show ∀ a:ℝ, 2*a*D = 2*D*a by intro; ring, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Finset.card_univ] at h
  unfold degSum; linarith only [h]

/-- A combined nonnegative residual: dispersion of truncated common-neighbor counts plus the
mass of captured tubes outside typical common neighborhoods. -/
lemma combined_residual_le (P : Profile G L) (D t Δ B : ℝ) (ht : 0 ≤ t) (hΔ' : 0 ≤ Δ)
    (hΔ : ∀ y, (G.degree y : ℝ) ≤ Δ)
    (hB : ∑ y, ∑ z ∈ G.neighborFinset y, ((P.tube y z).card:ℝ) ≤ B) :
    cleanVar P t + tubeGap P ≤ Δ*B - 2*t*(2*D*degSum G - Fintype.card V*D^2 - badMass G P.clean) +
      (Fintype.card V:ℝ)^2*t^2 := by
  have hg := deg_tangent (G := G) D
  rw [← total_g_eq P] at hg
  have hu := edge_to_walk_budget P Δ B hΔ hB hΔ'
  rw [cleanVar_eq, tubeGap_eq]
  linarith only [hu, mul_le_mul_of_nonneg_left hg (show 0≤2*t by positivity)]

/-- At the target degree scale, both certified residuals are at most `13*ε*n²*t²` in total. -/
lemma combined_residual_normalized (P : Profile G L) (D t ε : ℝ) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hscale : D^2 = Fintype.card V*t) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hΔ : ∀ y, (G.degree y:ℝ) ≤ (1+ε)*D)
    (hB : ∑ y, ∑ z ∈ G.neighborFinset y, ((P.tube y z).card:ℝ) ≤ (1+ε)*t*degSum G)
    (hbad : badMass G P.clean ≤ ε*(Fintype.card V)*D^2)
    (hden : (1-ε)*Fintype.card V*D ≤ degSum G) :
    cleanVar P t + tubeGap P ≤ 13*ε*(Fintype.card V:ℝ)^2*t^2 := by
  let n : ℝ := Fintype.card V
  have hN : 0 ≤ n := by dsimp [n]; positivity
  have H := combined_residual_le P D t ((1+ε)*D) ((1+ε)*t*degSum G) ht (by positivity) hΔ hB
  have hS := degSum_le_cap _ hΔ
  change n*_ ≥ degSum G at hS
  change (1-ε)*n*D ≤ degSum G at hden
  change badMass G P.clean ≤ ε*n*D^2 at hbad
  change D^2 = n*t at hscale
  have hn : n*D^2*t = n^2*t^2 := by rw [hscale]; ring
  have hc' : (1+ε)^3 ≤ 1+7*ε := by
    nlinarith only [mul_le_mul_of_nonneg_left he' he,
    mul_le_mul_of_nonneg_left he' (sq_nonneg ε)]
  have hc := mul_le_mul_of_nonneg_right hc' (show 0 ≤ n*D^2*t by positivity)
  have hx := mul_le_mul_of_nonneg_left hS (show 0 ≤ (1+ε)^2*D*t by positivity)
  have hy := mul_le_mul_of_nonneg_left hden (show 0 ≤ 4*D*t by positivity)
  have hz := mul_le_mul_of_nonneg_left hbad (show 0 ≤ 2*t by positivity)
  change cleanVar P t + tubeGap P ≤ _ - 2*t*(2*D*degSum G - n*D^2 - badMass G P.clean) + n^2*t^2 at H
  change cleanVar P t + tubeGap P ≤ 13*ε*n^2*t^2
  linarith only [H,hc,hx,hy,hz,hn,congrArg (fun a : ℝ => ε*a) hn]

end Lac713.Stability
