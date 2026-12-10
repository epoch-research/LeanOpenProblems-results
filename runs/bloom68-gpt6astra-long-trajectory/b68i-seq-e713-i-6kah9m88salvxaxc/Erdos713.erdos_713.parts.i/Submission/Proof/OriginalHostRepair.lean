import Submission.Proof.CleanNormalizedBounds

/-! The actual full-three padded repair, now over the ORIGINAL physical host.
The model is not just a model of J. Its full blowup, all isolates, exact order,
edge factor nine, and canonical ordered-pair Xi are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open ActualContext TripleCore TripleCore.Actual
open scoped Classical
namespace F160Bridge
noncomputable section
attribute [local instance 2000] Classical.decEq

/-- The actual repair constant is 447912000; this larger scalar pays both
all prior physical cuts and the subsequent full-three repair. -/
def modelBudgetConstant : ℝ := 1000000 * (447912000+1)

theorem modelBudgetConstant_pos : 0 < modelBudgetConstant := by
  norm_num [modelBudgetConstant]

/-- Only the host certificate changes; the physical graph and full isomorphism
are literally the same as the output of the actual padded repair. -/
def promoteModel {U V : Type*} {G J : SimpleGraph V} {Z : SimpleGraph U}
    (hJG : J ≤ G) (M : Finite713.SpanningThreeModel J Z) :
    Finite713.SpanningThreeModel G Z where
  graph := M.graph
  le_host := M.le_host.trans hJG
  iso := M.iso

@[simp] theorem promoteModel_graph {U V : Type*} {G J : SimpleGraph V} {Z : SimpleGraph U}
    (hJG : J ≤ G) (M : Finite713.SpanningThreeModel J Z) :
    (promoteModel hJG M).graph = M.graph := rfl

/-- Actual source-freeness transport, using an ordinary globally injective
copy through the full blowup isomorphism and the original subgraph inclusion. -/
theorem promoted_model_free {U V : Type*} {G J : SimpleGraph V} {Z : SimpleGraph U}
    (hJG : J ≤ G) (M : Finite713.SpanningThreeModel J Z) (hf : F160.graph.Free G) :
    F160.graph.Free (Finite713.blowup Z 3) :=
  (promoteModel hJG M).free_blowup F160.graph hf

/-- A finite graph-level model theorem. The only quantitative inputs are the
paid J≤G loss, actual density of J, degree cap, and X; P3 and repair energy
are derived by clean_quadratic_bounds. No model is assumed. -/
theorem original_host_model {n : ℕ} (G J B : SimpleGraph (Fin n))
    (hJG : J ≤ G) (hcl : LocallyClustered J B) (hr : RankBound J B 10)
    (hc : Density160.Clean J B) (hn : 0 < n) (hdiv : 3 ∣ n)
    {t D : ℝ} (ht : 0 < t)
    (hd : ∀ x, (J.degree x : ℝ) ≤ D * Real.sqrt (n : ℝ))
    (hDs : D / Real.sqrt (n : ℝ) ≤ t)
    (hdens : (Real.sqrt 3 / 2 - 2*t) * densityScale n ≤ (J.edgeFinset.card : ℝ))
    (hX : (ModelAudit.X J B : ℝ) ≤ t * (n : ℝ)^2)
    (hpaid : (G.edgeFinset.card : ℝ) - J.edgeFinset.card ≤ t * densityScale n) :
    ∃ (Z : SimpleGraph (Fin (n/3))) (M : Finite713.SpanningThreeModel G Z),
      M.graph.edgeFinset.card = 9*Z.edgeFinset.card ∧
      (G.edgeFinset.card : ℝ) ≤ (M.graph.edgeFinset.card : ℝ) +
        (modelBudgetConstant*t) * (n : ℝ)^(3/2 : ℝ) ∧
      (BoundaryCriterionDepFanoWeakPair.Xi Z : ℝ) ≤
        (modelBudgetConstant*t) * ((n/3 : ℕ) : ℝ)^2 := by
  have hnV : 0 < Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  obtain ⟨hP,hE⟩ := clean_quadratic_bounds J B hcl hr hc hnV ht
    (by simpa only [Fintype.card_fin] using hd)
    (by simpa only [Fintype.card_fin] using hDs)
    (by simpa only [Fintype.card_fin] using hdens)
    (by simpa only [Fintype.card_fin] using hX)
  simp only [Fintype.card_fin] at hP hE
  have hdivV : 3 ∣ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hdiv
  have hrepair :
      ∃ (Z : SimpleGraph (Fin (n/3))) (M : Finite713.SpanningThreeModel J Z),
        M.graph.edgeFinset.card = 9*Z.edgeFinset.card ∧
        (J.edgeFinset.card : ℝ)-M.graph.edgeFinset.card ≤
          447912000*(degreeVariance J (criticalMu n)+(N3 J B : ℝ)+(P3 J B : ℝ))/criticalMu n ∧
        27*BoundaryCriterionDepFanoWeakPair.Xi Z ≤ 3*ModelAudit.X J B+P3 J B := by
    have hh := @ModelAudit.full_repair_padded_fin_X (Fin n) (Fin.fintype n) J B hcl 10
      (by norm_num : 3 ≤ 10) hr (criticalMu n) (criticalMu_pos hn) hdivV
    rw [Fintype.card_fin, ModelAudit.actual_repair_constant_ten] at hh
    exact hh
  obtain ⟨Z,M,he,hl,hxi⟩ := hrepair
  have hS : 0 ≤ densityScale n := by rw [densityScale_eq]; positivity
  have hcost : (J.edgeFinset.card : ℝ)-M.graph.edgeFinset.card ≤
      (447912000/Real.sqrt 3*(200022*t))*densityScale n := by
    calc
      _ ≤ 447912000*(degreeVariance J (criticalMu n)+(N3 J B : ℝ)+(P3 J B : ℝ))/criticalMu n := hl
      _ ≤ 447912000*((200022*t)*(n : ℝ)^2)/criticalMu n :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hE (by norm_num)) (criticalMu_pos hn).le
      _ = 447912000*((n : ℝ)^2*(200022*t))/criticalMu n := by ring
      _ = _ := by
        simpa only [ModelAudit.actual_repair_constant_ten] using
          normalize_quadratic hn 10 (200022*t)
  have hbudget : t+(447912000/Real.sqrt 3)*(200022*t) < modelBudgetConstant*t :=
    ModelAudit.numeric_model_window sqrt_three_bounds.1 ht (le_refl (200022*t))
  have htotal : (G.edgeFinset.card : ℝ) ≤ (M.graph.edgeFinset.card : ℝ) +
      (modelBudgetConstant*t) * densityScale n := by
    have hmul := mul_le_mul_of_nonneg_right hbudget.le hS
    nlinarith only [hpaid,hcost,hmul]
  -- host_card counts the padded quotient isolates as well as the selected packets.
  have hn3 : (n : ℝ) = 3 * ((n/3 : ℕ) : ℝ) := by
    have hh : n = 3*(n/3) := by simpa only [Fintype.card_fin] using M.host_card
    exact_mod_cast hh
  have hxiR : (27 : ℝ)*(BoundaryCriterionDepFanoWeakPair.Xi Z : ℝ) ≤
      3*(ModelAudit.X J B : ℝ)+(P3 J B : ℝ) := by exact_mod_cast hxi
  have hxiQuad : (27 : ℝ)*(BoundaryCriterionDepFanoWeakPair.Xi Z : ℝ) ≤
      (3*t+100000*t)*(n : ℝ)^2 := by nlinarith only [hxiR,hX,hP]
  rw [hn3] at hxiQuad
  have hxiSmall : (BoundaryCriterionDepFanoWeakPair.Xi Z : ℝ) ≤
      ((1+100000/3 : ℝ)*t) * ((n/3 : ℕ) : ℝ)^2 := by nlinarith only [hxiQuad]
  have hxiBudget : (1+100000/3 : ℝ)*t < modelBudgetConstant*t :=
    ModelAudit.numeric_Xi_window ht
  refine ⟨Z,promoteModel hJG M,he,htotal,?_⟩
  exact hxiSmall.trans (mul_le_mul_of_nonneg_right hxiBudget.le (sq_nonneg _))

end
end F160Bridge
