import Submission.StarWindowPunctureData

/-!
# Harmonic puncture comparison on the actual survivor subtype

The ambient isolate-retaining auxiliary graph is used only to invoke the
proved harmonic/Schur comparison. Energy, variance, and original degree
identities transfer its conclusion to the genuine induced survivor graph.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open StarWindow
noncomputable section
namespace StarWindowPuncture
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma sum_survivor (Z : Finset V) (a : V → ℝ) :
    (∑ v : Survivor Z, a v) = ∑ v ∈ Finset.univ \ Z, a v := by
  exact (Finset.sum_subtype (Finset.univ \ Z) (by simp) a).symm

lemma sum_survivor_indicator (Z : Finset V) (a : V → ℝ) :
    (∑ v : Survivor Z, a v) = ∑ v, if v ∉ Z then a v else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (fun v => v ∉ Z)) (by simp) a).symm

/-- Extend surviving data to original labels; masked values are immaterial. -/
def survivorExtend (Z : Finset V) (f : Survivor Z → ℝ) : V → ℝ :=
  fun v => if hv : v ∉ Z then f ⟨v, hv⟩ else 0

@[simp] lemma survivorExtend_coe (Z : Finset V) (f : Survivor Z → ℝ) (v : Survivor Z) :
    survivorExtend Z f v = f v := by simp [survivorExtend, v.property]

lemma survivor_mean (Z : Finset V) (f : V → ℝ) :
    setMean Finset.univ (fun v : Survivor Z => f v) = setMean (Finset.univ \ Z) f := by
  have hc : (Fintype.card (Survivor Z) : ℝ) = ((Finset.univ \ Z).card : ℝ) := by
    simpa using sum_survivor Z (fun _ => 1)
  simp only [setMean, sum_survivor, Finset.card_univ, hc]

lemma survivor_variance (Z : Finset V) (f : V → ℝ) :
    variance Finset.univ (fun v : Survivor Z => f v) = variance (Finset.univ \ Z) f := by
  simp only [variance, survivor_mean]
  exact sum_survivor Z (fun v => (f v - setMean (Finset.univ \ Z) f) ^ 2)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact physical energy identity; no isolated old labels enter the gap. -/
lemma survivor_energy (Z : Finset V) (f : V → ℝ) :
    energy (survivorGraph G Z) (fun v => f v) = energy (puncture G Z) f := by
  change (∑ v : Survivor Z, ∑ w : Survivor Z, edgeEnergy G f v w) / 2 = _
  rw [sum_survivor_indicator Z (fun v => ∑ w : Survivor Z, edgeEnergy G f v w)]
  have hi (v : V) := sum_survivor_indicator Z (fun w => edgeEnergy G f v w)
  simp_rw [hi]
  unfold energy starEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ Z
  · simp [hv, edgeEnergy, puncture_adj]
  · simp only [hv, not_false_eq_true, if_true]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w ∈ Z <;> simp [edgeEnergy, puncture_adj, hv, hw]

/-- Every survivor degree is the ACTUAL original degree minus its original
masked-neighbor count, not a minimum-degree surrogate. -/
lemma survivor_degree (Z : Finset V) (v : Survivor Z) :
    ((survivorGraph G Z).degree v : ℝ) = (G.degree (v : V) : ℝ) - maskDegree G Z v := by
  rw [SimpleGraph.degree_eq_sum_if_adj]
  change (∑ w : Survivor Z, if G.Adj v w then (1 : ℝ) else 0) = _
  rw [sum_survivor_indicator Z (fun w => if G.Adj v w then (1 : ℝ) else 0),
    G.degree_eq_sum_if_adj (R := ℝ)]
  have hm : maskDegree G Z v = ∑ w, if w ∈ Z then (if G.Adj v w then (1 : ℝ) else 0) else 0 := by
    simp only [Finset.sum_ite_mem, Finset.univ_inter, maskDegree]
  rw [hm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w ∈ Z <;> simp [hw]

lemma MaskControl.mono {Z : Finset V} {epsilon rho epsilon' rho' : ℝ}
    (h : MaskControl G Z epsilon rho) (he : epsilon ≤ epsilon') (hr : rho ≤ rho') :
    MaskControl G Z epsilon' rho' where
  spectral f := (h.spectral f).trans (mul_le_mul_of_nonneg_right he (energy_nonneg G f))
  row v := (h.row v).trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))

lemma Good.mono {Z : Finset V} {gamma retention gamma' retention' : ℝ}
    (h : Good G Z gamma retention) (hg : gamma' ≤ gamma) (hr : retention' ≤ retention) :
    Good G Z gamma' retention' where
  nonempty := h.nonempty
  degree v := (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)).trans (h.degree v)
  gap f := (mul_le_mul_of_nonneg_right hg (variance_nonneg _ _)).trans (h.gap f)

/-- Constructor of the actual puncture event from the PROVED harmonic/Schur
comparison. The supplied local mask data are subsequently constructed by the
independent law, rather than exported as an existence assumption. -/
theorem good_of_control (hconn : G.Connected) (Z : Finset V)
    (hpositive : ∀ v, 0 < G.degree v) {gamma epsilon rho : ℝ}
    (hgamma : 0 ≤ gamma) (hgap : HasGap G gamma) (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hloss : 0 ≤ 1 - 2 * epsilon - 4 * rho) (h : MaskControl G Z epsilon rho) :
    Good G Z ((1 - 2 * epsilon - 4 * rho) * gamma) (1 - rho) := by
  letI : Nonempty V := hconn.nonempty
  have hs : ∃ v, v ∉ Z := exists_survivor G Z hrho1 hpositive h.row
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hs
    exact ⟨⟨v, hv⟩⟩
  · intro v
    rw [survivor_degree]
    have hv := h.row (v : V)
    nlinarith
  · intro f
    let F := survivorExtend Z f
    have hpos : ∀ v ∈ Z, G.degree v ≠ 0 := fun v _ => ne_of_gt (hpositive v)
    have hh := (schur_mask_comparison G hconn Z hs hpos hrho h.row h.spectral F).1
    have hg := mul_le_mul_of_nonneg_left
      (schurEnergy_gap G hconn Z hs hpos hgamma hgap F) hloss
    have he : energy (puncture G Z) F = energy (survivorGraph G Z) f := by
      rw [← survivor_energy]
      congr 1
      funext v
      exact survivorExtend_coe Z f v
    have hv : variance (Finset.univ \ Z) F = variance Finset.univ f := by
      rw [← survivor_variance]
      congr 1
      funext v
      exact survivorExtend_coe Z f v
    rw [he] at hh
    rw [hv] at hg
    nlinarith

end StarWindowPuncture
