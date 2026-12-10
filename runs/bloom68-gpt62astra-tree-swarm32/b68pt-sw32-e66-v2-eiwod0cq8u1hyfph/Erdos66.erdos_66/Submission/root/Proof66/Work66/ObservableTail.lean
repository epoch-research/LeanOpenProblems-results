import Submission.Proof66.Work66.ChosenTail

/-! Local concentration of the good, exceptional and intermediate observables of one
stage pair. This file contains no assumptions about profile encodings. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Layout
noncomputable section
open E66 Finset Real MeasureTheory
open scoped E66 BigOperators
variable (L : Layout) (w : ℕ → ℝ) {i j n : ℕ}


private lemma event_lt_le (f : L.Sample → ℝ) (r : ℝ) :
    (L.law (L.enable w)).real {ω | r < f ω} ≤ (L.law (L.enable w)).real {ω | r ≤ f ω} := by
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro ω hω
  exact (show r < f ω from hω).le

lemma inStage_cell {z a : ℕ} (h : L.InStage z a) : L.InStage z (L.cell z a * L.M z) := by
  change L.N z ≤ a / L.M z * L.M z ∧ a / L.M z * L.M z < L.N (z+1)
  exact ⟨(Nat.div_mul_cancel (L.N_dvd_cell (i := z) (z := z) le_rfl)).ge.trans
    (Nat.mul_le_mul_right _ (Nat.div_le_div_right h.1)), (Nat.div_mul_le_self _ _).trans_lt h.2⟩

/-- On a valid stage, the intended distribution at all nonempty cells avoids clipping. -/
def StageNoClip (z : ℕ) : Prop := ∀ h, L.InStage z (h * L.M z) →
    L.cellMass w z h * Fintype.card (L.State z) ≤ 1

lemma noClip_of_stage {T : Finset (ℕ × ℕ)} (ht : T ⊆ L.truePairs i j n)
    (hi : L.StageNoClip w i) (hj : L.StageNoClip w j) : L.NoClip w i j T := by
  intro q hq
  obtain ⟨_, ha, hb, _⟩ := L.mem_truePairs.1 (ht hq)
  exact ⟨hi _ (L.inStage_cell ha), hj _ (L.inStage_cell hb)⟩

private lemma near_mem_info {q : ℕ × ℕ} (h : q ∈ L.nearPairs i j n) : q.1 + q.2 = n ∧
    q ∈ L.truePairs i j n ∧ L.sides i j n (L.cell i q.1) (L.cell j q.2) := by
  classical
  obtain ⟨h₀,_,hs⟩ := Finset.mem_filter.1 h
  exact ⟨(L.mem_truePairs.1 h₀).1,h₀,hs⟩

private lemma good_mem_info {q : ℕ × ℕ} (h : q ∈ L.goodPairs i j n) : q.1 + q.2 = n ∧
    q ∈ L.truePairs i j n ∧ L.sides i j n (L.cell i q.1) (L.cell j q.2) := by
  classical exact L.near_mem_info (Finset.mem_filter.1 h).1

private lemma bad_mem_info {q : ℕ × ℕ} (h : q ∈ L.badPairs i j n) : q.1 + q.2 = n ∧
    q ∈ L.truePairs i j n ∧ L.sides i j n (L.cell i q.1) (L.cell j q.2) :=
  L.near_mem_info (Finset.mem_sdiff.1 h).1

lemma goodMass_eq_integral (hw : ∀ a, 0 ≤ w a) (hi : L.StageNoClip w i) (hj : L.StageNoClip w j) :
    L.goodMass w i j n = ∫ ω, L.goodObs ω i j n ∂L.law (L.enable w) := by
  change _ = ∫ ω, (L.chosen i j (L.goodPairs i j n) ω : ℝ) ∂_
  rw [L.integral_chosen (i := i) (j := j)]
  · exact (L.mean_eq_nominal w i j _ hw (L.noClip_of_stage w
      (fun q hq ↦ (L.good_mem_info hq).2.1) hi hj)).symm
  · intro q hq
    exact L.cell_ne_of_sides i j n (L.good_mem_info hq).2.2

/-- Good (unique-color) representations have a constant range bound `2`. -/
theorem goodObs_bound {ε : ℝ} (hw : ∀ a, 0 ≤ w a) (hi : L.StageNoClip w i) (hj : L.StageNoClip w j)
    (hij : i ≤ j) (hε : 0 < ε) (he : ε ≤ 1) (hmean : L.goodMass w i j n ≤ 2*L.t j)
    (hk : ∀ h g u v, L.pairKernel i j (L.goodPairs i j n) h g u v ≤ 1)
    (hc : L.ColCap w i j (L.goodPairs i j n) 1) :
    (L.law (L.enable w)).real {ω | ε*L.t j < |L.goodObs ω i j n - L.goodMass w i j n|} ≤
      4 * exp (-(ε^2*L.t j)/128) := by
  have h := L.chosen_centered w i j n (L.goodPairs i j n) hw
    (L.noClip_of_stage w (fun q hq ↦ (L.good_mem_info hq).2.1) hi hj) hmean hε he Nat.zero_lt_one hij
    (fun q hq ↦ (L.good_mem_info hq).1) (fun q hq ↦ (L.good_mem_info hq).2.2) hk hc
  refine (L.event_lt_le w (fun ω ↦ |L.goodObs ω i j n - L.goodMass w i j n|) (ε*L.t j)).trans ?_
  simpa only [Nat.cast_one, mul_one, goodObs, goodMass] using h

theorem badObs_bound {ε β c : ℝ} {K : ℕ} (hw : ∀ a, 0 ≤ w a) (hij : i ≤ j)
    (ht : 1 ≤ L.t j) (hme : L.badMass w i j n ≤ β^2 * L.t j) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hβ : 0 < β) (hsmall : β ≤ ε^2) (hl : 4 ≤ log (1/β)) (hc₀ : 0 < c) (hK : 0 < K)
    (hscale : ε*c ≤ β*(2*K)) (hgain : 80*K ≤ ε*log (ε/β^2))
    (hk : ∀ h g u v, L.pairKernel i j (L.badPairs i j n) h g u v ≤ K)
    (hc : L.ColCap w i j (L.badPairs i j n) c) :
    (L.law (L.enable w)).real {ω | ε*L.t j < L.badObs ω i j n} ≤ exp (-(4*L.t j)) := by
  exact (L.event_lt_le w (fun ω ↦ L.badObs ω i j n) (ε*L.t j)).trans
    (L.chosen_sparse w i j n _ hw ht hme he he₁ hβ hsmall hl hc₀ hK hscale hgain hij
      (fun q hq ↦ (L.bad_mem_info hq).1) (fun q hq ↦ (L.bad_mem_info hq).2.2) hk hc)

theorem midObs_bound {z c : ℝ} {K : ℕ} (hw : ∀ a, 0 ≤ w a) (hc₀ : 0 < c) (hK : 0 < K)
    (hz : 2*c < z) (hgain : 8*K*L.t j ≤ z*(log (z/(2*c))-1))
    (hk : ∀ h g u v, L.pairKernel i j (L.midPairs i j n) h g u v ≤ K)
    (hc : L.ColCap w i j (L.midPairs i j n) c) :
    (L.law (L.enable w)).real {ω | z < L.midObs ω i j n} ≤ exp (-(4*L.t j)) := by
  classical
  by_cases hij : i < j
  · exact (L.event_lt_le w (fun ω ↦ L.midObs ω i j n) z).trans
      (L.chosen_mid w i j n _ hw hc₀ hK hz hgain hij
        (fun q hq ↦ (L.mem_truePairs.1 (Finset.mem_filter.1 hq).1).1)
        (fun q hq ↦ (Finset.mem_filter.1 hq).2.2.2) hk hc)
  · simp [midObs, midPairs, hij, chosen, show ¬ z < 0 by linarith, (exp_pos _).le]
end
end E66.Layout
