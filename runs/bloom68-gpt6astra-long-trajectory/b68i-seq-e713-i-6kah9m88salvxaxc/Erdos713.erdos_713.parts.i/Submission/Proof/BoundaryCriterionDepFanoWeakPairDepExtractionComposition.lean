import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionFinite

/-!
# Composition with the verified optional-partial-Latin repair theorem

The only small-error assumption here concerns the explicit finite graph count
`frameError`; no chart is supplied. The density/Xi hypotheses of W have NOT yet
been proved to imply this count bound. In particular this is not ME and not a
resolution of the original singleton problem.
-/
noncomputable section
namespace FanoExtraction
open BinaryPolarity LatinRepair
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Optional

/-- Reconcile the W convention with the public repair API, retaining exactly
the combined error parameter rather than doubling it. -/
theorem exists_power_two_from_combined {m : ℕ}
    (L : OptionPartialLatin (Fin m) (Fin m) (Fin m)) (hm : 0 < m) {E : ℝ}
    (hcomb : (L.H : ℝ) / (m : ℝ)^2 + (allBadCount L : ℝ) / (m : ℝ)^3 ≤ E)
    (hsmall : E ≤ 1 / 490000) :
    ∃ k : ℕ, (1 - 7 * Real.sqrt E) * (m : ℝ) ≤ ((2^k : ℕ) : ℝ) ∧
      ((2^k : ℕ) : ℝ) ≤ (m : ℝ) / (1 - 10 * (7 * Real.sqrt E)) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let eps : ℝ := (L.H : ℝ) / (m : ℝ)^2
  let delta : ℝ := E - eps
  have he : eps + delta = E := by dsimp [delta]; ring
  have hH : (L.H : ℝ) ≤ eps * (Fintype.card (Fin m) : ℝ)^2 := by
    simp only [Fintype.card_fin]
    dsimp [eps]
    rw [div_mul_cancel₀ _ (ne_of_gt (pow_pos hm' 2))]
  have hb : (L.B : ℝ) / (m : ℝ)^3 ≤ (allBadCount L : ℝ) / (m : ℝ)^3 :=
    div_le_div_of_nonneg_right (by exact_mod_cast B_le_allBadCount L) (by positivity)
  have hB : (L.B : ℝ) ≤ delta * (Fintype.card (Fin m) : ℝ)^3 := by
    simp only [Fintype.card_fin]
    apply (div_le_iff₀ (pow_pos hm' 3)).mp
    dsimp [delta,eps]
    linarith
  have h := L.exists_power_two_in_interval rfl rfl hH hB (by rwa [he])
  simpa only [he,Fintype.card_fin] using h

end Optional

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- End-to-end finite graph-to-binary-size interface. Its hypotheses are only
ordinary graph freeness, degree/order/count inequalities, and positivity. -/
theorem graph_order_interval {D m : ℕ} (hdeg : ∀ v, G.degree v ≤ D) (hDm : D ≤ m)
    (hm : 0 < m) (hfree : H2.Free G) (hT : 0 < frameCount G)
    (hsmall : frameError G D m ≤ 1 / 490000) :
    ∃ k : ℕ, (1 - 7 * Real.sqrt (frameError G D m)) * (m : ℝ) ≤ ((2^k : ℕ) : ℝ) ∧
      ((2^k : ℕ) : ℝ) ≤ (m : ℝ) / (1 - 10 * (7 * Real.sqrt (frameError G D m))) := by
  obtain ⟨L,hL⟩ := finite_graph_to_latin G hdeg hDm hm hfree hT
  exact Optional.exists_power_two_from_combined L hm hL hsmall

/-- A concrete binary size gap, proved for all exponents, not a finite test. -/
lemma no_power_two_in_middle (j k : ℕ) :
    ¬ ((9/10 : ℝ) * ((3 * 2^j : ℕ) : ℝ) ≤ ((2^k : ℕ) : ℝ) ∧
       ((2^k : ℕ) : ℝ) ≤ (6/5 : ℝ) * ((3 * 2^j : ℕ) : ℝ)) := by
  rintro ⟨hl,hu⟩
  have hp : (0 : ℝ) < ((2^j : ℕ) : ℝ) := by positivity
  have hm : ((3 * 2^j : ℕ) : ℝ) = 3 * ((2^j : ℕ) : ℝ) := by push_cast; rfl
  rw [hm] at hl hu
  by_cases hk : k ≤ j+1
  · have hn : (2^k : ℕ) ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) hk
    have he : (2^(j+1) : ℕ) = 2 * 2^j := by rw [pow_succ]; ring
    rw [he] at hn
    have hn' : ((2^k : ℕ) : ℝ) ≤ 2 * ((2^j : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  · have hn : (2^(j+2) : ℕ) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have he : (2^(j+2) : ℕ) = 4 * 2^j := by rw [pow_add]; norm_num; ring
    rw [he] at hn
    have hn' : 4 * ((2^j : ℕ) : ℝ) ≤ ((2^k : ℕ) : ℝ) := by exact_mod_cast hn
    linarith

/-- An actual finite size-gap obstruction after composition. It is a lower bound
on the computed cell deficit, not an edge-density or unrestricted-Xi theorem. -/
theorem off_binary_frameError (j : ℕ) {D : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (hDm : D ≤ 3 * 2^j) (hfree : H2.Free G) (hT : 0 < frameCount G) :
    1 / 490000 < frameError G D (3 * 2^j) := by
  by_contra! hsmall
  have hm : 0 < (3 * 2^j : ℕ) := by positivity
  obtain ⟨k,hl,hu⟩ := graph_order_interval G hdeg hDm hm hfree hT hsmall
  let E := frameError G D (3 * 2^j)
  have hE : 0 ≤ E := frameError_nonneg G D _
  have hs : 0 ≤ Real.sqrt E := Real.sqrt_nonneg E
  have hsq : (Real.sqrt E)^2 = E := Real.sq_sqrt hE
  have hsbound : Real.sqrt E ≤ 1/700 := by dsimp [E] at *; nlinarith
  have hden : 0 < 1 - 10 * (7 * Real.sqrt E) := by nlinarith
  have hm' : (0 : ℝ) ≤ ((3 * 2^j : ℕ) : ℝ) := by positivity
  have hq : (0 : ℝ) ≤ ((2^k : ℕ) : ℝ) := by positivity
  have hsm : 7 * Real.sqrt E * ((3 * 2^j : ℕ) : ℝ) ≤ (1/100) * ((3 * 2^j : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hm'
  have hsq' : 10 * (7 * Real.sqrt E) * ((2^k : ℕ) : ℝ) ≤ (1/10) * ((2^k : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hq
  have hu' := (le_div_iff₀ hden).mp hu
  exact no_power_two_in_middle j k ⟨by dsimp [E] at *; nlinarith,
    by dsimp [E] at *; nlinarith⟩

end FanoExtraction
