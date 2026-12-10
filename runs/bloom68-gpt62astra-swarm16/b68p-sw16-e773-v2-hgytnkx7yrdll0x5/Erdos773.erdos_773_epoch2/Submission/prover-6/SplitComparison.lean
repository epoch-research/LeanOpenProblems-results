import Submission.SplitCaseBounds
import Submission.SplitActual

/-! The same retained-side selection is used in both axes of the relaxed Gram square.
The only count to estimate when either low set fails is the true count; when both low
sets pass but the shared carrier difference fails, both counts are estimated. -/
namespace Erdos773.SplitComparison
open Filter Finset SplitPhase SplitSelect SplitPSD SplitCaseBounds
noncomputable section
set_option exponentiation.threshold 2048

/-- Terms that must be small in the original, full four-frame test. -/
abbrev DroppedFour (M : ℕ) (P : Finset ℕ) (a b σ : ℝ) : Prop :=
  ∀ c d : Coeff, ¬(Ret (N M) a c ∧ Ret (N M) a d ∧ MajorD (N M) b (c.D-d.D)) →
    ‖poolPair P (S M) (L M) c.atom d.atom‖ ≤ (N M : ℝ)^(-σ)

/-- Terms that must be small in the full single-side box at the selected prime. -/
abbrev DroppedOne (M : ℕ) (P : Finset ℕ) (a b σ : ℝ) : Prop :=
  ∀ p∈P, ∀ c : Coeff, ¬(Ret (N M) a c ∧ MajorD (N M) b c.D) →
    ‖trueOne (S M) (L M) p c.atom‖ ≤ (N M : ℝ)^(-σ)

/-- One total lifted word per retained side; discarded sides have the identically zero word. -/
def chosen (n : ℕ) (a : ℝ) (c : Coeff) : LiftSide := by
  classical exact if Ret n a c then H n a c else fun _ _ _ ↦ 0

theorem of_cases {M : ℕ} {P : Finset ℕ} {a b u v w σ : ℝ} (hN : 1 ≤ (N M:ℝ))
    (hu : σ ≤ u) (hv : σ ≤ v) (hw : σ ≤ w) (hmixed : Mixed M P a b u)
    (h4 : DroppedFour M P a b v) (h1 : DroppedOne M P a b w) :
    SplitObserved.AtomComparison P (S M) (L M) (2*(N M : ℝ)^(-σ)) := by
  let n := N M
  let e := (n : ℝ)^(-σ)
  have weaken {q : ℝ} (hq : σ ≤ q) : (n : ℝ)^(-q) ≤ e :=
    Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hq)
  have he : 0 ≤ e := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hm4,hr4,hm1,hr1⟩ := hmixed
  have zeroLeft (c d : Coeff) (hc : ¬ Ret n a c) : relPair P (S M) (L M) (chosen n a c) (chosen n a d) = 0 := by
    simp [chosen, hc, relPair]
  have zeroRight (c d : Coeff) (hd : ¬ Ret n a d) : relPair P (S M) (L M) (chosen n a c) (chosen n a d) = 0 := by
    simp [chosen, hd, relPair]
  refine ⟨chosen n a, ?_, ?_⟩
  · intro c d
    by_cases hc : Ret n a c
    · by_cases hd : Ret n a d
      · simp only [chosen, if_pos hc, if_pos hd]
        by_cases hD : MajorD n b (c.D-d.D)
        · exact (hm4 c d hc hd hD).trans ((weaken hu).trans (by dsimp [e,n] at he ⊢; linarith))
        · have h := (h4 c d (fun q ↦ hD q.2.2)).trans (weaken hv)
          have h' := (hr4 c d hc hd hD).trans (weaken hu)
          exact (norm_sub_le _ _).trans ((add_le_add h h').trans_eq (two_mul e).symm)
      · rw [zeroRight c d hd,sub_zero]
        exact (h4 c d (fun q ↦ hd q.2.1)).trans ((weaken hv).trans (by dsimp [e,n] at he ⊢; linarith))
    · rw [zeroLeft c d hc,sub_zero]
      exact (h4 c d (fun q ↦ hc q.1)).trans ((weaken hv).trans (by dsimp [e,n] at he ⊢; linarith))
  · intro p hp c
    by_cases hc : Ret n a c
    · simp only [chosen,if_pos hc]
      by_cases hD : MajorD n b c.D
      · exact (hm1 p hp c hc hD).trans ((weaken hu).trans (by dsimp [e,n] at he ⊢; linarith))
      · have h := (h1 p hp c (fun q ↦ hD q.2)).trans (weaken hw)
        have h' := (hr1 p hp c hc hD).trans (weaken hu)
        exact (norm_sub_le _ _).trans ((add_le_add h' h).trans_eq (two_mul e).symm)
    · simp only [chosen, if_neg hc, rect_zero, zero_sub, norm_neg]
      exact (h1 p hp c (fun q ↦ hc q.1)).trans ((weaken hw).trans (by dsimp [e,n] at he ⊢; linarith))

/-- Power savings can be chosen separately for the two excluded true counts and for the
relaxed/major comparisons, provided the actual low/carrier cutoffs are fixed in common. -/
theorem eventually_of_dropped {μ : ℕ → ℕ} {p : ℕ → Finset ℕ} (hM : Tendsto μ atTop atTop)
    (hp : ∀ᶠ k in atTop, (p k).Nonempty ∧ PrimePool (μ k) (p k))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (room : 1000*(b+6*a) ≤ 1)
    (four : ∃ v : ℝ, 0 < v ∧ ∀ᶠ k in atTop, DroppedFour (μ k) (p k) a b v)
    (one : ∃ w : ℝ, 0 < w ∧ ∀ᶠ k in atTop, DroppedOne (μ k) (p k) a b w) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ k in atTop,
      SplitObserved.AtomComparison (p k) (S (μ k)) (L (μ k)) (2 * (N (μ k) : ℝ)^(-σ)) := by
  obtain ⟨v,hv,h4⟩ := four
  obtain ⟨w,hw,h1⟩ := one
  obtain ⟨u,hu,hmix⟩ := eventually_mixed_of_room ha hb room
  refine ⟨min u (min v w), lt_min hu (lt_min hv hw), ?_⟩
  filter_upwards [h4,h1,hp,hM.eventually hmix,hM.eventually_ge_atTop 1] with k h₄ h₁ hp' hm' hk
  apply of_cases _ (min_le_left ..) ((min_le_right ..).trans (min_le_left ..))
    ((min_le_right ..).trans (min_le_right ..)) (hm' _ hp'.1 hp'.2) h₄ h₁
  exact_mod_cast Nat.one_le_pow 1000 _ (by omega)

/-- An analytic disjointness of cases suffices for the actual terminal form, with no
positivity or near-boundedness demanded of either signed scalar model. -/
theorem actual_of_dropped {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (room : 1000*(b+6*a) ≤ 1)
    (four : ∃ v : ℝ, 0 < v ∧ ∀ᶠ k in atTop, DroppedFour (FlatScale.M k) (FlatScale.P k) a b v)
    (one : ∃ w : ℝ, 0 < w ∧ ∀ᶠ k in atTop, DroppedOne (FlatScale.M k) (FlatScale.P k) a b w) :
    Terminal.StructuredPositive ActualLaw.Q := by
  let h := SplitActual.trueInputs
  exact SplitActual.structuredPositive (eventually_of_dropped h.hM
    (.of_forall fun k ↦ ⟨h.hP k, h.hp k⟩) ha hb room four one)

end
end Erdos773.SplitComparison
