import Submission.Extremal.F571Basic

/-! # What a finite-family bound does (and does not) give for one graph -/
namespace Family571
open SimpleGraph Finset Fintype Asymptotics Filter
noncomputable section
open Classical

/-- The graph `H` is fixed *before* the host and its order. -/
def UpperWitness (H : LGraph) (β : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
  ∀ G : SimpleGraph (Fin n), C * (n:ℝ)^β < (G.edgeFinset.card : ℝ) → H.2 ⊑ G

lemma upperWitness_iff (H : LGraph) (β : ℝ) : UpperWitness H β ↔
    (fun n : ℕ ↦ (extremalNumber n H.2 : ℝ)) =O[atTop] (fun n : ℕ ↦ (n:ℝ)^β) := by
  constructor
  · rintro ⟨C,hC,hh⟩
    apply IsBigO.of_bound C
    filter_upwards [hh] with n h
    simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have hle : (extremalNumber (Fintype.card (Fin n)) H.2 : ℝ) ≤ C * (n:ℝ)^β := by
      apply (extremalNumber_le_iff_of_nonneg H.2 (by positivity)).mpr
      intro G _ hf
      exact le_of_not_gt fun he ↦ hf (h G (by convert! he))
    simpa using hle
  · intro h
    obtain ⟨C,hC,h⟩ := isBigO_iff'.mp h
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with n hn
    simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hn
    intro G hg
    apply IsContained.of_extremalNumber_lt_card_edgeFinset
    have hlt := hn.trans_lt hg
    simpa using (Nat.cast_lt (α := ℝ)).mp hlt

/-- Every member inherits the lower bound. Extraction is valid iff one can
supply a uniform *upper* witness for that member, not merely a host-dependent member. -/
theorem member_theta_iff_upperWitness {F : Family} {H : LGraph} {β : ℝ} (hH : H ∈ F)
    (lower : (fun n : ℕ ↦ (n:ℝ)^β) =O[atTop] (fun n ↦ (extremalNumberForFamily n F : ℝ))) :
    ((fun n : ℕ ↦ (extremalNumber n H.2 : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n:ℝ)^β)) ↔ UpperWitness H β := by
  refine ⟨fun h ↦ (upperWitness_iff H β).mpr h.1,fun h ↦ ⟨(upperWitness_iff H β).mp h, lower.trans ?_⟩⟩
  apply IsBigO.of_bound 1
  apply Filter.Eventually.of_forall; intro n
  simpa using extremal_le_member hH n

/-- A sufficient structural criterion: some *member* embeds in every member.
Then simultaneous avoidance is exactly avoidance of that fixed member. -/
theorem extremal_eq_of_common_member {F : Family} {H : LGraph} (hH : H ∈ F)
    (hall : ∀ K ∈ F, H.2 ⊑ K.2) (n : ℕ) : extremalNumberForFamily n F = extremalNumber n H.2 := by
  apply (extremal_le_member hH n).antisymm
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff]
  intro G _ hf
  have hh : FamilyFree F G := fun K hK hc ↦ hf ((hall K hK).trans hc)
  convert! edges_le_extremal hh using 1
  apply edgeCard_irrel

end
end Family571
