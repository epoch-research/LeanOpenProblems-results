import Submission.Reduction.PACount

/-! Selection of an induced vertex set maximizing the power-normalized edge
count. `A` majorizes the normalized count on *every* set, including the empty set. -/
namespace PP.PA
open SimpleGraph Finset
noncomputable section
open Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

theorem exists_maximal_set {β M : ℝ} (hM : 0 < M) (hn : 0 < Fintype.card V)
    (hd : M * (Fintype.card V : ℝ)^(1+β) ≤ arcs G univ univ) :
    ∃ (s : Finset V) (A : ℝ), 0 < s.card ∧ M ≤ A ∧
      (arcs G s s : ℝ) = A * (s.card : ℝ)^(1+β) ∧
      ∀ w : Finset V, (arcs G w w : ℝ) ≤ A * (w.card : ℝ)^(1+β) := by
  let score (s : Finset V) := (arcs G s s : ℝ) / (s.card : ℝ)^(1+β)
  obtain ⟨s,hs⟩ := Finite.exists_max score
  have hfull : M ≤ score univ := by
    dsimp only [score,card_univ]; exact (le_div_iff₀ (by positivity)).mpr hd
  have hA : M ≤ score s := hfull.trans (hs _)
  have hspos : 0 < s.card := by
    by_contra! hz
    have he : s = ∅ := card_eq_zero.mp (by omega)
    simp [he,score,arcs] at hA
    linarith
  refine ⟨s,score s,hspos,hA,?_,?_⟩
  · exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hspos) _).ne').symm
  · intro w
    rcases w.eq_empty_or_nonempty with rfl|hw
    · have hnon := hM.le.trans hA; simp only [arcs,interedges_empty_left,card_empty,Nat.cast_zero]
      exact mul_nonneg hnon (Real.rpow_nonneg (by norm_num) _)
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hw.card_pos) _)).mp (hs w)

end
end PP.PA
