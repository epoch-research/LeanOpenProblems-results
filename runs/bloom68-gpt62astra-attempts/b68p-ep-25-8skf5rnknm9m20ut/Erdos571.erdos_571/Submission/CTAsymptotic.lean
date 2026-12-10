import Submission.CTLower

/-! Combine the two estimates at the single enlarged power, then give its
vertices `Fin` names. -/
namespace E571.CT.Template
open SimpleGraph Asymptotics Filter
noncomputable section

theorem attain (T : Template) {β : ℝ} (ha : 0 < Fintype.card T.I) (he : 0 < Fintype.card T.E)
    (hr : (Fintype.card T.I : ℝ) = (1-β)*Fintype.card T.E) (hu : T.Bounds β) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧ IsTheta atTop
      (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n:ℝ)^(1+β)) := by
  obtain ⟨t,N,ht,low⟩ := T.lower ha he
  obtain ⟨C,upper⟩ := (hu t ht).1
  have he' : (Fintype.card T.E : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hexp : 2-(Fintype.card T.I:ℝ)/Fintype.card T.E = 1+β := by rw [hr]; field_simp; ring
  rw [hexp] at low
  let H := (T.power t).graph
  let e := Fintype.equivFin (T.PV t)
  refine ⟨_, H.map e, Colorable.map e.toEmbedding (T.power t).bipartite, ?_⟩
  have eq (n : ℕ) : extremalNumber n (H.map e) = extremalNumber n H :=
    (extremalNumber_congr_right (Iso.map e H)).symm
  simp only [eq]
  constructor
  · apply isBigO_iff.mpr
    refine ⟨C, Filter.Eventually.of_forall ?_⟩
    intro n
    have bound := (extremalNumber_le_iff_of_nonneg (V := Fin n) H
      (m := (C:ℝ)*(Fintype.card (Fin n):ℝ)^(1+β)) (by positivity)).mpr
      (fun {G} _ hf ↦ upper G hf)
    simpa only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Fintype.card_fin] using bound
  · apply isBigO_iff''.mpr
    refine ⟨1/(8*2^(Fintype.card T.I)), by positivity, eventually_atTop.mpr ⟨N,?_⟩⟩
    intro n hn
    simpa only [Real.norm_eq_abs,Nat.abs_cast,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using low n hn

end
end E571.CT.Template
