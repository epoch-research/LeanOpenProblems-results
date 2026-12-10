import Submission.NearAxisGap
import Submission.AxisSplitTree

/-! # Subquadratic bound at a finite near-axis aperture
For arbitrarily large sets of distinct marked 2+2 intersections, positive
quadratic density is incompatible with a slope aperture at most one over the
number of marked points. The dependence on the scale is removed by rank
localization in a separate step.  -/

namespace Erdos101.NearAxisGap

open scoped Classical
open AxisSplitTree EntropySplit.Law Finset
noncomputable section

private theorem log_inv_nonneg {η : ℝ} (hη : 0 < η) (hle : η ≤ 1) : 0 ≤ Real.log (1 / η) :=
  Real.log_nonneg ((le_div_iff₀ hη).2 (by simpa))

private theorem root_log_bound {η : ℝ} {n m : ℕ} (hη : 0 < η) (hn : 0 < n) (hm : 0 < m)
    (hd : η * (n:ℝ)^2 ≤ (m:ℝ)) :
    2 * Real.log n - Real.log m ≤ Real.log (1/η) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Real.log_le_log (mul_pos hη (pow_pos hn' 2)) hd
  rw [Real.log_mul hη.ne' (pow_ne_zero _ hn'.ne'), Real.log_pow] at h
  rw [Real.log_div one_ne_zero hη.ne', Real.log_one]
  norm_num at h ⊢
  linarith

/-- Geometry-level bound. Roster sizes count true labels (even if unused).
The aperture hypothesis at this stage is `ε * card α ≤ 1`. All choices of
finite labels and systems are quantified *after* the bound `N`.
Universe parameters on the three finite types are independent. -/
theorem uniform_small_aperture {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ n ≥ N,
    ∀ {α A B : Type*} [Fintype α] [Fintype A] [Fintype B] {ε : ℝ},
      Config α A B ε → Fintype.card A ≤ n → Fintype.card B ≤ n → ε * (Fintype.card α : ℝ) ≤ 1 →
      (Fintype.card α : ℝ) < η * (n:ℝ)^2 := by
  classical
  let γ := min η 1
  have hγ : 0 < γ := lt_min hη one_pos
  let K := Real.log (1/γ)
  have hK : 0 ≤ K := log_inv_nonneg hγ (min_le_right _ _)
  let T := 4*K+4
  let κ := orderDrift T
  have hκ : 0 < κ := orderDrift_pos T
  obtain ⟨N,H⟩ := uniform_density hK hκ hγ
  refine ⟨N+1, ?_⟩
  intro n hn α A B _ _ _ ε G ha hb hsmall
  have hn' : 0 < n := by omega
  have hdens : (Fintype.card α : ℝ) < γ * (n:ℝ)^2 := by
    by_contra! Hd
    have hmpos' := (mul_pos hγ (sq_pos_of_pos (show 0 < (n:ℝ) by exact_mod_cast hn'))).trans_le Hd
    have hmpos : 0 < Fintype.card α := by exact_mod_cast hmpos'
    let : Nonempty α := Fintype.card_pos_iff.mp hmpos
    let U : Finset α := univ
    have ha' : (G.rosterA U).card ≤ n := (card_le_univ _).trans ha
    have hb' : (G.rosterB U).card ≤ n := (card_le_univ _).trans hb
    have hroot : G.potential U ≤ K :=
      (G.potential_full_le ha hb).trans (root_log_bound hγ hn' hmpos Hd)
    have a : RosterOn U G.rosterA := by
      constructor
      · intro _ _ h _; exact G.horiz.roster_mono h
      · intro s _; exact G.card_le_rosterA_sq s
    have b : RosterOn U G.rosterB := by
      constructor
      · intro _ _ h _; exact G.vert.roster_mono h
      · intro s _; exact G.card_le_rosterB_sq s
    have cert : Certificate U G.rosterA G.rosterB G.potential T κ := by
      refine ⟨fun s _ => G.potential_nonneg s, ?_⟩
      intro s _ hs
      obtain ⟨c,hcs,hc,hd,hcolor,hdrop⟩ := G.exists_split_of_le hsmall s hs
      exact ⟨c,_,Cut.of_sdiff hcs hc hd hcolor (hdrop.2 T)⟩
    have q := H n (by omega) U _ _ _ a b ha' hb' hroot cert
    exact Hd.not_gt (by simpa [U] using q)
  exact hdens.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))

/-- Raw positions and slope/intercept coefficient pairs, suitable after rank localization. -/
theorem uniform_small_aperture_positions {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ n ≥ N,
    ∀ (P : Finset (ℝ × ℝ)) {ε : ℝ} (H : CoeffPair P ε Prod.fst Prod.snd)
      (V : CoeffPair P ε Prod.snd Prod.fst), H.names.card ≤ n → V.names.card ≤ n →
      ε * (P.card : ℝ) ≤ 1 → (P.card : ℝ) < η * (n:ℝ)^2 := by
  obtain ⟨N,HN⟩ := uniform_small_aperture hη
  refine ⟨N,?_⟩
  intro n hn P ε H V hA hB hsmall
  simpa only [Fintype.card_coe] using HN n hn (Config.ofPositions P H V)
    (by simpa only [Fintype.card_coe] using hA) (by simpa only [Fintype.card_coe] using hB)
    (by simpa only [Fintype.card_coe] using hsmall)

end
end Erdos101.NearAxisGap
