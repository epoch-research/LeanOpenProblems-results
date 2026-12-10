import Submission.InvBase

/-!
# Tilted square estimate

Weights on incidences pointing to `U` have a floor. Separate the two endpoint
shores so that this floor is harmless except at overweight pairs in `U × U`.
The error counts are directed, including the ordered low/low square count in
`InvBase` (there is no further multiplicity factor).
-/

namespace Inv713
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

/-- Total error used for each of the two shore estimates. -/
def tiltErr (G : SimpleGraph V) (U : Finset V) (L r : ℕ) : ℕ :=
  mass G + heavySum G L + lowSquares G L + badMass G U (fun v w ↦ r < cd G v w)

/-- Total weight of directed incidences, with the floor depending on the target. -/
def tiltDirected (G : SimpleGraph V) (U : Finset V) (L r : ℕ) : ℝ :=
  ∑ x, ∑ v ∈ nb G x, raiseWt G U L r x v

theorem raiseWt_nonneg (G : SimpleGraph V) (U : Finset V) (L r : ℕ) (x v : V) :
    0 ≤ raiseWt G U L r x v :=
  (inv_nonneg.mpr (Real.sqrt_nonneg _)).trans (le_max_left ..)

theorem raiseWt_le_one (G : SimpleGraph V) (U : Finset V) (L r : ℕ) (hr : 0 < r) (x v : V) :
    raiseWt G U L r x v ≤ 1 := by
  apply max_le
  · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
  · by_cases hv : v ∈ U
    · simpa only [if_pos hv] using inv_le_one_of_one_le₀
        (Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ r by exact_mod_cast hr))
    · simp [hv]

private def lowOpp (G : SimpleGraph V) (L : ℕ) (v w x : V) : Finset V :=
  (co G v w).filter (fun z ↦ z ≠ x ∧ cd G x z < L)

private def lowCharge (G : SimpleGraph V) (L : ℕ) (v w : V) : ℕ :=
  if v ≠ w ∧ cd G v w < L then ∑ x ∈ co G v w, (lowOpp G L v w x).card else 0

/-- A dirty wedge has distinct endpoints and either high endpoints or a low
opposite diagonal at its center. It is counted only for `x ∈ co G v w`. -/
def tiltDirty (G : SimpleGraph V) (L : ℕ) (v w x : V) : Prop :=
  v ≠ w ∧ (hi G L v w ∨ ∃ z ∈ co G v w, z ≠ x ∧ cd G x z < L)

/-- Count dirty ordered wedges, charging at most one unit per high wedge or
ordered low/low square. In `lowSquares` the outer diagonal is `v,w`. -/
theorem tilt_dirty_count_le (G : SimpleGraph V) (L : ℕ) :
    (∑ v, ∑ w, ((co G v w).filter (tiltDirty G L v w)).card) ≤
      heavySum G L + lowSquares G L := by
  have bound (v w : V) : ((co G v w).filter (tiltDirty G L v w)).card ≤
      (if hi G L v w then cd G v w else 0) + lowCharge G L v w := by
    by_cases hh : hi G L v w
    · simp only [if_pos hh]
      exact (card_le_card (filter_subset _ _)).trans (Nat.le_add_right (cd G v w) _)
    by_cases heq : v = w
    · subst w
      rw [card_filter]
      simp [tiltDirty]
    have hl : cd G v w < L := lt_of_not_ge fun h ↦ hh ⟨heq, h⟩
    rw [if_neg hh, zero_add, lowCharge, if_pos ⟨heq, hl⟩, card_filter]
    refine sum_le_sum fun x _ ↦ ?_
    by_cases hx : tiltDirty G L v w x
    · obtain ⟨z, hz, hzx, hlz⟩ := hx.2.resolve_left hh
      rw [if_pos hx]
      exact card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hzx, hlz⟩⟩
    · simp [hx]
  calc
    _ ≤ ∑ v, ∑ w, ((if hi G L v w then cd G v w else 0) + lowCharge G L v w) :=
      sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ bound v w
    _ = _ := by simp only [sum_add_distrib, heavySum, lowSquares, lowCharge, lowOpp]

private def uuCharge (G : SimpleGraph V) (U : Finset V) (r : ℕ) (v w : V) : ℕ :=
  if v ∈ U then if w ∈ U then if v ≠ w ∧ r < cd G v w then cd G v w else 0 else 0 else 0

private def pairCharge (G : SimpleGraph V) (U : Finset V) (L r : ℕ) (v w : V) : ℕ :=
  (if w = v then (nb G v).card else 0) + (if hi G L v w then cd G v w else 0) +
    lowCharge G L v w + uuCharge G U r v w

private theorem sum_pairCharge (G : SimpleGraph V) (U : Finset V) (L r : ℕ) :
    (∑ v, ∑ w, pairCharge G U L r v w) = tiltErr G U L r := by
  have hU (v : V) : (∑ w, uuCharge G U r v w) =
      if v ∈ U then ∑ w ∈ U, if v ≠ w ∧ r < cd G v w then cd G v w else 0 else 0 := by
    by_cases hv : v ∈ U <;> simp [uuCharge, hv]
  simp only [pairCharge, sum_add_distrib, hU, sum_ite_mem_eq, sum_ite_eq', mem_univ,
    if_true, tiltErr, mass, lowCharge, lowOpp, lowSquares, heavySum, badMass]
  congr 1
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦ ?_
  by_cases hh : v ≠ w ∧ r < cd G v w <;> simp [hh]

/-- At a clean center, every other common neighbor is a high mate on *both*
incidences. -/
private theorem clean_cd_le (G : SimpleGraph V) (L : ℕ) {v w x : V}
    (hx : x ∈ co G v w) (hclean : lowOpp G L v w x = ∅) :
    cd G v w ≤ 1 + h G L x v ∧ cd G v w ≤ 1 + h G L x w := by
  have hsub (y : V) (hy : co G v w ⊆ nb G y) : (co G v w).erase x ⊆ mates G L x y := by
    intro z hz
    obtain ⟨hzx, hzc⟩ := mem_erase.mp hz
    refine mem_filter.mpr ⟨hy hzc, hzx.symm, ?_⟩
    by_contra! hl
    have : z ∈ lowOpp G L v w x := mem_filter.mpr ⟨hzc, hzx, hl⟩
    simp [hclean] at this
  have hm (y : V) (hy : co G v w ⊆ nb G y) : cd G v w ≤ 1 + h G L x y := by
    unfold h cd
    have hc := card_le_card (hsub y hy)
    have he := card_erase_add_one hx
    omega
  exact ⟨hm v inter_subset_left, hm w inter_subset_right⟩

private theorem raised_le_inv_sqrt (G : SimpleGraph V) (U : Finset V) (L r : ℕ) (x v : V)
    {c : ℕ} (hc : 0 < c) (hh : c ≤ 1 + h G L x v) (hfloor : v ∈ U → c ≤ r) :
    raiseWt G U L r x v ≤ (Real.sqrt c)⁻¹ := by
  have hp : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hc)
  apply max_le
  · exact inv_anti₀ hp (Real.sqrt_le_sqrt (by exact_mod_cast hh))
  · by_cases hv : v ∈ U
    · simpa only [if_pos hv] using inv_anti₀ hp
        (Real.sqrt_le_sqrt (show (c : ℝ) ≤ r by exact_mod_cast hfloor hv))
    · simp [hv, inv_nonneg.mpr hp.le]

private theorem pair_weight_le (G : SimpleGraph V) (U : Finset V) (L r : ℕ) (hr : 0 < r)
    (v w : V) (hsame : v ∈ U ↔ w ∈ U) :
    (∑ x ∈ co G v w, raiseWt G U L r x v * raiseWt G U L r x w) ≤
      1 + (pairCharge G U L r v w : ℝ) := by
  have h1 (x : V) : raiseWt G U L r x v * raiseWt G U L r x w ≤ 1 := by
    simpa using mul_le_mul (raiseWt_le_one G U L r hr x v) (raiseWt_le_one G U L r hr x w)
      (raiseWt_nonneg ..) zero_le_one
  have hall : (∑ x ∈ co G v w, raiseWt G U L r x v * raiseWt G U L r x w) ≤ cd G v w := by
    simpa [cd] using sum_le_sum (s := co G v w) (fun x _ ↦ h1 x)
  have hcovers (hh : cd G v w ≤ pairCharge G U L r v w) :
      (∑ x ∈ co G v w, raiseWt G U L r x v * raiseWt G U L r x w) ≤
        1 + (pairCharge G U L r v w : ℝ) := by
    have hc : (cd G v w : ℝ) ≤ pairCharge G U L r v w := by exact_mod_cast hh
    linarith
  by_cases heq : w = v
  · subst w
    apply hcovers
    simp [pairCharge, cd, co]
    omega
  by_cases hhi : hi G L v w
  · apply hcovers
    simp [pairCharge, heq, hhi]
    omega
  by_cases hbad : v ∈ U ∧ r < cd G v w
  · apply hcovers
    simp [pairCharge, uuCharge, hbad.1, hsame.mp hbad.1, Ne.symm heq, hbad.2]
  have hlow : cd G v w < L := by
    by_contra! hn
    exact hhi ⟨(Ne.symm heq), hn⟩
  have hfloor (hv : v ∈ U) : cd G v w ≤ r := le_of_not_gt (fun hc ↦ hbad ⟨hv, hc⟩)
  have hw (x : V) (hx : x ∈ co G v w) : raiseWt G U L r x v * raiseWt G U L r x w ≤
      (cd G v w : ℝ)⁻¹ + ((lowOpp G L v w x).card : ℝ) := by
    have hc : 0 < cd G v w := card_pos.mpr ⟨x, hx⟩
    by_cases hem : lowOpp G L v w x = ∅
    · obtain ⟨hv, hw⟩ := clean_cd_le G L hx hem
      calc
        _ ≤ (Real.sqrt (cd G v w))⁻¹ * (Real.sqrt (cd G v w))⁻¹ :=
          mul_le_mul (raised_le_inv_sqrt G U L r x v hc hv hfloor)
            (raised_le_inv_sqrt G U L r x w hc hw (fun hwu ↦ hfloor (hsame.mpr hwu)))
            (raiseWt_nonneg ..) (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = (cd G v w : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hem)
      apply (h1 x).trans
      have hpos' : (1 : ℝ) ≤ (lowOpp G L v w x).card := by exact_mod_cast hpos
      have hinv : 0 ≤ (cd G v w : ℝ)⁻¹ := by positivity
      linarith
  have hunit : (cd G v w : ℝ) * (cd G v w : ℝ)⁻¹ ≤ 1 := by
    by_cases hz : cd G v w = 0 <;> simp [hz]
  calc
    _ ≤ ∑ x ∈ co G v w, ((cd G v w : ℝ)⁻¹ + ((lowOpp G L v w x).card : ℝ)) := sum_le_sum hw
    _ = (cd G v w : ℝ) * (cd G v w : ℝ)⁻¹ + (lowCharge G L v w : ℝ) := by
      rw [lowCharge, if_pos ⟨Ne.symm heq, hlow⟩]
      simp [sum_add_distrib, cd, nsmul_eq_mul]
    _ ≤ 1 + (lowCharge G L v w : ℝ) := add_le_add_left hunit _
    _ ≤ _ := by
      gcongr
      exact_mod_cast (show lowCharge G L v w ≤ pairCharge G U L r v w by unfold pairCharge; omega)

/-- Expand and rotate the three indices of the weighted wedge sum. -/
private theorem wedge_expand (G : SimpleGraph V) (C : Finset V) (f : V → V → ℝ) :
    (∑ x, (∑ v ∈ nb G x ∩ C, f x v)^2) =
      ∑ v ∈ C, ∑ w ∈ C, ∑ x ∈ co G v w, f x v * f x w := by
  let g (x v : V) : ℝ := if v ∈ nb G x then f x v else 0
  have hs (x : V) : ∑ v ∈ nb G x ∩ C, f x v = ∑ v ∈ C, g x v := by
    rw [inter_comm]; exact (sum_ite_mem C (nb G x) _).symm
  have hp (v w : V) : (∑ x, g x v * g x w) = ∑ x ∈ co G v w, f x v * f x w := by
    rw [← sum_ite_mem_eq (co G v w) (fun x ↦ f x v * f x w)]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [g, mem_nb, mem_co, G.adj_comm v x, G.adj_comm w x]
    split_ifs <;> simp_all
  calc
    _ = ∑ x, ∑ v ∈ C, ∑ w ∈ C, g x v * g x w := by simp_rw [hs, sq, sum_mul, mul_sum]
    _ = ∑ v ∈ C, ∑ w ∈ C, ∑ x, g x v * g x w :=
      sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)
    _ = _ := sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ hp ..

/-- The sharp shore estimate, including the diagonal, high diagonals,
ordered low squares, and overweight `UU` error. No condition on `L` is needed. -/
theorem tilt_square_le (G : SimpleGraph V) (U C : Finset V) (L r : ℕ) (hr : 0 < r)
    (hC : C = U ∨ C = Uᶜ) :
    (∑ x, (∑ v ∈ nb G x ∩ C, raiseWt G U L r x v)^2) ≤
      (C.card : ℝ)^2 + (tiltErr G U L r : ℝ) := by
  have hm (v w : V) (hv : v ∈ C) (hw : w ∈ C) : v ∈ U ↔ w ∈ U := by
    rcases hC with rfl | rfl <;> simp_all
  have hsub : (∑ v ∈ C, ∑ w ∈ C, pairCharge G U L r v w) ≤ tiltErr G U L r := by
    rw [← sum_pairCharge]
    exact (sum_le_sum fun _ _ ↦ sum_le_sum_of_subset (subset_univ C)).trans
      (sum_le_sum_of_subset (subset_univ C))
  rw [wedge_expand]
  calc
    _ ≤ ∑ v ∈ C, ∑ w ∈ C, (1 + (pairCharge G U L r v w : ℝ)) :=
      sum_le_sum fun v hv ↦ sum_le_sum fun w hw ↦ pair_weight_le G U L r hr v w (hm v w hv hw)
    _ = (C.card : ℝ)^2 + ((∑ v ∈ C, ∑ w ∈ C, pairCharge G U L r v w : ℕ) : ℝ) := by
      simp [sum_add_distrib, sq]
    _ ≤ _ := by gcongr

end
end Inv713
