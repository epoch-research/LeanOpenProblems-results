import Submission.Trident.PackingLimit
import Submission.Trident.PeelQuot
import Submission.Trident.RefineDegree

/-! # A near-design inside a peak trident-free sequence

Closed pencils supply disjoint clusters covering all but a vanishing fraction of the
vertices. Their complete-block quotient, with low degrees peeled, has the scale and
square-error bounds for the arithmetic stability theorem.
-/

namespace Trident.Descent
open SimpleGraph Fintype Finset Filter
open scoped Topology

open Classical in
/-- The conclusions needed at the one-sheet scale. -/
structure DesignQuotient (n m : ℕ → ℕ) (Q : ∀ i, SimpleGraph (Fin (m i))) : Prop where
  order : Tendsto (fun i => (25 : ℝ) * (m i : ℝ) / n i) atTop (𝓝 1)
  grows : Tendsto m atTop atTop
  no_flags (i : ℕ) (e : (Fin 7 ⊕ Fin 8) ↪ Fin (m i)) : ¬ F2Flags (Q i) e
  edges : Tendsto (fun i => 2 * ((Q i).edgeFinset.card : ℝ) / (m i : ℝ)^(3/2 : ℝ)) atTop (𝓝 1)
  excess_limit : Tendsto (fun i => (excess 1 (Q i) : ℝ) / (m i : ℝ)^2) atTop (𝓝 0)

private theorem rpow_three_halves {x : ℝ} (h : 0 ≤ x) : x ^ (3/2 : ℝ) = x * √x := by
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add' h (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- Numerical renormalization of the quotient volume. -/
private theorem rescale_volume {v n m D : ℝ} (hn : 0 < n) (hm : 0 < m) (hD : 0 < D) :
    (625*v/(n*D)) * (D / √(25*n)) / ((25*m/n)*√(25*m/n)) = v / m^(3/2:ℝ) := by
  rw [rpow_three_halves hm.le, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 25), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 25)]
  norm_num
  field_simp [hn.ne', hm.ne', hD.ne', (Real.sqrt_pos.mpr hn).ne', (Real.sqrt_pos.mpr hm).ne']
  <;> ring

open Classical in
/-- Descent to a peeled quotient in an arbitrary peak sequence. The input hypotheses
refer to the trimmed ordinary host, not a geometrically represented graph. -/
theorem exists_design_quotient_of_open {n D : ℕ → ℕ} {Gs H : ∀ i, SimpleGraph (Fin (n i))}
    (hn : Tendsto n atTop atTop) (refi : DegreeRefinement n 25 Gs H D)
    (hfree : ∀ i, tri.graph.Free (H i))
    (hopen : Tendsto (fun i => ((∑ l, openN (H i) 25 l : ℕ) : ℝ) /
      ((n i : ℝ) * (D i : ℝ)^3)) atTop (𝓝 0)) :
    ∃ (m : ℕ → ℕ) (Q : ∀ i, SimpleGraph (Fin (m i))), DesignQuotient n m Q := by
  classical
  obtain ⟨P,M,hcov,hM,hcore⟩ := exists_packing_limit n D H hn refi.cutoff_atTop (k := 25)
    (by decide) (.of_forall refi.degree_le) refi.vol_limit refi.badN_limit hopen
  let m (i : ℕ) := (P i).blocks.card
  let c (i : ℕ) := (P i).covered.card
  have hc (i : ℕ) : c i = 25 * m i := (P i).card_covered
  have hcn (i : ℕ) : c i ≤ n i := by simpa only [Fintype.card_fin] using card_le_univ (P i).covered
  have horder : Tendsto (fun i => 25 * (m i : ℝ) / n i) atTop (𝓝 1) := by
    change Tendsto (fun i => (c i : ℝ)/n i) atTop (𝓝 1) at hcov
    simpa only [hc, Nat.cast_mul, Nat.cast_ofNat] using hcov
  have hmfrac : Tendsto (fun i => (m i : ℝ) / n i) atTop (𝓝 (1/25)) := by
    exact (horder.div_const 25).congr fun i => by ring
  have hmTop : Tendsto m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (hmfrac.pos_mul_atTop (by norm_num) ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)).congr'
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hi.ne')
  choose Q hflag hex hcost hd using fun i => (P i).exists_peeled_quotient (H i) (hfree i)
  let K := 2 * (card tri.Vertex + 16)
  have hvlo : ∀ᶠ i in atTop,
      vol (H i) ≤ 625 * vol (Q i) + 2 * (n i - c i) * D i + 1250 * n i * M i + 625 * K * m i := by
    filter_upwards [hcore] with i hi
    have h := (P i).quotient_vol_bound (H i) (refi.degree_le i) hi
    simp only [Fintype.card_fin] at h
    have h' : vol ((P i).quotient (H i)) ≤ vol (Q i) + K * m i := hcost i
    change vol (H i) ≤ 25^2 * _ + 2 * (n i - c i) * D i + 2 * 25^2 * n i * M i at h
    nlinarith only [h,h']
  have hvhi (i : ℕ) : 625 * vol (Q i) ≤ c i * D i := by
    have hmaxG := (H i).maxDegree_le_of_forall_degree_le (D i) (fun v => refi.degree_le' i v)
    have hmax := ((P i).quotient_maxDegree_le (H i)).trans hmaxG
    have hsum : 25 * vol (Q i) ≤ m i * D i := calc
      _ = ∑ v : Fin (m i), 25 * (Q i).degree v := by change 25 * ∑ v : Fin (m i), (Q i).degree v = _; exact Finset.mul_sum ..
      _ ≤ ∑ _v : Fin (m i), D i := sum_le_sum fun v _ =>
        (Nat.mul_le_mul_left 25 (hd i v)).trans hmax
      _ = _ := by simp
    rw [hc]; nlinarith only [hsum]
  have hcost_norm : Tendsto (fun i => (625 : ℝ) * (K : ℝ) * ((m i : ℝ) / n i) * (1 / (D i : ℝ)))
      atTop (𝓝 0) := by
    have hInv := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp refi.cutoff_atTop).const_div_atTop (1:ℝ)
    simpa only [mul_zero, Function.comp_apply] using ((hmfrac.const_mul ((625:ℝ) * K)).mul hInv)
  have hleft : Tendsto (fun i => (vol (H i) : ℝ) / ((n i:ℝ) * D i) -
      2*(1 - (c i:ℝ)/n i) - 1250*((M i:ℝ)/D i) - 625*(K:ℝ)*((m i:ℝ)/n i)*(1/(D i:ℝ)))
      atTop (𝓝 1) := by
    simpa only [sub_self, mul_zero, sub_zero] using
      (((refi.vol_limit.sub ((hcov.const_sub 1).const_mul 2)).sub (hM.const_mul 1250)).sub hcost_norm)
  have hv : Tendsto (fun i => 625 * (vol (Q i) : ℝ) / ((n i:ℝ) * D i)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft hcov
    · filter_upwards [hvlo, hn.eventually_gt_atTop 0, refi.cutoff_atTop.eventually_gt_atTop 0] with i hi hni hdi
      have h := (Nat.cast_le (α := ℝ)).mpr hi
      push_cast [Nat.cast_sub (hcn i)] at h
      have hn' := (Nat.cast_pos (α := ℝ)).mpr hni
      have hd' := (Nat.cast_pos (α := ℝ)).mpr hdi
      field_simp [hn'.ne', hd'.ne']
      nlinarith only [h]
    · filter_upwards [hn.eventually_gt_atTop 0, refi.cutoff_atTop.eventually_gt_atTop 0] with i hi hi'
      change 625*(vol (Q i):ℝ) / ((n i : ℝ) * D i) ≤ (c i : ℝ) / n i
      rw [div_mul_eq_div_div, div_le_div_iff₀ (Nat.cast_pos.mpr hi') (Nat.cast_pos.mpr hi)]
      have hh : 625 * (vol (Q i) : ℝ) ≤ (c i : ℝ) * D i := by exact_mod_cast hvhi i
      rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr hi).ne']; exact hh
  refine ⟨m, Q, horder, hmTop, hflag, ?_, ?_⟩
  · apply (show Tendsto _ atTop (𝓝 (1 : ℝ)) by
      simpa only [one_mul, Real.sqrt_one, div_one] using
        (hv.mul refi.degree_scale).div (horder.mul horder.sqrt) (by norm_num)).congr'
    filter_upwards [hn.eventually_gt_atTop 0, hmTop.eventually_gt_atTop 0,
      refi.cutoff_atTop.eventually_gt_atTop 0] with i hi hmi hdi
    change _ = 2 * ((Q i).edgeFinset.card : ℝ) / (m i:ℝ)^(3/2:ℝ)
    rw [show 2 * ((Q i).edgeFinset.card : ℝ) = (vol (Q i) : ℝ) by rw [vol_eq_twice_card_edges]; push_cast; rfl]
    exact rescale_volume (v := (vol (Q i) : ℝ)) (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr hmi)
      (Nat.cast_pos.mpr hdi)
  · have hqe (i : ℕ) : excess 1 (Q i) ≤ excess 25 (H i) := by
      have hh := (P i).quotient_excess_bound (H i)
      have hh' := hex i
      omega
    have hup := refi.excess_limit.div (hmfrac.pow 2) (by norm_num)
    simp only [zero_div] at hup
    apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ hup
    filter_upwards [hn.eventually_gt_atTop 0, hmTop.eventually_gt_atTop 0] with i hi hmi
    have hn' := (Nat.cast_pos (α := ℝ)).mpr hi
    change _ ≤ (excess 25 (H i) : ℝ) / (n i : ℝ)^2 / ((m i : ℝ)/n i)^2
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hn'.ne')]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hqe i)) (sq_nonneg _)

end Trident.Descent
