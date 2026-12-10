import Submission.E773.GramPositive

/-!
# Assembly of atomwise comparisons on a common Gram space

`u` is real, but its supplied expansion and both comparison estimates are complex.
The error hypotheses on pairs are **after** `offAvg` and **before** weighting. Its
normalization is `1 / I.card²`, not `1 / I.offDiag.card`. No comparison on the
omitted diagonal, nor reality of an individual cross-entry, is required.
-/

namespace E773.GramTransfer8

noncomputable section
open GramPositive
open scoped BigOperators ComplexConjugate

variable {ι ζ κ : Type*} [Fintype κ]

private theorem meanOn_weighted {α : Type*} (S : Finset α) (w : κ → ℂ) (f : κ → α → ℂ) :
    meanOn S (fun x => ∑ j, w j * f j x) = ∑ j, w j * meanOn S (f j) := by
  unfold meanOn
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, mul_div_assoc]

private theorem weighted_norm_le {w f : κ → ℂ} {B r : ℝ}
    (hw : (∑ j, ‖w j‖) ≤ B) (hr : 0 ≤ r) (hf : ∀ j, ‖f j‖ ≤ r) :
    ‖∑ j, w j * f j‖ ≤ B * r := calc
  _ ≤ ∑ j, ‖w j * f j‖ := norm_sum_le _ _
  _ ≤ ∑ j, ‖w j‖ * r := Finset.sum_le_sum fun j _ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf j) (norm_nonneg _)
  _ = (∑ j, ‖w j‖) * r := (Finset.sum_mul ..).symm
  _ ≤ _ := mul_le_mul_of_nonneg_right hw hr

/-- Expand only the *model* Gram entry; the physical expansion is an input. -/
private theorem model_gram_sum (Ω : Finset ζ) (w : κ → ℂ) (M : κ → ι → ζ → ℂ) (p : ι × ι) :
    gramEntry Ω (fun i z => ∑ j, w j * M j i z) p =
      ∑ t : κ × κ, (w t.1 * conj (w t.2)) *
        meanOn Ω (fun z => M t.1 p.1 z * conj (M t.2 p.2 z)) := by
  have h (z : ζ) : (∑ j, w j * M j p.1 z) * conj (∑ j, w j * M j p.2 z) =
      ∑ t : κ × κ, (w t.1 * conj (w t.2)) * (M t.1 p.1 z * conj (M t.2 p.2 z)) := by
    simp only [map_sum, map_mul, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  unfold gramEntry
  simp_rw [h]
  exact meanOn_weighted Ω (fun t : κ × κ => w t.1 * conj (w t.2))
    (fun t z => M t.1 p.1 z * conj (M t.2 p.2 z))

private theorem loss_le {x B err J : ℝ} (hx : x ≤ B) (hB : 0 ≤ B) (herr : 0 ≤ err) :
    x ^ 2 - B ^ 2 * (4 * err + err ^ 2 + 1 / J) ≤
      x ^ 2 - (2 * x + B * err) * (B * err) - B ^ 2 / J - B ^ 2 * err := by
  apply sub_nonneg.mp
  calc 0 ≤ B ^ 2 * err + 2 * (B - x) * (B * err) :=
        add_nonneg (mul_nonneg (sq_nonneg B) herr)
          (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (mul_nonneg hB herr))
       _ = _ := by ring

variable {I : Finset ι} {Ω : Finset ζ} {M : κ → ι → ζ → ℂ} {w m : κ → ℂ}
  {raw : κ → κ → ι × ι → ℂ} {u : ι × ι → ℝ} {B err : ℝ}

/-- Real lower bound for the evaluated signed physical expansion. The target `c`
may be complex. The atom index can be `Fin k` for any `k`, including zero. -/
theorem weighted_offAvg_lower {c : ℂ}
    (hI : 1 < I.card) (hΩ : Ω.Nonempty) (herr : 0 ≤ err)
    (hw : (∑ j, ‖w j‖) ≤ B) (hM : ∀ j i, i ∈ I → ∀ z ∈ Ω, ‖M j i z‖ ≤ 1)
    (hm : ∀ j, ‖jointMean I Ω (M j) - c * m j‖ ≤ err)
    (hp : ∀ j j', ‖offAvg I (raw j j') - offAvg I
      (fun p => meanOn Ω (fun z => M j p.1 z * conj (M j' p.2 z)))‖ ≤ err)
    (hu : ∀ p ∈ I.offDiag, (u p : ℂ) = ∑ j, ∑ j', w j * conj (w j') * raw j j' p)
    (hbound : ‖c * ∑ j, w j * m j‖ ≤ B) :
    ‖c * ∑ j, w j * m j‖ ^ 2 - B ^ 2 * (4 * err + err ^ 2 + 1 / (I.card : ℝ)) ≤
      offAvg I u := by
  let G (i : ι) (z : ζ) := ∑ j, w j * M j i z
  have hG (i : ι) (hi : i ∈ I) (z : ζ) (hz : z ∈ Ω) : ‖G i z‖ ≤ B := by
    simpa only [mul_one] using weighted_norm_le hw zero_le_one (fun j => hM j i hi z hz)
  have hmean : jointMean I Ω G = ∑ j, w j * jointMean I Ω (M j) :=
    meanOn_weighted (I ×ˢ Ω) w (fun j p => M j p.1 p.2)
  have hmG : ‖jointMean I Ω G - c * ∑ j, w j * m j‖ ≤ B * err := by
    have heq : jointMean I Ω G - c * ∑ j, w j * m j =
        ∑ j, w j * (jointMean I Ω (M j) - c * m j) := by
      rw [hmean, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact weighted_norm_le hw herr hm
  let C (t : κ × κ) := w t.1 * conj (w t.2)
  let H (t : κ × κ) (p : ι × ι) := meanOn Ω (fun z => M t.1 p.1 z * conj (M t.2 p.2 z))
  have hC : (∑ t, ‖C t‖) ≤ B ^ 2 := calc
    _ = (∑ j, ‖w j‖) ^ 2 := by
      simp only [C, Fintype.sum_prod_type, norm_mul, Complex.norm_conj, sq, Fintype.sum_mul_sum]
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hw 2
  have hphys : offAvg I (fun p => (u p : ℂ)) =
      offAvg I (fun p => ∑ t : κ × κ, C t * raw t.1 t.2 p) := by
    unfold offAvg
    congr 1
    exact Finset.sum_congr rfl fun p h => by simpa only [C, Fintype.sum_prod_type] using hu p h
  have hgram : gramEntry Ω G = fun p => ∑ t, C t * H t p := funext (model_gram_sum Ω w M)
  have hpair : ‖offAvg I (fun p => (u p : ℂ)) - offAvg I (gramEntry Ω G)‖ ≤ B ^ 2 * err := by
    rw [hphys, hgram]
    refine (norm_offAvg_weighted_sub_le I Finset.univ C (fun t => raw t.1 t.2) H
      (fun _ => err) (fun t _ => hp t.1 t.2)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hC herr
  have hB := (Finset.sum_nonneg (s := Finset.univ) (fun j _ => norm_nonneg (w j))).trans hw
  have hI' : I.Nonempty := Finset.card_pos.mp (by omega)
  refine (loss_le hbound hB herr).trans ?_
  simpa only [Complex.ofReal_re] using actual_lower_of_complex_close hI' hΩ hG hmG hpair

/-- A density can be inserted into each pair entry or applied after `offAvg`. -/
theorem offAvg_const_mul {K : Type*} [DivisionSemiring K] (I : Finset ι) (a : K)
    (f : ι × ι → K) : offAvg I (fun p => a * f p) = a * offAvg I f := by
  simp only [offAvg, ← Finset.mul_sum, mul_div_assoc]

/-- Externally scaled version. Here `m`, `raw` and `u` all have their *physical*,
unscaled normalizations. The normalized rows are `d * raw`, the normalized real
output is `d * u`, and the normalized target is `d * ∑ j, w j * m j`. -/
theorem density_offAvg_lower {d : ℝ}
    (hI : 1 < I.card) (hΩ : Ω.Nonempty) (herr : 0 ≤ err)
    (hw : (∑ j, ‖w j‖) ≤ B) (hM : ∀ j i, i ∈ I → ∀ z ∈ Ω, ‖M j i z‖ ≤ 1)
    (hm : ∀ j, ‖jointMean I Ω (M j) - (d : ℂ) * m j‖ ≤ err)
    (hp : ∀ j j', ‖(d : ℂ) * offAvg I (raw j j') - offAvg I
      (fun p => meanOn Ω (fun z => M j p.1 z * conj (M j' p.2 z)))‖ ≤ err)
    (hu : ∀ p ∈ I.offDiag, (u p : ℂ) = ∑ j, ∑ j', w j * conj (w j') * raw j j' p)
    (hbound : ‖(d : ℂ) * ∑ j, w j * m j‖ ≤ B) :
    ‖(d : ℂ) * ∑ j, w j * m j‖ ^ 2 - B ^ 2 * (4 * err + err ^ 2 + 1 / (I.card : ℝ)) ≤
      d * offAvg I u := by
  rw [← offAvg_const_mul]
  apply weighted_offAvg_lower (raw := fun j j' p => (d : ℂ) * raw j j' p)
    hI hΩ herr hw hM hm _ _ hbound
  · intro j j'; rw [offAvg_const_mul]; exact hp j j'
  · intro p h
    simp only [Complex.ofReal_mul, hu p h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => mul_left_comm ..

/-- Downstream real normalization. Take `μ` to be the physical mean and `F` the
physical conditional off-diagonal mean (or an angle mean identified with it).
`offAvg_eq_mass_mul_meanOn I u` supplies `hF` for `F := meanOn I.offDiag u`.
There is no division by `d`, nor a sign hypothesis on `μ` or `F`. -/
theorem density_normalized_lower {d μ F : ℝ}
    (hI : 1 < I.card) (hΩ : Ω.Nonempty) (herr : 0 ≤ err)
    (hw : (∑ j, ‖w j‖) ≤ B) (hM : ∀ j i, i ∈ I → ∀ z ∈ Ω, ‖M j i z‖ ≤ 1)
    (hm : ∀ j, ‖jointMean I Ω (M j) - (d : ℂ) * m j‖ ≤ err)
    (hp : ∀ j j', ‖(d : ℂ) * offAvg I (raw j j') - offAvg I
      (fun p => meanOn Ω (fun z => M j p.1 z * conj (M j' p.2 z)))‖ ≤ err)
    (hu : ∀ p ∈ I.offDiag, (u p : ℂ) = ∑ j, ∑ j', w j * conj (w j') * raw j j' p)
    (hμ : (μ : ℂ) = ∑ j, w j * m j) (hbound : |d * μ| ≤ B)
    (hF : offAvg I u = (((I.card : ℝ) - 1) / I.card) * F) :
    d ^ 2 * μ ^ 2 - B ^ 2 * (4 * err + err ^ 2 + 1 / (I.card : ℝ)) ≤
      d * ((I.card : ℝ) - 1) / I.card * F := by
  have hx : ‖(d : ℂ) * ∑ j, w j * m j‖ = |d * μ| := by
    rw [← hμ, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := density_offAvg_lower hI hΩ herr hw hM hm hp hu (hx.le.trans hbound)
  rw [hx, sq_abs, mul_pow, hF] at h
  exact h.trans_eq (by ring)

end
end E773.GramTransfer8
