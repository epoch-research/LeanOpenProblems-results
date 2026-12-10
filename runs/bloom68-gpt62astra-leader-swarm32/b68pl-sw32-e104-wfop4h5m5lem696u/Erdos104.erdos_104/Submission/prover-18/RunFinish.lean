import Submission.RunCriterion

/-! A uniform quota follows from the cumulative run estimate and the balanced-node law.
The envelope is for the *cubed* density. Its cube root is the coefficient of `weight`
in the node law. -/
namespace Erdos104.RunSidon
open RunExits

private lemma mass_le_width_sq {P : Profile} {d n : ℕ} (hc : P.Caps d) (hs : P.size ≤ n) :
    P.m ≤ d * n^2 := by
  have ha := P.size_bounds.1.trans hs
  have hb := P.size_bounds.2.1.trans hs
  simpa only [sq, Nat.mul_assoc] using
    hc.1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left d ha) hb)

private lemma vol_pos_of_mass {P : Profile} {d : ℕ} (hc : P.Caps d) (hm : 0 < P.m) :
    0 < P.vol := by
  have ha := Nat.pos_of_mul_pos_left (hm.trans_le hc.2.2)
  have hb := Nat.pos_of_mul_pos_left (hm.trans_le hc.1)
  have hcp := Nat.pos_of_mul_pos_left (hm.trans_le hc.2.1)
  unfold Profile.vol
  positivity

private lemma density_of_bad {P : Profile} {d j n : ℕ} (hc : P.Caps d) (hj : 0 < j)
    (hs : P.size ≤ n) (hbad : n^2 < j * P.m) : 1 / (j : ℝ)^3 ≤ P.density := by
  have hm := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hbad)
  have hv := vol_pos_of_mass hc hm
  obtain ⟨ha, hb, hcp⟩ := P.size_bounds
  have hvn : P.vol ≤ (n : ℝ) * n * n := by
    unfold Profile.vol
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (ha.trans hs) (hb.trans hs)) (hcp.trans hs)
  apply (div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hj : (0 : ℝ) < j) 3) (sq_pos_of_pos hv)).mpr
  rw [one_mul]
  calc
    P.vol^2 ≤ ((n : ℝ) * n * n)^2 := pow_le_pow_left₀ hv.le hvn 2
    _ = ((n : ℝ)^2)^3 := by ring
    _ ≤ ((j : ℝ) * P.m)^3 := pow_le_pow_left₀ (sq_nonneg _) (by exact_mod_cast hbad.le) 3
    _ = (P.m : ℝ)^3 * (j : ℝ)^3 := by ring

/-- Violations at arbitrarily large padding widths also have unbounded actual width:
otherwise the caps bound their mass independently of the padding. -/
private lemma attains_of_bad {X : Type*} {D : Diagram X} {d j : ℕ}
    (hc : ∀ x, (D.p x).Caps d) (hj : 0 < j)
    (bad : ∀ N : ℕ, ∃ (x : X) (n : ℕ), N ≤ n ∧ (D.p x).size ≤ n ∧ n^2 < j * (D.p x).m) :
    D.Attains (1 / (j : ℝ)^3) := by
  intro s
  obtain ⟨x, n, hn, hs, hb⟩ := bad (j * (d * s^2) + 1)
  refine ⟨x, ?_, density_of_bad (hc x) hj hs hb⟩
  by_contra! hsmall
  have hm := Nat.mul_le_mul_left j (mass_le_width_sq (hc x) hsmall.le)
  have hsq := Nat.le_self_pow (n := 2) (by decide) n
  omega

private lemma density_ratio (P : Profile) : P.density = ((P.m : ℝ) / weight P)^3 := by
  have hc : (weight P)^3 = P.vol^2 :=
    ParabolicCells.geom_cube (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [Profile.density, div_pow, hc]

private lemma weight_pos {P : Profile} (hv : 0 < P.vol) : 0 < weight P :=
  Real.rpow_pos_of_pos hv _

private lemma density_le_cube {P : Profile} {t : ℝ} (hv : 0 < P.vol) :
    P.density ≤ t^3 ↔ (P.m : ℝ) ≤ t * weight P := by
  rw [density_ratio, Odd.pow_le_pow (by decide : Odd 3), div_le_iff₀ (weight_pos hv)]

private lemma cube_le_density {P : Profile} {t : ℝ} (hv : 0 < P.vol) :
    t^3 ≤ P.density ↔ t * weight P ≤ (P.m : ℝ) := by
  rw [density_ratio, Odd.pow_le_pow (by decide : Odd 3), le_div_iff₀ (weight_pos hv)]

/-- A positive lower density controls the shape of the parent; at large enough
width it also rules out the linear-mass case. -/
private lemma parent_bounds {P : Profile} {d : ℕ} {δ : ℝ} (hc : P.Caps d)
    (hδ : 0 < δ) (hden : δ ≤ P.density) (hs : (d : ℝ)^2 / δ < P.size) :
    P.size < P.m ∧ (P.size : ℝ)^2 ≤ (d : ℝ)^3 / δ * weight P := by
  have hscale : δ * (P.size : ℝ)^2 ≤ (d : ℝ)^2 * P.m :=
    (mul_le_mul_of_nonneg_right hden (sq_nonneg _)).trans (P.scaled_mass hc)
  constructor
  · by_contra! hm
    have hms := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm : (P.m : ℝ) ≤ P.size) (sq_nonneg (d : ℝ))
    have hpos : (0 : ℝ) < P.size := (div_nonneg (sq_nonneg _) hδ.le).trans_lt hs
    have hlt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hs) hpos
    linarith only [hscale, hms, hlt]
  · have hm := (density_le_cube (P.vol_pos (hδ.trans_le hden))).mp (P.ceiling hc)
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    calc
      _ = δ * (P.size : ℝ)^2 := mul_comm ..
      _ ≤ (d : ℝ)^2 * P.m := hscale
      _ ≤ (d : ℝ)^2 * (d * weight P) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ = _ := by ring

/-- Uniform subquadratic mass, measured against any padding `n` of the actual width. -/
theorem diagram_quota {X : Type*} (D : Diagram X) {d : ℕ} (hd : 0 < d)
    (hcap : ∀ x, (D.p x).Caps d)
    (hcum : ∀ η : ℝ, 0 < η → η ≤ 1/4 → D.Cumulative d η) (hnode : NodeLaw D) :
    ∀ j : ℕ, ∃ N : ℕ, ∀ (x : X) (n : ℕ), N ≤ n → (D.p x).size ≤ n → j * (D.p x).m ≤ n^2 := by
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨0, fun _ _ _ _ => by simp⟩
  by_contra! bad
  let δ : ℝ := 1 / (j : ℝ)^3 / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hf : D.Attains (2 * δ) := by
    rw [show 2 * δ = 1 / (j : ℝ)^3 by dsimp [δ]; ring]
    exact attains_of_bad hcap hj bad
  obtain ⟨henv, _, hu, _⟩ := D.asymptote hcap hf
  have henv_pos : 0 < D.envelope := (mul_pos (by norm_num) hδ).trans_le henv
  let ρ := D.envelope^(1/3 : ℝ)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos henv_pos _
  have hcube : ρ^3 = D.envelope := by
    simpa [ρ, one_div] using Real.rpow_inv_natCast_pow (n := 3) henv_pos.le (by decide)
  obtain ⟨η, hη, hη4, hcut⟩ := Diagram.choose_cut hd hδ
  let K := (d : ℝ)^3 / δ
  obtain ⟨g⟩ := ParabolicCells.tolerance hρ hη K
  obtain ⟨Nlaw, hlaw⟩ := hnode η ρ K hη (by linarith only [hη4]) hρ g

  -- Fix the tolerance first. Then a single mass cutoff works for every large child.
  have hplus : D.envelope < (ρ + g.r)^3 := by
    rw [← hcube, Odd.pow_lt_pow (by decide : Odd 3)]
    exact lt_add_of_pos_right _ g.pos
  obtain ⟨Nu, hNu⟩ := hu _ (sub_pos.mpr hplus)
  let L := d * Nu^2
  have hupper (y : X) (hL : L < (D.p y).m) : (↑(D.p y).m : ℝ) ≤ (ρ + g.r) * weight (D.p y) := by
    have hy : Nu ≤ (D.p y).size := by
      by_contra! hsmall
      exact (not_le_of_gt hL) (mass_le_width_sq (hcap y) hsmall.le)
    apply (density_le_cube (vol_pos_of_mass (hcap y) (Nat.zero_lt_of_lt hL))).mp
    linarith only [hNu y hy]

  -- Use the lower side of the same tolerance, keeping a fixed lower bound δ as well.
  have hminus : (ρ - g.r)^3 < D.envelope := by
    rw [← hcube, Odd.pow_lt_pow (by decide : Odd 3)]
    exact sub_lt_self _ g.pos
  let β := min δ (D.envelope - (ρ - g.r)^3)
  have hβ : 0 < β := lt_min hδ (sub_pos.mpr hminus)
  obtain ⟨Ns, hNs⟩ := exists_nat_gt ((d : ℝ)^2 / δ)
  obtain ⟨x, hx, hnear, hbal⟩ := D.balanced_extremizers hd hcap hδ hf hη hη4 hcut
    (hcum η hη hη4) β hβ (Nlaw + 2 * (g.h * L)^2 + Ns)
  have hden : δ ≤ (D.p x).density := by
    linarith only [henv, hnear, show β ≤ δ from min_le_left ..]
  have hlo : (ρ - g.r)^3 ≤ (D.p x).density := by
    linarith only [hnear, show β ≤ D.envelope - (ρ - g.r)^3 from min_le_right ..]
  obtain ⟨hm, hK⟩ := parent_bounds (hcap x) hδ hden (hNs.trans_le (Nat.cast_le.mpr (by omega)))
  have hmass := (cube_le_density ((D.p x).vol_pos (hδ.trans_le hden))).mp hlo
  exact hlaw x L (by omega) (by omega) hm hK hmass (fun y _ hy => hupper y hy) hbal

end Erdos104.RunSidon
