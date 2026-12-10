import Submission.E773.PolarDefs

/-!
# Sharpening a short affine fit by a long one

The centered errors of the two fits give a small real lift `H j` of an affine
circle function. A close pair of columns provides a small multiplier `r`.
The affine consistency relation at these two columns and any third one has
zero circle value and is too small to wrap. Dividing the resulting **real**
equality by the long multiplier retunes the fit on the entire original set.
-/

namespace E773.Polar7

/-- Pigeonhole the sums of a retained column and a short positive shift. -/
private theorem close_pair {M K : ℕ} {F : Finset ℤ} (hF : F ⊆ pos M)
    (hd : M ≤ K * F.card) (hM : 2 * K < M) :
    ∃ i ∈ F, ∃ r : ℕ, i + (r : ℤ) ∈ F ∧ 1 ≤ r ∧ r ≤ 2 * K := by
  have card_pos (n : ℕ) : (pos n).card = n := by simp [pos, Int.card_Icc]
  have hc : (pos (M + 2 * K)).card < (F ×ˢ pos (2 * K)).card := by
    rw [card_pos, Finset.card_product, card_pos]
    nlinarith only [hd, hM]
  have maps : Set.MapsTo (fun p : ℤ × ℤ => p.1 + p.2) (F ×ˢ pos (2 * K) : Finset _)
      (pos (M + 2 * K)) := by
    rintro ⟨x, u⟩ h
    obtain ⟨hx, hu⟩ := Finset.mem_product.mp h
    obtain ⟨hx1, hxM⟩ := Finset.mem_Icc.mp (hF hx)
    obtain ⟨hu1, huK⟩ := Finset.mem_Icc.mp hu
    exact Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  obtain ⟨⟨x,u⟩, hxu, ⟨y,v⟩, hyv, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc maps
  obtain ⟨hx, hu⟩ := Finset.mem_product.mp hxu
  obtain ⟨hy, hv⟩ := Finset.mem_product.mp hyv
  obtain ⟨hu1, huK⟩ := Finset.mem_Icc.mp hu
  obtain ⟨hv1, hvK⟩ := Finset.mem_Icc.mp hv
  change x + u = y + v at he
  have hxy : x ≠ y := by
    intro h
    exact hne (Prod.ext h (by dsimp at *; omega))
  rcases lt_or_gt_of_ne hxy with h | h
  · refine ⟨x, hx, (y-x).toNat, ?_, by omega, by omega⟩
    rwa [Int.toNat_sub_of_le h.le, show x + (y-x) = y by omega]
  · refine ⟨y, hy, (x-y).toNat, ?_, by omega, by omega⟩
    rwa [Int.toNat_sub_of_le h.le, show y + (x-y) = x by omega]

private theorem centered_lift (z : T) : ∃ t : ℝ, (t : T) = z ∧ |t| = ‖z‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hz : (↑((round x : ℤ) : ℝ) : T) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨round x, by simp [zsmul_eq_mul]⟩
  exact ⟨x - round x, by rw [AddCircle.coe_sub, hz, sub_zero], UnitAddCircle.norm_eq.symm⟩

private theorem coe_int_mul (n : ℤ) (t : ℝ) : (↑((n : ℝ) * t) : T) = n • (t : T) := by
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]

private theorem coe_nat_mul (n : ℕ) (t : ℝ) : (↑((n : ℝ) * t) : T) = (n : ℤ) • (t : T) := by
  simpa only [Int.cast_natCast] using coe_int_mul (n : ℤ) t

private theorem coe_norm_le (t : ℝ) : ‖(t : T)‖ ≤ |t| :=
  (QuotientAddGroup.norm_mk_le_norm (m := t)).trans_eq (Real.norm_eq_abs t)

/-- A sufficiently small real representative of zero does not wrap. -/
private theorem unwrap_zero {x : ℝ} (hz : (x : T) = 0) (hx : |x| ≤ 1 / 2) : x = 0 := by
  have he := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa only [abs_one] using hx)
  rw [hz, norm_zero] at he
  exact abs_eq_zero.mp he.symm

/-- Two differences of small representatives of `j • G + G₀` yield the
real slope `g` and intercept `g₀`, lifts of `r • G` and `r • G₀`. Affine
consistency is a multiple of the period of size at most `4*M*B`. -/
private theorem unwrap_affine {M r : ℕ} {F : Finset ℤ} {i : ℤ} {H : ℤ → ℝ}
    {G G₀ : T} {B : ℝ} (hF : F ⊆ pos M) (hi : i ∈ F) (hir : i + (r : ℤ) ∈ F)
    (hrM : r ≤ M) (hH : ∀ j ∈ F, (↑(H j) : T) = j • G + G₀)
    (hB : ∀ j ∈ F, |H j| ≤ B) (hsmall : 4 * (M : ℝ) * B ≤ 1 / 2) :
    ∃ g g₀ : ℝ, ∀ j ∈ F, (r : ℝ) * H j = (j : ℝ) * g + g₀ := by
  let g := H (i + (r : ℤ)) - H i
  refine ⟨g, (r : ℝ) * H i - (i : ℝ) * g, ?_⟩
  intro j hj
  let d := (r : ℝ) * (H j - H i) - ((j : ℝ) - (i : ℝ)) * g
  have hd : (d : T) = 0 := by
    dsimp only [d, g]
    rw [← Int.cast_sub, AddCircle.coe_sub, coe_nat_mul, coe_int_mul, AddCircle.coe_sub,
      AddCircle.coe_sub, hH j hj, hH i hi, hH _ hir]
    module
  have diff (k : ℤ) (hk : k ∈ F) : |H k - H i| ≤ 2 * B := by
    linarith only [abs_sub (H k) (H i), hB k hk, hB i hi]
  have span : |(j : ℝ) - (i : ℝ)| ≤ M := by
    obtain ⟨hi1, hiM⟩ := Finset.mem_Icc.mp (hF hi)
    obtain ⟨hj1, hjM⟩ := Finset.mem_Icc.mp (hF hj)
    exact_mod_cast (abs_sub_le_iff.mpr ⟨by omega, by omega⟩ : |j - i| ≤ (M : ℤ))
  have ht : |d| ≤ 1 / 2 := calc
    |d| ≤ (r : ℝ) * |H j - H i| + |(j : ℝ) - (i : ℝ)| * |g| := by
      simpa only [d, abs_mul, abs_of_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r)] using
        abs_sub ((r : ℝ) * (H j - H i)) (((j : ℝ) - (i : ℝ)) * g)
    _ ≤ (M : ℝ) * (2 * B) + M * (2 * B) := by
      apply add_le_add
      · exact mul_le_mul (by exact_mod_cast hrM) (diff j hj) (abs_nonneg _) (Nat.cast_nonneg _)
      · exact mul_le_mul span (diff _ hir) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = 4 * (M : ℝ) * B := by ring
    _ ≤ 1 / 2 := hsmall
  have hz := unwrap_zero hd ht
  dsimp only [d] at hz
  linarith only [hz]

/-- At the prescribed height a four-term affine consistency test cannot wrap.
We use `Q + q₀ ≤ 3*M²`; the small representative of an individual affine
value thus has size at most `3*K*M⁴/P`. -/
private theorem no_wrap_budget {M K P q₀ Q : ℕ} (hK : 2 ≤ K) (hM : K ^ 6 ≤ M)
    (hP : K ^ 6 * M ^ 6 ≤ P) (hPpos : 0 < P) (hq : q₀ ≤ K) (hQ : Q ≤ 2 * M ^ 2) :
    4 * (M : ℝ) * (((Q : ℝ) + q₀) * ((K : ℝ) * M ^ 2 / P)) ≤ 1 / 2 := by
  have hKM : K ≤ M := (Nat.le_self_pow (by decide : 6 ≠ 0) K).trans hM
  have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) _
  have hsum : Q + q₀ ≤ 3 * M ^ 2 := by omega
  have h24 : 24 ≤ K ^ 6 := (by decide : 24 ≤ (2 : ℕ) ^ 6).trans (Nat.pow_le_pow_left hK _)
  have hnum : 8 * M * (Q + q₀) * (K * M ^ 2) ≤ P := calc
    _ ≤ 8 * M * (3 * M ^ 2) * (M * M ^ 2) := by gcongr
    _ = 24 * M ^ 6 := by ring
    _ ≤ K ^ 6 * M ^ 6 := Nat.mul_le_mul_right _ h24
    _ ≤ P := hP
  have hreal : 8 * (M : ℝ) * ((Q : ℝ) + q₀) * ((K : ℝ) * M ^ 2) ≤ P := by exact_mod_cast hnum
  calc
    _ = (4 * (M : ℝ) * ((Q : ℝ) + q₀) * ((K : ℝ) * M ^ 2)) / P := by ring
    _ ≤ 1 / 2 := by rw [div_le_iff₀ (Nat.cast_pos.mpr hPpos)]; linarith only [hreal]

/-- The long multiplier cancels the two powers of `M` in the input error. -/
private theorem retuned_budget {M K P r q₀ Q : ℕ} {w : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hM : M ^ 2 ≤ K * Q) (hc : r * q₀ * K ^ 2 ≤ K ^ 6)
    (hw : |w| ≤ (K : ℝ) * M ^ 2 / P) : |(r : ℝ) * q₀ * w / Q| ≤ ((K ^ 6 : ℕ) : ℝ) / P := by
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hP' : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ) * q₀),
    abs_of_nonneg hQ'.le, div_le_div_iff₀ hQ' hP']
  calc
    _ = (r : ℝ) * q₀ * (|w| * P) := by ring
    _ ≤ (r : ℝ) * q₀ * ((K : ℝ) * M ^ 2) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hP').mp hw) (by positivity)
    _ ≤ (r : ℝ) * q₀ * ((K : ℝ) * ((K : ℝ) * Q)) := by gcongr; exact_mod_cast hM
    _ = ((r * q₀ * K ^ 2 : ℕ) : ℝ) * Q := by push_cast; ring
    _ ≤ ((K ^ 6 : ℕ) : ℝ) * Q := by exact_mod_cast Nat.mul_le_mul_right Q hc

/-- Refine two affine fits at a short multiplier `q0` and a long multiplier
`Qlong` to one fit with error `K^6/P` on **all** of `F`. The fixed exponent
`6` is the same in both separation hypotheses and both output bounds. -/
theorem sharpen {M K P : ℕ} {F : Finset ℤ} (hK : 2 ≤ K) (hM : K ^ 6 ≤ M)
    (hP : K ^ 6 * M ^ 6 ≤ P) (hF : F ⊆ pos M) (hd : M ≤ K * F.card)
    {q0 Qlong : ℕ} (hq0 : 1 ≤ q0) (hqK : q0 ≤ K) (hMQ : M ^ 2 ≤ K * Qlong)
    (hQ1 : 1 ≤ Qlong) (hQM : Qlong ≤ 2 * M ^ 2)
    (Z : ℤ → T) (a b a' b' : T)
    (hshort : ∀ j ∈ F, ‖(q0 : ℤ) • Z j - (j • a + b)‖ ≤ (K : ℝ) * M ^ 2 / P)
    (hlong : ∀ j ∈ F, ‖(Qlong : ℤ) • Z j - (j • a' + b')‖ ≤ (K : ℝ) * M ^ 2 / P) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ K ^ 6 ∧ ∃ α β : T,
      ∀ j ∈ F, ‖(q : ℤ) • Z j - (j • α + β)‖ ≤ ((K ^ 6 : ℕ) : ℝ) / P := by
  have hgap : 2 * K < M := calc
    _ < K ^ 5 * K := Nat.mul_lt_mul_of_pos_right
      ((by decide : 2 < (2 : ℕ) ^ 5).trans_le (Nat.pow_le_pow_left hK _)) (by omega)
    _ = K ^ 6 := by ring
    _ ≤ M := hM
  have hPpos : 0 < P := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by omega))
    (Nat.pow_pos (by omega))) hP
  obtain ⟨i, hi, r, hir, hr, hrK⟩ := close_pair hF hd hgap
  let E := (K : ℝ) * M ^ 2 / P
  let B := ((Qlong : ℝ) + q0) * E
  let G := (q0 : ℤ) • a' - (Qlong : ℤ) • a
  let G₀ := (q0 : ℤ) • b' - (Qlong : ℤ) • b
  choose y hy hyabs using fun j : ℤ => centered_lift ((q0 : ℤ) • Z j - (j • a + b))
  choose w hw hwabs using fun j : ℤ => centered_lift ((Qlong : ℤ) • Z j - (j • a' + b'))
  let H (j : ℤ) := (Qlong : ℝ) * y j - (q0 : ℝ) * w j
  have hH (j : ℤ) : (↑(H j) : T) = j • G + G₀ := by
    dsimp only [H, G, G₀]
    rw [AddCircle.coe_sub, coe_nat_mul, coe_nat_mul, hy, hw]
    module
  have hB (j : ℤ) (hj : j ∈ F) : |H j| ≤ B := calc
    _ ≤ |(Qlong : ℝ) * y j| + |(q0 : ℝ) * w j| := abs_sub ..
    _ ≤ (Qlong : ℝ) * E + q0 * E := by
      simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg Qlong : (0 : ℝ) ≤ Qlong),
        abs_of_nonneg (Nat.cast_nonneg q0 : (0 : ℝ) ≤ q0), hyabs, hwabs]
      exact add_le_add (mul_le_mul_of_nonneg_left (hshort j hj) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (hlong j hj) (Nat.cast_nonneg _))
    _ = B := by dsimp only [B]; ring
  obtain ⟨g, g₀, haff⟩ := unwrap_affine hF hi hir (hrK.trans hgap.le) (fun j _ => hH j) hB
    (no_wrap_budget hK hM hP hPpos hqK hQM)
  have hq3 : r * q0 ≤ K ^ 3 := calc
    r * q0 ≤ (2 * K) * K := by gcongr
    _ ≤ (K * K) * K := by gcongr
    _ = K ^ 3 := by ring
  have hc : r * q0 * K ^ 2 ≤ K ^ 6 := calc
    _ ≤ K ^ 3 * K ^ 2 := Nat.mul_le_mul_right _ hq3
    _ = K ^ 5 := by ring
    _ ≤ K ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨r * q0, Nat.mul_pos hr hq0, hq3.trans (Nat.pow_le_pow_right (by omega) (by decide)),
    (r : ℤ) • a + (↑(g / Qlong) : T), (r : ℤ) • b + (↑(g₀ / Qlong) : T), ?_⟩
  intro j hj
  have hQpos : (0 : ℝ) < Qlong := Nat.cast_pos.mpr hQ1
  have he : (r : ℝ) * y j - ((j : ℝ) * (g / Qlong) + g₀ / Qlong) =
      (r : ℝ) * q0 * w j / Qlong := by
    have ha := haff j hj
    dsimp only [H] at ha
    field_simp [hQpos.ne']
    linear_combination ha
  calc
    _ = ‖(↑((r : ℝ) * y j - ((j : ℝ) * (g / Qlong) + g₀ / Qlong)) : T)‖ := by
      congr 1
      rw [AddCircle.coe_sub, AddCircle.coe_add, coe_nat_mul, coe_int_mul, hy, Nat.cast_mul]
      module
    _ ≤ |(r : ℝ) * y j - ((j : ℝ) * (g / Qlong) + g₀ / Qlong)| := coe_norm_le _
    _ = |(r : ℝ) * q0 * w j / Qlong| := congrArg abs he
    _ ≤ _ := retuned_budget hPpos hQ1 hMQ hc ((hwabs j).le.trans (hlong j hj))

end E773.Polar7
