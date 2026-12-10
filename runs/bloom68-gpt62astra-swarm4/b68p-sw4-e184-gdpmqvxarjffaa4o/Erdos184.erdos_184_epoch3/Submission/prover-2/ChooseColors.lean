import Submission.ColorNbr
import Submission.ColorSpec

/-! # A coloring simultaneously passing the neighborhood and supply tests -/

namespace Erdos184.Dense

variable {W K : Type*}

/-- Finite union bound for the uniform distribution on colorings. If every coloring
failed some test, the union of the failure sets would have full cardinality. -/
private lemma exists_avoiding [Fintype W] {I : Type*} [Fintype I]
    (bad : I → (W → Palette) → Prop) (h : (∑ t, frac (bad t)) < 1) :
    ∃ c, ∀ t, ¬ bad t c := by
  classical
  by_contra! hall
  let E (t : I) := Finset.univ.filter (bad t)
  have cover : Finset.univ ⊆ Finset.univ.biUnion E := by
    intro c _
    obtain ⟨t, ht⟩ := hall c
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  have hcard : Fintype.card (W → Palette) ≤ ∑ t, (E t).card := by
    simpa only [Finset.card_univ] using (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have hreal : (Fintype.card (W → Palette) : ℝ) ≤ ∑ t, ((E t).card : ℝ) := by
    exact_mod_cast hcard
  have hpos : (0 : ℝ) < Fintype.card (W → Palette) := by exact_mod_cast Fintype.card_pos
  simp only [frac, ← Finset.sum_div, div_lt_one hpos] at h
  exact h.not_ge hreal

private lemma sum_le_card_mul {I : Type*} [Fintype I] {f : I → ℝ} {u : ℝ}
    (h : ∀ t, f t ≤ u) : (∑ t, f t) ≤ Fintype.card I * u := by
  simpa only [Finset.card_univ, nsmul_eq_mul] using
    Finset.univ.sum_le_card_nsmul f u (fun t _ => h t)

/-- After counting the tests, the neighborhood error has a spare factor `Q^73`
and the link error has a spare factor `Q^12`. Each contribution is less than `1/2`. -/
private lemma total_error_lt_one (Q : ℝ) (hQ : 10 ^ 8 ≤ Q) :
    36 * Q ^ 200 * (10 ^ 12 / Q ^ 273) + 16 * Q ^ 8 * (10 ^ 5 * (Q ^ 30 + 1) / Q ^ 50) < 1 := by
  have h1 : 1 ≤ Q := (by norm_num : (1 : ℝ) ≤ 10 ^ 8).trans hQ
  have h0 : 0 < Q := zero_lt_one.trans_le h1
  have hN : 72 * 10 ^ 12 < Q ^ 73 := calc
    _ < ((10 : ℝ) ^ 8) ^ 2 := by norm_num
    _ ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) hQ _
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hL : 64 * 10 ^ 5 < Q ^ 12 := calc
    _ < (10 : ℝ) ^ 8 := by norm_num
    _ ≤ Q := hQ
    _ ≤ _ := le_self_pow₀ h1 (by decide)
  have hnbr : 36 * Q ^ 200 * (10 ^ 12 / Q ^ 273) < 1 / 2 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
    calc
      _ = Q ^ 200 * (72 * 10 ^ 12) := by ring
      _ < Q ^ 200 * Q ^ 73 := mul_lt_mul_of_pos_left hN (by positivity)
      _ = _ := by ring
  have hlink : 16 * Q ^ 8 * (10 ^ 5 * (Q ^ 30 + 1) / Q ^ 50) < 1 / 2 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num), one_mul]
    calc
      _ ≤ 16 * Q ^ 8 * (10 ^ 5 * (Q ^ 30 + Q ^ 30)) * 2 := by
        gcongr; exact one_le_pow₀ h1
      _ = Q ^ 38 * (64 * 10 ^ 5) := by ring
      _ < Q ^ 38 * Q ^ 12 := mul_lt_mul_of_pos_left hL (by positivity)
      _ = _ := by ring
  exact (add_lt_add hnbr hlink).trans_eq (by norm_num)

/-- A single palette assignment works for every large test set and every supply. -/
theorem choose_colors [Fintype W] [Fintype K] (T : Finset (Finset W))
    (supply : K → K → Finset (W × W)) (n q : ℕ) (hq : 10 ^ 8 ≤ q)
    (h2 : n ≤ 2 * q ^ 100) (hk : Fintype.card K ≤ 2 * q ^ 4) (hT : T.card ≤ n + n ^ 2)
    (hsize : ∀ S ∈ T, q ^ 91 ≤ S.card)
    (hlink : ∀ i j b e, frac (linkBad (supply i j) b e) ≤ (10 ^ 5 : ℝ) * (q ^ 30 + 1) / (q ^ 50 : ℕ)) :
    ∃ c : W → Palette, (∀ S ∈ T, ∀ a : Palette, q ^ 88 ≤ (colorIn S c a).card) ∧
      (∀ i j b, 10 * sameCount (supply i j) c b ≤ (supply i j).card) ∧
      (∀ i j b, (supply i j).card ≤ 8 * diffCount (supply i j) c b) := by
  classical
  have hqpos : 0 < q := (by decide : 0 < 10 ^ 8).trans_le hq
  have hQr : 0 < (q : ℝ) := by exact_mod_cast hqpos
  let nbr (t : ↥T × Palette) (c : W → Palette) := 100 * (colorIn t.1.1 c t.2).card < t.1.1.card
  let link (t : K × K × Bool × Bool) := linkBad (supply t.1 t.2.1) t.2.2.1 t.2.2.2
  have hnbr (t : ↥T × Palette) : frac (nbr t) ≤ 10 ^ 12 / (q : ℝ) ^ 273 := by
    have hs := hsize t.1.1 t.1.2
    have hs' : (q : ℝ) ^ 91 ≤ (t.1.1.card : ℝ) := by exact_mod_cast hs
    calc
      _ ≤ (10 ^ 12 : ℝ) / (t.1.1.card : ℝ) ^ 3 :=
        colorIn_tail t.1.1 t.2 ((pow_pos hqpos _).trans_le hs)
      _ ≤ (10 ^ 12 : ℝ) / ((q : ℝ) ^ 91) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hs' _)
      _ = _ := by rw [← pow_mul]
  have hsup (t : K × K × Bool × Bool) :
      frac (link t) ≤ 10 ^ 5 * ((q : ℝ) ^ 30 + 1) / (q : ℝ) ^ 50 := by
    simpa only [link, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hlink t.1 t.2.1 t.2.2.1 t.2.2.2
  have hT' : T.card ≤ 6 * q ^ 200 := calc
    _ ≤ n + n ^ 2 := hT
    _ ≤ 2 * q ^ 100 + (2 * q ^ 100) ^ 2 := Nat.add_le_add h2 (Nat.pow_le_pow_left h2 _)
    _ ≤ 2 * q ^ 200 + (2 * q ^ 100) ^ 2 := by gcongr; decide
    _ = _ := by ring
  have hNc : Fintype.card (↥T × Palette) ≤ 36 * q ^ 200 := calc
    _ = T.card * 6 := by norm_num [Palette, Fintype.card_prod]
    _ ≤ (6 * q ^ 200) * 6 := Nat.mul_le_mul_right _ hT'
    _ = _ := by ring
  have hLc : Fintype.card (K × K × Bool × Bool) ≤ 16 * q ^ 8 := calc
    _ = Fintype.card K ^ 2 * 4 := by simp [Fintype.card_prod]; ring
    _ ≤ (2 * q ^ 4) ^ 2 * 4 := by gcongr
    _ = _ := by ring
  have herr : (∑ t, frac (Sum.elim nbr link t)) < 1 := calc
    _ = (∑ t, frac (nbr t)) + ∑ t, frac (link t) := Fintype.sum_sum_type _
    _ ≤ Fintype.card (↥T × Palette) * (10 ^ 12 / (q : ℝ) ^ 273) +
        Fintype.card (K × K × Bool × Bool) * (10 ^ 5 * ((q : ℝ) ^ 30 + 1) / (q : ℝ) ^ 50) :=
      add_le_add (sum_le_card_mul hnbr) (sum_le_card_mul hsup)
    _ ≤ 36 * (q : ℝ) ^ 200 * (10 ^ 12 / (q : ℝ) ^ 273) +
        16 * (q : ℝ) ^ 8 * (10 ^ 5 * ((q : ℝ) ^ 30 + 1) / (q : ℝ) ^ 50) := by
      gcongr
      · exact_mod_cast hNc
      · exact_mod_cast hLc
    _ < 1 := total_error_lt_one _ (by exact_mod_cast hq)
  obtain ⟨c, hc⟩ := exists_avoiding (Sum.elim nbr link) herr
  refine ⟨c, ?_, ?_, ?_⟩
  · intro S hS a
    have hs : S.card ≤ 100 * (colorIn S c a).card := not_lt.mp (hc (.inl (⟨S, hS⟩, a)))
    apply Nat.le_of_mul_le_mul_left (c := 100) _ (by decide)
    calc
      100 * q ^ 88 ≤ q ^ 3 * q ^ 88 := Nat.mul_le_mul_right _
        (((by decide : 100 ≤ 10 ^ 8).trans hq).trans (Nat.le_self_pow (by decide) q))
      _ = q ^ 91 := by ring
      _ ≤ S.card := hsize S hS
      _ ≤ _ := hs
  · intro i j b
    exact not_lt.mp (hc (.inr (i, j, b, true)))
  · intro i j b
    exact not_lt.mp (hc (.inr (i, j, b, false)))

end Erdos184.Dense
