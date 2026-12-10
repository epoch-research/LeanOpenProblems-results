import Submission.Basic

/-! A summable degree potential. When a vertex of degree at most `q^98` loses a
neighbor, it returns at least `1/q^99`, since the exponent of the series is `99/98`. -/

namespace EG.GlobalBoundAux

private noncomputable def weight (j : ℕ) : ℝ := 1 / (j : ℝ) ^ (99 / 98 : ℝ)

private lemma weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  unfold weight
  positivity

noncomputable def seriesMass : ℝ := ∑' j, weight j

/-- The term at zero is zero; the last term is the one for degree `d`. -/
private noncomputable def partialMass (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), weight j

private lemma partial_nonneg (d : ℕ) : 0 ≤ partialMass d :=
  Finset.sum_nonneg fun j _ => weight_nonneg j

private lemma partial_le_mass (d : ℕ) : partialMass d ≤ seriesMass := by
  have hs : Summable weight := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 99 / 98)
  exact hs.sum_le_tsum _ fun j _ => weight_nonneg j

private lemma partial_mono : Monotone partialMass := by
  intro m n h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    fun j _ _ => weight_nonneg j

private lemma partial_gain {m d : ℕ} (h : m < d) : partialMass m + weight d ≤ partialMass d := by
  unfold partialMass
  rw [Finset.sum_range_succ (n := d)]
  exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun j _ _ => weight_nonneg j) _

private lemma weight_lower {d q : ℕ} (hd : 0 < d) (hdq : d ≤ q ^ 98) :
    1 / (q : ℝ) ^ 99 ≤ weight d := by
  apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _)
  calc
    (d : ℝ) ^ (99 / 98 : ℝ) ≤ ((q : ℝ) ^ 98) ^ (99 / 98 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hdq) (by norm_num)
    _ = (q : ℝ) ^ 99 := by
      rw [← Real.rpow_natCast (q : ℝ) 98, ← Real.rpow_mul (Nat.cast_nonneg q)]
      norm_num

noncomputable def potential (E : ES) (S : VS) : ℝ :=
  ∑ v ∈ S, partialMass (nb E S v).card

lemma potential_le (E : ES) (S : VS) : potential E S ≤ seriesMass * S.card := by
  calc
    potential E S ≤ ∑ _v ∈ S, seriesMass := Finset.sum_le_sum fun v _ => partial_le_mass _
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

private lemma nb_subset {F E : ES} {U S : VS} (he : F ⊆ E) (hs : U ⊆ S) (x : ℕ) :
    nb F U x ⊆ nb E S x := by
  intro y hy
  obtain ⟨hyU, hyF⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hs hyU, he hyF⟩

lemma potential_mono {F E : ES} {U S : VS} (he : F ⊆ E) (hs : U ⊆ S) :
    potential F U ≤ potential E S := by
  calc
    potential F U ≤ ∑ x ∈ U, partialMass (nb E S x).card :=
      Finset.sum_le_sum fun x _ => partial_mono (Finset.card_le_card (nb_subset he hs x))
    _ ≤ potential E S := Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ => partial_nonneg _

/-- Pay for one piece out of the degree losses of at least `q^99` low vertices. -/
lemma potential_drop {F E : ES} {L S : VS} {q : ℕ} (he : F ⊆ E) (hL : L ⊆ S)
    (hq : 0 < q) (hcount : q ^ 99 ≤ L.card)
    (hloss : ∀ x ∈ L, (nb F S x).card < (nb E S x).card ∧ (nb E S x).card ≤ q ^ 98) :
    1 + potential F S ≤ potential E S := by
  let delta := fun x => partialMass (nb E S x).card - partialMass (nb F S x).card
  have hnonneg (x : ℕ) : 0 ≤ delta x :=
    sub_nonneg.mpr (partial_mono (Finset.card_le_card (nb_subset he (le_rfl : S ⊆ S) x)))
  have hgain (x : ℕ) (hx : x ∈ L) : 1 / (q : ℝ) ^ 99 ≤ delta x := by
    obtain ⟨hlt, hle⟩ := hloss x hx
    have hw := weight_lower (Nat.zero_lt_of_lt hlt) hle
    have hp := partial_gain hlt
    dsimp only [delta]
    linarith
  have htotal : 1 ≤ potential E S - potential F S := calc
    1 ≤ (L.card : ℝ) / (q : ℝ) ^ 99 := (one_le_div (by positivity)).mpr (by exact_mod_cast hcount)
    _ = ∑ _x ∈ L, 1 / (q : ℝ) ^ 99 := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ x ∈ L, delta x := Finset.sum_le_sum hgain
    _ ≤ ∑ x ∈ S, delta x := Finset.sum_le_sum_of_subset_of_nonneg hL fun x _ _ => hnonneg x
    _ = potential E S - potential F S := Finset.sum_sub_distrib _ _
  linarith

end EG.GlobalBoundAux
