import Submission.Interfaces

/-! A bounded potential obtained by summing partial p-series at the vertex degrees. -/

namespace EG184

private noncomputable def weight (j : ℕ) : ℝ := (j : ℝ) ^ (-(101 / 100) : ℝ)

private lemma weight_nonneg (j : ℕ) : 0 ≤ weight j :=
  Real.rpow_nonneg (Nat.cast_nonneg j) _

private noncomputable def score (d : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 d, weight j

private lemma score_nonneg (d : ℕ) : 0 ≤ score d :=
  Finset.sum_nonneg fun j _ => weight_nonneg j

private lemma score_mono : Monotone score := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h)
    fun j _ _ => weight_nonneg j

/-- Sum over vertices of the partial p-series up to their degrees. -/
noncomputable def mass (V : Finset ℕ) (E : Edges) : ℝ :=
  ∑ x ∈ V, score (nbr V E x).card

lemma mass_nonneg (V : Finset ℕ) (E : Edges) : 0 ≤ mass V E :=
  Finset.sum_nonneg fun _ _ => score_nonneg _

lemma mass_bound : ∃ c : ℕ, ∀ V E, mass V E ≤ (c : ℝ) * V.card := by
  have hs : Summable weight := Real.summable_nat_rpow.mpr (by norm_num)
  obtain ⟨c, hc⟩ := exists_nat_ge (∑' j, weight j)
  refine ⟨c, fun V E => ?_⟩
  calc
    mass V E ≤ ∑ _x ∈ V, (c : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      exact (hs.sum_le_tsum _ fun j _ => weight_nonneg j).trans hc
    _ = (c : ℝ) * V.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma card_nbr_mono {U V : Finset ℕ} {F E : Edges}
    (hU : U ⊆ V) (hF : F ⊆ E) (x : ℕ) : (nbr U F x).card ≤ (nbr V E x).card := by
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hyU, hxy⟩ := mem_nbr.mp hy
  exact mem_nbr.mpr ⟨hU hyU, hF hxy⟩

lemma mass_mono {U V : Finset ℕ} {F E : Edges} (hU : U ⊆ V) (hF : F ⊆ E) :
    mass U F ≤ mass V E := calc
  mass U F ≤ ∑ x ∈ U, score (nbr V E x).card :=
    Finset.sum_le_sum fun x _ => score_mono (card_nbr_mono hU hF x)
  _ ≤ mass V E := Finset.sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => score_nonneg _

/-- At degrees up to `t^98`, a single term pays at least `1 / t^99`. -/
private lemma weight_lower {j t : ℕ} (ht : 0 < t) (hj : 0 < j) (hjt : j ≤ t ^ 98) :
    1 / (t : ℝ) ^ 99 ≤ weight j := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast Nat.succ_le_of_lt ht
  calc
    1 / (t : ℝ) ^ 99 = (t : ℝ) ^ (-(99 : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg t), Real.rpow_ofNat, one_div]
    _ ≤ ((t : ℝ) ^ (98 : ℕ)) ^ (-(101 / 100) : ℝ) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg t)]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    _ ≤ weight j :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hj) (by exact_mod_cast hjt) (by norm_num)

private lemma score_gain {a b t : ℕ} (ht : 0 < t) (hab : a < b) (hb : b ≤ t ^ 98) :
    1 / (t : ℝ) ^ 99 ≤ score b - score a := by
  have hnext : a + 1 ≤ b := Nat.succ_le_of_lt hab
  rw [le_sub_iff_add_le, add_comm]
  calc
    score a + 1 / (t : ℝ) ^ 99 ≤ score a + weight (a + 1) :=
      add_le_add le_rfl (weight_lower ht (Nat.zero_lt_succ a) (hnext.trans hb))
    _ = score (a + 1) := (Finset.sum_Icc_succ_top (show 1 ≤ a + 1 by omega) weight).symm
    _ ≤ score b := score_mono hnext

lemma mass_step {V L : Finset ℕ} {E F : Edges} {t : ℕ} (ht : 0 < t) (hF : F ⊆ E)
    (hL : L ⊆ V) (hc : t ^ 99 ≤ L.card)
    (hd : ∀ x ∈ L, (nbr V F x).card < (nbr V E x).card ∧ (nbr V E x).card ≤ t ^ 98) :
    1 + mass V F ≤ mass V E := by
  let gain (x : ℕ) := score (nbr V E x).card - score (nbr V F x).card
  have hn (x : ℕ) : 0 ≤ gain x :=
    sub_nonneg.mpr <| score_mono (card_nbr_mono Finset.Subset.rfl hF x)
  have htR : 0 < (t : ℝ) ^ 99 := pow_pos (by exact_mod_cast ht) _
  apply le_sub_iff_add_le.mp
  calc
    (1 : ℝ) ≤ (L.card : ℝ) / (t : ℝ) ^ 99 := (one_le_div htR).2 (by exact_mod_cast hc)
    _ = ∑ _x ∈ L, 1 / (t : ℝ) ^ 99 := by rw [← Finset.sum_div]; simp
    _ ≤ ∑ x ∈ L, gain x := Finset.sum_le_sum fun x hx => score_gain ht (hd x hx).1 (hd x hx).2
    _ ≤ ∑ x ∈ V, gain x := Finset.sum_le_sum_of_subset_of_nonneg hL fun x _ _ => hn x
    _ = mass V E - mass V F := Finset.sum_sub_distrib _ _

end EG184
