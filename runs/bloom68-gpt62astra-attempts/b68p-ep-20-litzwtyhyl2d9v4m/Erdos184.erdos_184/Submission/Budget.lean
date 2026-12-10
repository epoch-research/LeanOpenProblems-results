import Submission.Base

/-! # Degree charges and the dense alternative -/

namespace EG184

noncomputable def charge (d : ℕ) : ℝ := 6 / (((d + 1 : ℕ) : ℝ) ^ (1000 / 999 : ℝ))

noncomputable def credit (d : ℕ) : ℝ := ∑ i ∈ Finset.range (d + 1), charge i

noncomputable def creditBound : ℝ := ∑' i : ℕ, charge i

theorem charge_nonneg (d : ℕ) : 0 ≤ charge d := by
  unfold charge
  positivity

theorem credit_nonneg (d : ℕ) : 0 ≤ credit d :=
  Finset.sum_nonneg fun i _ => charge_nonneg i

theorem credit_mono : Monotone credit := by
  intro a d h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    fun i _ _ => charge_nonneg i

theorem credit_step {a d : ℕ} (h : a < d) : credit a + charge d ≤ credit d := by
  unfold credit
  rw [Finset.sum_range_succ charge d]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun i _ _ => charge_nonneg i) le_rfl

private theorem summable_charge : Summable charge := by
  have hp := Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (1000 / 999 : ℝ))
  have hs := (summable_nat_add_iff 1).mpr hp
  unfold charge
  simpa only [← mul_div_assoc, mul_one] using! hs.mul_left (6 : ℝ)

theorem credit_le (d : ℕ) : credit d ≤ creditBound :=
  summable_charge.sum_le_tsum (Finset.range (d + 1)) fun i _ => charge_nonneg i

/-- The cutoff below which we do not need to choose a degree scale. -/
@[irreducible] def smallLimit : ℕ := (10000 + 2 ^ 1000) ^ 1000

/-- Choose the largest `b` with `b ^ p ≤ N`, starting from a known admissible scale `k`. -/
private theorem exists_scale {k N p : ℕ} (hp : 0 < p) (hk : k ^ p ≤ N) (htwo : 2 ^ p ≤ k) :
    ∃ b : ℕ, k ≤ b ∧ b ^ p ≤ N ∧ N ≤ b ^ (p + 1) := by
  have hkN : k ≤ N := (Nat.le_pow hp).trans hk
  let b := Nat.findGreatest (fun m => m ^ p ≤ N) N
  have hkb : k ≤ b := Nat.le_findGreatest (P := fun m => m ^ p ≤ N) hkN hk
  have hbN : b ^ p ≤ N := Nat.findGreatest_spec (P := fun m => m ^ p ≤ N) hkN hk
  have hnext : N < (b + 1) ^ p := by
    apply lt_of_not_ge
    intro h
    have hle : b + 1 ≤ N := (Nat.le_pow hp).trans h
    exact Nat.not_succ_le_self b (Nat.le_findGreatest (P := fun m => m ^ p ≤ N) hle h)
  have htwo' : 2 ^ p ≤ b := htwo.trans hkb
  have hone : 1 ≤ 2 ^ p := Nat.pow_pos (by decide)
  have hdouble : b + 1 ≤ 2 * b := by
    rw [two_mul]
    exact Nat.add_le_add_left (hone.trans htwo') b
  refine ⟨b, hkb, hbN, hnext.le.trans ?_⟩
  calc
    (b + 1) ^ p ≤ (2 * b) ^ p := Nat.pow_le_pow_left hdouble _
    _ = 2 ^ p * b ^ p := mul_pow _ _ _
    _ ≤ b * b ^ p := Nat.mul_le_mul_right _ htwo'
    _ = b ^ (p + 1) := (pow_succ' b p).symm

/-- Below the degree threshold, a single charge costs at least `6 / b ^ 1000`. -/
private theorem charge_lower {b k : ℕ} (h : k < b ^ 999) :
    (6 : ℝ) / (b : ℝ) ^ 1000 ≤ charge k := by
  have hbase : ((k + 1 : ℕ) : ℝ) ≤ ((b ^ 999 : ℕ) : ℝ) := Nat.cast_le.mpr h
  have hden : ((k + 1 : ℕ) : ℝ) ^ (1000 / 999 : ℝ) ≤ (b : ℝ) ^ 1000 := calc
    _ ≤ ((b ^ 999 : ℕ) : ℝ) ^ (1000 / 999 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    _ = (b : ℝ) ^ 1000 := by
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg b),
        show ((999 : ℕ) : ℝ) * (1000 / 999) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by positivity) _) hden

private theorem low_card_lt {V : Type*} {L : Finset V} {d : V → ℕ} {b : ℕ} (hb : 0 < b)
    (hlow : ∀ x ∈ L, d x < b ^ 999) (hw : (∑ x ∈ L, charge (d x)) < 1) :
    6 * L.card < b ^ 1000 := by
  have h : (6 * (L.card : ℝ)) / (b : ℝ) ^ 1000 < 1 := calc
    _ = ∑ _x ∈ L, (6 : ℝ) / (b : ℝ) ^ 1000 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm (L.card : ℝ) 6]
    _ ≤ ∑ x ∈ L, charge (d x) := Finset.sum_le_sum fun x hx => charge_lower (hlow x hx)
    _ < 1 := hw
  have hpos : 0 < (b : ℝ) ^ 1000 := pow_pos (Nat.cast_pos.mpr hb) _
  exact_mod_cast (div_lt_one hpos).mp h

/-- Above the cutoff, total charge less than one forces many vertices above a common degree threshold. -/
theorem dense_alternative {V : Type*} [DecidableEq V] (S : Finset V) (N : ℕ) (d : V → ℕ)
    (hn : N ≤ 3 * S.card) (hw : (∑ x ∈ S, charge (d x)) < 1) :
    N ≤ smallLimit ∨ ∃ (b : ℕ) (X : Finset V),
      10000 ≤ b ∧ b ^ 1000 ≤ N ∧ N ≤ b ^ 1001 ∧ X ⊆ S ∧ N ≤ 6 * X.card ∧
        ∀ x ∈ X, b ^ 999 ≤ d x := by
  rcases le_or_gt N smallLimit with hsmall | hlarge
  · exact Or.inl hsmall
  right
  obtain ⟨b, hb, hbN, hNb⟩ : ∃ b : ℕ, 10000 ≤ b ∧ b ^ 1000 ≤ N ∧ N ≤ b ^ 1001 := by
    have hk := hlarge.le
    unfold smallLimit at hk
    obtain ⟨b, hkb, hbN, hNb⟩ := exists_scale (k := 10000 + 2 ^ 1000) (by decide : 0 < 1000)
      hk (Nat.le_add_left _ _)
    exact ⟨b, (Nat.le_add_right 10000 _).trans hkb, hbN, by simpa only [Nat.reduceAdd] using hNb⟩
  let X := S.filter fun x => b ^ 999 ≤ d x
  have hsub : X ⊆ S := Finset.filter_subset _ _
  refine ⟨b, X, hb, hbN, hNb, hsub, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
  let L := S \ X
  have hpart : L.card + X.card = S.card := Finset.card_sdiff_add_card_eq_card hsub
  have hlow : 6 * L.card < b ^ 1000 := by
    apply low_card_lt (d := d) ((by decide : 0 < 10000).trans_le hb)
    · intro x hx
      obtain ⟨hxS, hxX⟩ := Finset.mem_sdiff.mp hx
      exact lt_of_not_ge fun h => hxX (Finset.mem_filter.mpr ⟨hxS, h⟩)
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (t := X))
        fun x _ _ => charge_nonneg (d x)).trans_lt hw
  have hlowN := hlow.trans_le hbN
  omega

end EG184
