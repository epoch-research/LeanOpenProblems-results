import Submission.Global184Graph

/-! # The bounded degree potential

The first unit in each nonzero degree account pays for retirement. At a vertex
of degree `d` we can also charge a decrement by its last summand. The exponent
gap below is what makes the charge on a positive fraction of a Pósa set uniform.
-/

namespace EG184.Global

variable {V : Type*}

private noncomputable abbrev exponent : ℝ := -1 - 1/20000

private noncomputable def term (i : ℕ) : ℝ := ((i + 1 : ℕ) : ℝ) ^ exponent

private theorem term_nonneg (i : ℕ) : 0 ≤ term i := Real.rpow_nonneg (Nat.cast_nonneg _) _

noncomputable def weight (d : ℕ) : ℝ := ∑ i ∈ Finset.range d, term i

noncomputable def weightCap : ℝ := ∑' i : ℕ, term i

theorem weight_le_cap (d : ℕ) : weight d ≤ weightCap := by
  apply Summable.sum_le_tsum _ (fun i _ => term_nonneg i)
  exact (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ exponent) 1).mpr
    (Real.summable_nat_rpow.mpr (by norm_num))

@[simp] theorem weight_zero : weight 0 = 0 := by simp [weight]

@[simp] theorem weight_one : weight 1 = 1 := by simp [weight, term]

theorem weight_mono : Monotone weight := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => term_nonneg i)

theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := weight_zero ▸ weight_mono (Nat.zero_le d)

theorem weight_active {d : ℕ} (hd : 0 < d) : 1 ≤ weight d := weight_one ▸ weight_mono hd

theorem cap_pos : 0 < weightCap := by simpa using zero_lt_one.trans_le (weight_one ▸ weight_le_cap 1)

/-- Even a single removed neighbor suffices: the last summand is at least `1/q`
under the low-degree test. We never estimate the degree in a future graph. -/
theorem low_weight_drop {d' d : ℕ} {q : ℝ} (h : d' < d) (hq : 1 ≤ q)
    (hd : (d : ℝ) ≤ q ^ (9999/10000 : ℝ)) : q⁻¹ ≤ weight d - weight d' := by
  have hlast : (d : ℝ) ^ exponent ≤ weight d - weight d' := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
    have hm := weight_mono (Nat.le_of_lt_succ h)
    have hw : weight (i+1) = weight i + ((i+1 : ℕ) : ℝ) ^ exponent :=
      Finset.sum_range_succ _ _
    linarith only [hw, hm]
  refine le_trans ?_ hlast
  calc
    q⁻¹ = q ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ q ^ ((9999/10000 : ℝ) * exponent) := Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
    _ = (q ^ (9999/10000 : ℝ)) ^ exponent := Real.rpow_mul (zero_le_one.trans hq) _ _
    _ ≤ (d : ℝ) ^ exponent := Real.rpow_le_rpow_of_nonpos
      (Nat.cast_pos.mpr (Nat.zero_lt_of_lt h)) hd (by norm_num)

/-- A polygon removes both links at a low-degree vertex. -/
theorem low_weight_drop_two {d' d : ℕ} {q : ℝ} (h : d' + 2 ≤ d) (hq : 1 ≤ q)
    (hd : (d : ℝ) ≤ q ^ (9999/10000 : ℝ)) : 2 * q⁻¹ ≤ weight d - weight d' := by
  have hm : d' + 1 < d := h
  have h₁ := low_weight_drop (Nat.lt_succ_self d') hq ((Nat.cast_le.mpr hm.le).trans hd)
  have h₂ := low_weight_drop hm hq hd
  linarith only [h₁, h₂]

noncomputable def potential (E : Finset (Sym2 V)) (U : Finset V) : ℝ :=
  ∑ v ∈ U, weight (adj E v).card

theorem potential_le (E : Finset (Sym2 V)) (U : Finset V) :
    potential E U ≤ weightCap * U.card := by
  simpa only [potential, Finset.sum_const, nsmul_eq_mul, mul_comm weightCap] using
    Finset.sum_le_sum (s := U) (fun v _ => weight_le_cap (adj E v).card)

/-- Sum a local charge without discarding the nonnegative savings elsewhere. -/
theorem potential_drop {E F : Finset (Sym2 V)} {T U : Finset V} {r : ℝ}
    (hdeg : ∀ v, (adj F v).card ≤ (adj E v).card) (hT : T ⊆ U)
    (hsave : ∀ v ∈ T, r ≤ weight (adj E v).card - weight (adj F v).card) :
    (T.card : ℝ) * r ≤ potential E U - potential F U := by
  rw [potential, potential, ← Finset.sum_sub_distrib]
  calc
    (T.card : ℝ) * r = ∑ _ ∈ T, r := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ T, (weight (adj E v).card - weight (adj F v).card) := Finset.sum_le_sum hsave
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hT (fun v _ _ => sub_nonneg.mpr (weight_mono (hdeg v)))

open scoped Classical in
/-- If at least half of `S` is low, a Pósa polygon saves at least `1/3`.
The two links at every such vertex contribute `2/q`, and `q ≤ 3 |S|`. -/
theorem cycle_saves {E : Finset (Sym2 V)} {U S : Finset V} {p : List V}
    (hE : proper E) (hS : S.Nonempty) (hSU : S ⊆ U)
    (hsize : (closed E S).card ≤ 3 * S.card) (hlow : 2 * (high E S).card ≤ S.card)
    (hp : cycle p) (hpE : (edges p).toFinset ⊆ E) (hSp : S ⊆ p.toFinset) :
    1/3 ≤ potential E U - potential (E \ (edges p).toFinset) U := by
  classical
  let T := S \ high E S
  let q : ℝ := (closed E S).card
  have hq : 1 ≤ q := by
    dsimp [q]; exact_mod_cast (show 1 ≤ (closed E S).card from Finset.card_pos.mpr (hS.mono (subset_closed E S)))
  have hT : T.card + (high E S).card = S.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  have hmass : q ≤ 6 * T.card := by
    dsimp [q]; exact_mod_cast (show (closed E S).card ≤ 6 * T.card by omega)
  have hTsub : T ⊆ S := Finset.sdiff_subset
  have hsave : (T.card : ℝ) * (2*q⁻¹) ≤ potential E U - potential (E \ (edges p).toFinset) U := by
    apply potential_drop (fun v => Finset.card_le_card (adj_sub hE Finset.sdiff_subset v)) (hTsub.trans hSU)
    intro v hv
    have hvs := hTsub hv
    have hd : ((adj E v).card : ℝ) ≤ q ^ highExp := le_of_not_ge (fun h =>
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvs,h⟩))
    exact low_weight_drop_two (cycle_degree_drop hp hE hpE (hSp hvs)) hq hd
  apply le_trans ?_ hsave
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (zero_lt_one.trans_le hq)]
  linarith only [hmass]

end EG184.Global
