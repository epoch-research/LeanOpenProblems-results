import Submission.PotentialAuxGraph

/-! # The degree potential and its two amortization inequalities

`credit d` is the sum of the first `d` positive-index terms of the
`(-1 - 1/2000)` power series. We use six units of budget per unit of this
potential. This normalization lets the light-degree case pay for a whole
cycle even in a small closed neighborhood.
-/

namespace EG.Potential

noncomputable section

/-- Marginal credit at degree `j` (used at positive degrees). -/
def weight (j : ℕ) : ℝ := (j : ℝ) ^ (-1 - 1/2000 : ℝ)

/-- Stored credit at one vertex; the range index `0` corresponds to degree `1`. -/
def credit (d : ℕ) : ℝ := ∑ i ∈ Finset.range d, weight (i+1)

/-- A single real constant, independent even of the vertex type. -/
def series : ℝ := ∑' i : ℕ, weight (i+1)

theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem credit_nonneg (d : ℕ) : 0 ≤ credit d :=
  Finset.sum_nonneg (fun i _ => weight_nonneg (i+1))

theorem credit_le_series (d : ℕ) : credit d ≤ series := by
  have hs : Summable weight := Real.summable_nat_rpow.mpr (by norm_num)
  exact ((summable_nat_add_iff 1).mpr hs).sum_le_tsum _ (fun i _ => weight_nonneg (i+1))

theorem credit_succ (d : ℕ) : credit (d+1) = credit d + weight (d+1) :=
  Finset.sum_range_succ ..

theorem credit_mono : Monotone credit := by
  apply monotone_nat_of_le_succ
  intro d
  rw [credit_succ]
  exact le_add_of_nonneg_right (weight_nonneg _)

theorem credit_drop {a b : ℕ} (h : a < b) : weight b ≤ credit b - credit a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  rw [credit_succ]
  have hm := credit_mono (show a ≤ d by omega)
  linarith

/-- Below the local retirement threshold in a neighborhood of size `u`,
each lost incidence is worth at least `1/u`. The exponent comparison is
`-1 ≤ (999/1000) * (-1 - 1/2000)`. -/
theorem inv_le_weight {u d : ℕ} (hu : 1 ≤ u) (hd : 0 < d)
    (h : (d : ℝ) ≤ (u : ℝ) ^ (999/1000 : ℝ)) : (u : ℝ)⁻¹ ≤ weight d := by
  calc
    (u : ℝ)⁻¹ = (u : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ (u : ℝ) ^ ((999/1000 : ℝ) * (-1 - 1/2000)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hu) (by norm_num)
    _ = ((u : ℝ) ^ (999/1000 : ℝ)) ^ (-1 - 1/2000 : ℝ) :=
      Real.rpow_mul (Nat.cast_nonneg _) _ _
    _ ≤ weight d := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hd) h (by norm_num)

variable {V : Type*} [DecidableEq V] {U S X : Finset V} {E F : ES V}

/-- The sum of stored credit in the *current* graph. -/
def phi (U : Finset V) (E : ES V) : ℝ := ∑ v ∈ U, credit (deg E v)

theorem phi_nonneg (U : Finset V) (E : ES V) : 0 ≤ phi U E :=
  Finset.sum_nonneg (fun _ _ => credit_nonneg _)

theorem phi_le (U : Finset V) (E : ES V) : phi U E ≤ series * U.card := by
  calc
    _ ≤ ∑ _v ∈ U, series := Finset.sum_le_sum fun _ _ => credit_le_series _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem phi_mono (hs : S ⊆ U) (hf : F ⊆ E) : phi S F ≤ phi U E := by
  calc
    _ ≤ ∑ v ∈ S, credit (deg E v) := Finset.sum_le_sum fun v _ => credit_mono (deg_mono hf v)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => credit_nonneg _)

/-- We can add the marginal credits over any subset of the vertices whose
current degrees strictly decrease. Other vertices contribute nonnegatively. -/
theorem marginal_le_drop (hs : S ⊆ U) (hf : F ⊆ E) (h : ∀ v ∈ S, deg F v < deg E v) :
    ∑ v ∈ S, weight (deg E v) ≤ phi U E - phi U F := by
  calc
    _ ≤ ∑ v ∈ S, (credit (deg E v) - credit (deg F v)) :=
      Finset.sum_le_sum fun v hv => credit_drop (h v hv)
    _ ≤ ∑ v ∈ U, (credit (deg E v) - credit (deg F v)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun v _ _ =>
        sub_nonneg.mpr (credit_mono (deg_mono hf v))
    _ = _ := Finset.sum_sub_distrib ..

/-- Budget available for the rest of the decomposition. `B` is the charge
allowed per permanently retired vertex. -/
def budget (B : ℕ) (U : Finset V) (E : ES V) : ℝ := (B : ℝ) * U.card + 6 * phi U E

theorem budget_nonneg (B : ℕ) (U : Finset V) (E : ES V) : 0 ≤ budget B U E := by
  have := phi_nonneg U E
  unfold budget
  positivity

theorem budget_le (B : ℕ) (U : Finset V) (E : ES V) :
    budget B U E ≤ ((B + ⌈6 * series⌉₊ : ℕ) : ℝ) * U.card := by
  have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (6 * series)) (Nat.cast_nonneg U.card (α := ℝ))
  rw [Nat.cast_add]
  unfold budget
  linarith only [hc, phi_le U E]

/-- A retirement costing at most `B` times the number of deleted vertices
can be paid for entirely from the vertex part of the budget. -/
theorem budget_retire {B k : ℕ} (hX : X ⊆ U) (hk : k ≤ B * X.card) :
    (k : ℝ) + budget B (U \ X) (E \ F) ≤ budget B U E := by
  have hc : ((U \ X).card : ℝ) + X.card = U.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hX
  have hk' : (k : ℝ) ≤ (B : ℝ) * X.card := by exact_mod_cast hk
  have hp : phi (U \ X) (E \ F) ≤ phi U E := phi_mono Finset.sdiff_subset Finset.sdiff_subset
  unfold budget
  linarith only [hk', hp, congrArg (fun x : ℝ => (B : ℝ) * x) hc]

/-- Cycle step: `L` is the subset of cycle vertices below the local threshold.
When `u ≤ 6*|L|`, their marginal credits alone pay for this piece. -/
theorem budget_cycle (B : ℕ) (hG : Good U E) {w : List V} (hw : (ring w).toFinset ⊆ E)
    {L : Finset V} (hL : L ⊆ w.toFinset) {u : ℕ} (hu : 0 < u) (hc : u ≤ 6 * L.card)
    (hlow : ∀ v ∈ L, (deg E v : ℝ) ≤ (u : ℝ) ^ (999/1000 : ℝ)) :
    1 + budget B U (E \ (ring w).toFinset) ≤ budget B U E := by
  have hdec (v : V) (hv : v ∈ L) : deg (E \ (ring w).toFinset) v < deg E v := by
    obtain ⟨x, hx⟩ := ring_incident (hL hv)
    exact deg_drop hw hx (Sym2.mem_mk_left v x)
  have hp := marginal_le_drop (hL.trans (ring_supported hG hw)) Finset.sdiff_subset hdec
  have hsum : (L.card : ℝ) * (u : ℝ)⁻¹ ≤ ∑ v ∈ L, weight (deg E v) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun v hv => inv_le_weight hu (Nat.zero_lt_of_lt (hdec v hv)) (hlow v hv))
  have hpaid : (1 : ℝ) ≤ 6 * ((L.card : ℝ) / u) := by
    rw [← mul_div_assoc, le_div_iff₀ (show 0 < (u : ℝ) by exact_mod_cast hu), one_mul]
    exact_mod_cast hc
  rw [div_eq_mul_inv] at hpaid
  unfold budget
  linarith only [hpaid, hsum, hp]

end

end EG.Potential
