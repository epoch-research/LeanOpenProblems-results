import FormalConjecturesUtil

/-! # Bad prefixes of a uniform random ordering -/

namespace E548

/-- Indicator that a proposition fails. -/
noncomputable def miss (P : Prop) : ℚ := by
  classical
  exact if P then 0 else 1

/-- Expected fraction of the prefixes of a uniform ordering of `W` on which `P` fails.
There are `U.card! * (W.card - U.card)!` orderings with prefix set `U`. -/
noncomputable def risk {V : Type*} [DecidableEq V] (P : Finset V → Prop) (W : Finset V) : ℚ :=
  ∑ U ∈ W.powerset, miss (P U) * U.card.factorial * (W.card - U.card).factorial /
    (W.card + 1).factorial

variable {V : Type*} [DecidableEq V]

/-- Unnormalized count, with the two factorials written symmetrically. -/
private noncomputable def mass (P : Finset V → Prop) (W : Finset V) : ℚ :=
  ∑ U ∈ W.powerset, miss (P U) * U.card.factorial * (W \ U).card.factorial

private theorem risk_eq_mass_div (P : Finset V → Prop) (W : Finset V) :
    risk P W = mass P W / (W.card + 1).factorial := by
  unfold risk mass
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU)]

private theorem sum_factorial_erase {D : Finset V} (hD : D.Nonempty) :
    (∑ z ∈ D, ((D.erase z).card.factorial : ℚ)) = D.card.factorial := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hD)
  calc
    _ = ∑ _z ∈ D, (k.factorial : ℚ) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      simp [Finset.card_erase_of_mem hz, hk]
    _ = _ := by simp [hk, Nat.factorial_succ, nsmul_eq_mul]

/-- Split off the full prefix. For each proper prefix `U`, the last element of an ordering
can be any element of `W \ U`. -/
private theorem mass_last (P : Finset V → Prop) (W : Finset V) :
    mass P W = miss (P W) * W.card.factorial + ∑ z ∈ W, mass P (W.erase z) := by
  classical
  let f (U : Finset V) : ℚ := miss (P U) * U.card.factorial
  change (∑ U ∈ W.powerset, f U * (W \ U).card.factorial) =
    f W + ∑ z ∈ W, ∑ U ∈ (W.erase z).powerset, f U * (W.erase z \ U).card.factorial
  rw [← Finset.add_sum_erase W.powerset _ (Finset.mem_powerset_self W)]
  simp only [Finset.sdiff_self, Finset.card_empty, Nat.factorial_zero, Nat.cast_one, mul_one]
  apply congrArg (f W + ·)
  symm
  calc
    _ = ∑ U ∈ W.powerset.erase W, ∑ z ∈ W \ U, f U * (W.erase z \ U).card.factorial := by
      apply Finset.sum_comm'
      intro z U
      simp only [Finset.mem_powerset, Finset.subset_erase, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨hz, hUW, hzU⟩
        exact ⟨⟨hz, hzU⟩, fun e => hzU (e ▸ hz), hUW⟩
      · rintro ⟨⟨hz, hzU⟩, _, hUW⟩
        exact ⟨hz, hUW, hzU⟩
    _ = _ := by
      refine Finset.sum_congr rfl fun U hU => ?_
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hU
      have hD : (W \ U).Nonempty := Finset.sdiff_nonempty.mpr fun h =>
        hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hsub) h)
      rw [← Finset.mul_sum]
      simp only [Finset.erase_sdiff_comm, sum_factorial_erase hD]

/-- Decomposition by the last element of the ordering. -/
theorem risk_last (P : Finset V → Prop) (W : Finset V) :
    ((W.card : ℚ) + 1) * risk P W = miss (P W) + ∑ z ∈ W, risk P (W.erase z) := by
  have hf : (W.card.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero W.card
  have hn : (W.card : ℚ) + 1 ≠ 0 := by positivity
  calc
    _ = mass P W / W.card.factorial := by
      rw [risk_eq_mass_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    _ = miss (P W) + ∑ z ∈ W, mass P (W.erase z) / W.card.factorial := by
      rw [mass_last P W, add_div, Finset.sum_div, mul_div_cancel_right₀ _ hf]
    _ = _ := by
      apply congrArg (miss (P W) + ·)
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [risk_eq_mass_div, Finset.card_erase_add_one hz]

/-- Reversing an ordering complements its prefix sets, preserving their weights. -/
private theorem risk_compl (P : Finset V → Prop) (W : Finset V) :
    risk (fun U => P (W \ U)) W = risk P W := by
  rw [risk_eq_mass_div, risk_eq_mass_div]
  apply congrArg (· / ((W.card + 1).factorial : ℚ))
  unfold mass
  have hm (U : Finset V) (_ : U ∈ W.powerset) : W \ U ∈ W.powerset :=
    Finset.mem_powerset.mpr Finset.sdiff_subset
  have hi (U : Finset V) (hU : U ∈ W.powerset) : W \ (W \ U) = U :=
    Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)
  refine Finset.sum_nbij' (W \ ·) (W \ ·) hm hm hi hi ?_
  intro U hU
  simp only [hi U hU]
  ring

/-- Decomposition by the first element of the ordering. -/
theorem risk_first (P : Finset V → Prop) (W : Finset V) :
    ((W.card : ℚ) + 1) * risk P W =
      miss (P ∅) + ∑ z ∈ W, risk (fun U => P (insert z U)) (W.erase z) := by
  rw [← risk_compl P W, risk_last, Finset.sdiff_self]
  apply congrArg (miss (P ∅) + ·)
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← risk_compl (fun U => P (insert z U)) (W.erase z)]
  unfold risk
  refine Finset.sum_congr rfl fun U hU => ?_
  have hzU : z ∈ W \ U :=
    Finset.mem_sdiff.mpr ⟨hz, (Finset.subset_erase.mp (Finset.mem_powerset.mp hU)).2⟩
  simp only [Finset.erase_sdiff_comm, Finset.insert_erase hzU]

theorem risk_antitone {P Q : Finset V → Prop} {W : Finset V}
    (h : ∀ U ⊆ W, P U → Q U) : risk Q W ≤ risk P W := by
  unfold risk
  refine Finset.sum_le_sum fun U hU => ?_
  gcongr
  by_cases hp : P U
  · simp [miss, hp, h U (Finset.mem_powerset.mp hU) hp]
  · by_cases hq : Q U <;> simp [miss, hp, hq]

theorem risk_nonneg (P : Finset V → Prop) (W : Finset V) : 0 ≤ risk P W := by
  unfold risk
  refine Finset.sum_nonneg fun U _ => ?_
  have hm : 0 ≤ miss (P U) := by by_cases hp : P U <;> simp [miss, hp]
  positivity

theorem risk_all_bad {P : Finset V → Prop} {W : Finset V}
    (h : ∀ U ⊆ W, ¬ P U) : risk P W = 1 := by
  revert h
  induction W using Finset.eraseInduction with
  | H W ih =>
    intro h
    have ht : miss (P W) = 1 := by simp [miss, h W (by rfl)]
    have hs : (∑ z ∈ W, risk P (W.erase z)) = ∑ _z ∈ W, (1 : ℚ) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      exact ih z hz fun U hU => h U (hU.trans (Finset.erase_subset ..))
    apply mul_left_cancel₀ (a := (W.card : ℚ) + 1) (by positivity)
    rw [risk_last, ht, hs]
    simp [add_comm]

theorem risk_all_good {P : Finset V → Prop} {W : Finset V}
    (h : ∀ U ⊆ W, P U) : risk P W = 0 := by
  unfold risk
  refine Finset.sum_eq_zero fun U hU => ?_
  simp [miss, h U (Finset.mem_powerset.mp hU)]

end E548
