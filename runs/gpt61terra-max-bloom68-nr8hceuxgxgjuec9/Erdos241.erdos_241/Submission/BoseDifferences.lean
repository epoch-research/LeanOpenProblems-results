import Submission.BoseCounting

/-!
# A triple-specific upper bound from signed differences

For a B₃ set, the values `a+b-c` with `{a,b}` a two-element subset and
`c` outside it are all distinct. Counting these values in an interval of
length at most `3N-2` gives an elementary cubic upper bound on `f(N,3)`.
-/

open Finset Filter Topology

namespace BoseDifferences

/-- The signed sums of a two-element subset and a disjoint singleton are
all different. -/
theorem signed_pair_count {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Icc 1 N) (hb : BoseCounting.IsBr A 3) :
    (A.card.choose 2) * (A.card - 2) ≤ 3*N - 2 := by
  classical
  let S := (powersetCard 2 A).sigma (fun B : Finset ℕ => A \ B)
  have hcard : S.card = (A.card.choose 2) * (A.card - 2) := by
    dsimp only [S]
    rw [Finset.card_sigma]
    calc
      _ = ∑ _B ∈ powersetCard 2 A, (A.card - 2) := by
        apply Finset.sum_congr rfl
        intro B hB
        rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hB).1,
          (Finset.mem_powersetCard.mp hB).2]
      _ = (A.card.choose 2) * (A.card - 2) := by
        simp [Finset.card_powersetCard]
  let F : (Σ _B : Finset ℕ, ℕ) → ℕ := fun z => z.1.val.sum + (N - z.2)
  have hle : S.card ≤ (Icc 2 (3*N-1)).card := by
    apply Finset.card_le_card_of_injOn F
    · intro z hz
      rcases Finset.mem_sigma.mp hz with ⟨hB, hc⟩
      have hBsub := (Finset.mem_powersetCard.mp hB).1
      have hBcard := (Finset.mem_powersetCard.mp hB).2
      have hsum : z.1.val.sum ≤ 2*N := by
        have h := Multiset.sum_le_card_nsmul z.1.val N (by
          intro x hx
          exact (mem_Icc.mp (hsub (hBsub (Finset.mem_val.mp hx)))).2)
        simpa [hBcard, nsmul_eq_mul] using h
      have hsum_lower : 2 ≤ z.1.val.sum := by
        have h := Multiset.card_nsmul_le_sum (s := z.1.val) (a := 1) (by
          intro x hx
          exact (mem_Icc.mp (hsub (hBsub (Finset.mem_val.mp hx)))).1)
        simpa [hBcard] using h
      have hcA : z.2 ∈ A := (Finset.mem_sdiff.mp hc).1
      have hc_bounds := mem_Icc.mp (hsub hcA)
      apply mem_Icc.mpr
      dsimp [F]
      constructor <;> omega
    · intro x hx y hy hxy
      rcases x with ⟨B, c⟩
      rcases y with ⟨D, d⟩
      rcases Finset.mem_sigma.mp hx with ⟨hB, hc⟩
      rcases Finset.mem_sigma.mp hy with ⟨hD, hd⟩
      obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
      obtain ⟨hDsub, hDcard⟩ := Finset.mem_powersetCard.mp hD
      obtain ⟨hcA, hcB⟩ := Finset.mem_sdiff.mp hc
      obtain ⟨hdA, hdD⟩ := Finset.mem_sdiff.mp hd
      have hcN : c ≤ N := (mem_Icc.mp (hsub hcA)).2
      have hdN : d ≤ N := (mem_Icc.mp (hsub hdA)).2
      have heqsum : d + B.val.sum = c + D.val.sum := by
        dsimp [F] at hxy
        omega
      have heq : d ::ₘ B.val = c ::ₘ D.val := by
        apply hb
        · simp [hBcard]
        · simp [hDcard]
        · intro z hz
          rcases Multiset.mem_cons.mp hz with h | h
          · simpa [h] using hdA
          · exact hBsub (Finset.mem_val.mp h)
        · intro z hz
          rcases Multiset.mem_cons.mp hz with h | h
          · simpa [h] using hcA
          · exact hDsub (Finset.mem_val.mp h)
        · simpa only [Multiset.sum_cons] using heqsum
      have hcd : c = d := by
        have hc_in : c ∈ d ::ₘ B.val := heq.symm ▸ Multiset.mem_cons_self c D.val
        rcases Multiset.mem_cons.mp hc_in with h | h
        · exact h
        · exact False.elim (hcB (Finset.mem_val.mp h))
      subst d
      have hBD : B = D := Finset.val_injective ((Multiset.cons_inj_right c).mp heq)
      subst D
      rfl
  have hrange : (Icc 2 (3*N-1)).card = 3*N-2 := by
    rw [Nat.card_Icc]
    omega
  rw [hcard, hrange] at hle
  exact hle

/-- The difference count applies to the extremal cardinality from the spec. -/
theorem f_signed_pair_count (N : ℕ) :
    (Erdos241.f N 3).choose 2 * (Erdos241.f N 3 - 2) ≤ 3*N - 2 := by
  obtain ⟨A, hsub, hb, hcard⟩ := BoseCounting.f_attained N 3
  simpa only [hcard] using signed_pair_count hsub hb

/-- A finite cubic bound using only signed differences and multiset uniqueness. -/
theorem f_shifted_cube_le (N : ℕ) :
    (Erdos241.f N 3 - 2)^3 ≤ 6*N - 4 := by
  let k := Erdos241.f N 3
  have hc : k.choose 2 * (k-2) ≤ 3*N-2 := f_signed_pair_count N
  have hchoose : 2 * k.choose 2 = k*(k-1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hmul := congrArg (fun t : ℕ => t * (k-2)) hchoose
  have hc2 := Nat.mul_le_mul_left 2 hc
  have hpow : (k-2)^3 ≤ k*(k-1)*(k-2) := by
    calc
      (k-2)^3 = (k-2)*(k-2)*(k-2) := by ring
      _ ≤ k*(k-1)*(k-2) := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul
        · omega
        · omega
  have hc2' : 2 * (k.choose 2 * (k-2)) ≤ 6*N-4 := by omega
  have hp2 : k*(k-1)*(k-2) = 2 * (k.choose 2 * (k-2)) := by nlinarith [hmul]
  exact hpow.trans (hp2.trans_le hc2')

/-- The elementary asymptotic constant obtained from signed differences. -/
noncomputable def upperConstant : ℝ := (6 : ℝ)^((1 : ℝ) / 3)

lemma upperConstant_pow : upperConstant^3 = 6 := by
  simpa only [upperConstant, one_div, Nat.cast_ofNat] using
    (Real.rpow_inv_natCast_pow (x := (6 : ℝ)) (n := 3) (by norm_num) (by decide))

lemma upperConstant_ge_one : 1 ≤ upperConstant := by
  exact Real.one_le_rpow (by norm_num) (by norm_num)

/-- Uniform upper estimate with an explicit, vanishing normalized error. -/
theorem f_le_upperConstant_root_add_two {N : ℕ} (hN : 0 < N) :
    (Erdos241.f N 3 : ℝ) ≤ upperConstant * BoseAsymptotic.scale 3 N + 2 := by
  let k := Erdos241.f N 3
  let s := BoseAsymptotic.scale 3 N
  have hs0 : 0 ≤ s := (BoseAsymptotic.scale_pos hN).le
  have hC0 : 0 ≤ upperConstant := le_trans (by norm_num) upperConstant_ge_one
  have hs3 : s^3 = (N : ℝ) := BoseAsymptotic.scale_pow 3 N (by decide)
  have hy3 : (upperConstant * s)^3 = 6 * (N : ℝ) := by
    rw [mul_pow, upperConstant_pow, hs3]
  have hc : (((k-2 : ℕ) : ℝ))^3 ≤ 6*(N : ℝ) := by
    have hnat : (k-2)^3 ≤ 6*N := (f_shifted_cube_le N).trans (Nat.sub_le _ _)
    exact_mod_cast hnat
  have hcube : (((k-2 : ℕ) : ℝ))^3 ≤ (upperConstant*s)^3 := by
    simpa only [hy3] using hc
  have hshift : ((k-2 : ℕ) : ℝ) ≤ upperConstant*s :=
    (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg hC0 hs0) (by decide : 3 ≠ 0)).mp hcube
  have hk_nat : k ≤ (k-2)+2 := by omega
  have hk : (k : ℝ) ≤ ((k-2 : ℕ) : ℝ)+2 := by exact_mod_cast hk_nat
  dsimp only [k, s] at *
  linarith

/-- The same estimate in the natural normalization of Erdős problem 241. -/
theorem ratio_le_upperConstant_add_error {N : ℕ} (hN : 0 < N) :
    (Erdos241.f N 3 : ℝ) / BoseAsymptotic.scale 3 N ≤
      upperConstant + 2 / BoseAsymptotic.scale 3 N := by
  have hs : 0 < BoseAsymptotic.scale 3 N := BoseAsymptotic.scale_pos hN
  calc
    _ ≤ (upperConstant * BoseAsymptotic.scale 3 N + 2) /
        BoseAsymptotic.scale 3 N :=
          div_le_div_of_nonneg_right (f_le_upperConstant_root_add_two hN) hs.le
    _ = upperConstant + 2 / BoseAsymptotic.scale 3 N := by field_simp

/-- Any constant strictly above `6^(1/3)` is eventually an upper bound. -/
theorem eventually_ratio_le_upperConstant_add (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (Erdos241.f N 3 : ℝ) / BoseAsymptotic.scale 3 N ≤
      upperConstant + ε := by
  have hs := BoseAsymptotic.scale_tendsto 3 (by decide)
  filter_upwards [hs.eventually (eventually_ge_atTop (2 / ε)), eventually_ge_atTop 1]
    with N hsN hN
  have hspos : 0 < BoseAsymptotic.scale 3 N := BoseAsymptotic.scale_pos (by omega)
  have herr : 2 / BoseAsymptotic.scale 3 N ≤ ε := by
    apply (div_le_iff₀ hspos).2
    have := (div_le_iff₀ hε).mp hsN
    nlinarith
  exact (ratio_le_upperConstant_add_error (by omega)).trans (by linarith)

/-- The upper limit in the triple problem is at most the real cube root of 6. -/
theorem limsup_ratio_le_upperConstant :
    Filter.limsup (fun N : ℕ =>
      (Erdos241.f N 3 : ℝ) / BoseAsymptotic.scale 3 N) atTop ≤ upperConstant := by
  have hco : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ =>
      (Erdos241.f N 3 : ℝ) / BoseAsymptotic.scale 3 N) := by
    apply IsCoboundedUnder.of_frequently_ge (a := (1/2 : ℝ))
    exact (BoseAsymptotic.eventually_ratio_gt_half (r := 3) (by decide)).frequently.mono
      (fun _ h => h.le)
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.limsup_le_of_le hco
  exact eventually_ratio_le_upperConstant_add ε hε

#print axioms f_le_upperConstant_root_add_two
#print axioms ratio_le_upperConstant_add_error
#print axioms limsup_ratio_le_upperConstant
#print axioms f_shifted_cube_le
#print axioms signed_pair_count
#print axioms f_signed_pair_count

end BoseDifferences
