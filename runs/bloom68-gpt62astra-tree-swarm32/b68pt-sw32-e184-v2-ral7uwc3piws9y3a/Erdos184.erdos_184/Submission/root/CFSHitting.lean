import FormalConjecturesUtil

/-! # A sampling lemma for the routing reservoir

A family of at most `n³` large sets can be simultaneously hit many times by a set
of `O(n^(8/9))` vertices. We count tuples which miss a specified member using
the union bound, then repeatedly take such hitting sets for the still-deficient
members.
-/

open Filter

namespace Erdos184.CFS

private theorem exists_hitter {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (k : ℕ) (B : ℝ)
    (hB : ∀ S ∈ F, (Sᶜ.card : ℝ) ≤ B)
    (hsmall : (F.card : ℝ) * B ^ k < (Fintype.card V : ℝ) ^ k) :
    ∃ U : Finset V, U.card ≤ k ∧ ∀ S ∈ F, (U ∩ S).Nonempty := by
  classical
  let bad (S : Finset V) : Finset (Fin k → V) := Fintype.piFinset fun _ ↦ Sᶜ
  have hbound : ((F.biUnion bad).card : ℝ) ≤ (F.card : ℝ) * B ^ k := by
    calc
      ((F.biUnion bad).card : ℝ) ≤ ∑ S ∈ F, ((bad S).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := F) (t := bad))
      _ ≤ ∑ _S ∈ F, B ^ k := Finset.sum_le_sum fun S hS ↦ by
        dsimp [bad]; rw [Fintype.card_piFinset_const, Nat.cast_pow]
        exact pow_le_pow_left₀ (by positivity) (hB _ hS) k
      _ = (F.card : ℝ) * B ^ k := by simp
  have hh : (F.biUnion bad).card < (Finset.univ : Finset (Fin k → V)).card := by
    rw [Finset.card_univ, Fintype.card_pi_const]
    exact_mod_cast hbound.trans_lt hsmall
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  refine ⟨Finset.univ.image a, (Finset.card_image_le).trans (by simp), ?_⟩
  intro S hs
  by_contra hmiss
  apply ha
  apply Finset.mem_biUnion.mpr ⟨S,hs,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  exact Finset.mem_compl.mpr fun hmem ↦ hmiss ⟨a i, Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hmem⟩⟩

private theorem multi_hit {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (k r : ℕ) (B : ℝ)
    (hsmall : (F.card : ℝ) * B ^ k < (Fintype.card V : ℝ) ^ k)
    (hB₀ : 0 ≤ B)
    (hB : ∀ S ∈ F, (Fintype.card V : ℝ) - S.card + r ≤ B) :
    ∃ U : Finset V, U.card ≤ r * k ∧ ∀ S ∈ F, r ≤ (S ∩ U).card := by
  classical
  suffices aux : ∀ j ≤ r, ∃ U : Finset V, U.card ≤ j * k ∧ ∀ S ∈ F, j ≤ (S ∩ U).card by
    exact aux _ le_rfl
  intro j
  induction j with
  | zero => intro _; exact ⟨∅, by simp, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨U, hU, hh⟩ := ih (by omega)
    let T := F.filter fun S ↦ (S ∩ U).card ≤ j
    let F' := T.image fun S ↦ S \ U
    have hF' : F'.card ≤ F.card := Finset.card_image_le.trans (Finset.card_filter_le ..)
    have hbad : ∀ S' ∈ F', (S'ᶜ.card : ℝ) ≤ B := by
      intro S' hS'
      obtain ⟨S, hST, rfl⟩ := Finset.mem_image.mp hS'
      obtain ⟨hs, hSj⟩ := Finset.mem_filter.mp hST
      rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
      have hcount := Finset.card_sdiff_add_card_inter S U
      have hcount' : (((S \ U).card : ℝ) + (S ∩ U).card) = S.card := by exact_mod_cast hcount
      have hSr : ((S ∩ U).card : ℝ) ≤ r := by exact_mod_cast (show _ ≤ r by omega)
      linarith [hB S hs]
    obtain ⟨H, hH, hhit⟩ := exists_hitter F' k B hbad (lt_of_le_of_lt (by gcongr) hsmall)
    refine ⟨U ∪ H, (Finset.card_union_le _ _).trans (by rw [Nat.succ_mul]; omega), ?_⟩
    intro S hs
    have hsub : S ∩ U ⊆ S ∩ (U ∪ H) := Finset.inter_subset_inter_left Finset.subset_union_left
    by_cases hdef : (S ∩ U).card ≤ j
    · have hST : S ∈ T := Finset.mem_filter.mpr ⟨hs, hdef⟩
      obtain ⟨a, ha⟩ := hhit _ (Finset.mem_image.mpr ⟨S, hST, rfl⟩)
      obtain ⟨haH, hsd⟩ := Finset.mem_inter.mp ha
      obtain ⟨haS, hnaU⟩ := Finset.mem_sdiff.mp hsd
      have hlt : (S ∩ U).card < (S ∩ (U ∪ H)).card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
        intro heq
        have hot : a ∈ S ∩ (U ∪ H) := Finset.mem_inter.mpr ⟨haS, Finset.mem_union_right _ haH⟩
        exact hnaU (Finset.mem_inter.mp (heq.symm ▸ hot)).2
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (hh _ hs) hlt)
    · exact (Nat.lt_of_not_ge hdef).trans_le (Finset.card_le_card hsub)


private theorem eventually_mul_rpow_le (c a b : ℝ) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have hh := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop c
  filter_upwards [hh, eventually_ge_atTop (1 : ℕ)] with n hn h1
  change c ≤ (n : ℝ) ^ (b - a) at hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    c * (n : ℝ) ^ a ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a := by gcongr
    _ = (n : ℝ) ^ b := by rw [← Real.rpow_add hn', sub_add_cancel]

private theorem tuple_union_bound (x M : ℝ) (k : ℕ) (hx : 0 < x) (hMx : M ≤ x)
    (hlog : 3 * Real.log x < (k : ℝ) * (M / x)) :
    x ^ 3 * (x - M) ^ k < x ^ k := by
  have he : (x - M) / x ≤ Real.exp (-(M / x)) := by
    rw [sub_div, div_self hx.ne']
    linarith [Real.add_one_le_exp (-(M / x))]
  have hpow := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hMx) hx.le) he k
  have hez : x ^ 3 * Real.exp (-(M / x)) ^ k < 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_log (pow_pos hx 3), ← Real.exp_add,
      Real.exp_lt_one_iff, Real.log_pow]
    push_cast
    linarith
  have hr : x ^ 3 * (x - M) ^ k / x ^ k < 1 := calc
    x ^ 3 * (x - M) ^ k / x ^ k = x ^ 3 * ((x - M) / x) ^ k := by rw [div_pow]; ring
    _ ≤ x ^ 3 * Real.exp (-(M / x)) ^ k := by gcongr
    _ < 1 := hez
  simpa only [one_mul] using (div_lt_iff₀ (pow_pos hx k)).mp hr

/-- Many simultaneous hits in a small reservoir for all members of a polynomial-size
family of large sets. -/
theorem exists_reservoir_sampling.{u} : ∃ n0 : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (n : ℕ), n = Fintype.card V → n0 ≤ n → ∀ F : Finset (Finset V),
    F.card ≤ n ^ 3 → (∀ S ∈ F, (n : ℝ) ^ (7 / 9 : ℝ) ≤ S.card) →
    ∃ U : Finset V, (U.card : ℝ) ≤ 4 * (n : ℝ) ^ (8 / 9 : ℝ) ∧
      ∀ S ∈ F, 6 * (n : ℝ) ^ (65 / 100 : ℝ) ≤ (S ∩ U).card := by
  have evA := eventually_mul_rpow_le 14 (65 / 100) (7 / 9) (by norm_num)
  have evB := eventually_mul_rpow_le 14 (88 / 100) (8 / 9) (by norm_num)
  have evC := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 7 / 900 by norm_num)).bound (c := 1 / 8) (by norm_num))
  have ev := (((evA.and evB).and evC).and (eventually_ge_atTop (1 : ℕ)))
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp ev
  refine ⟨n0, ?_⟩
  intro V _ _ n hn hnlarge F hF hFS
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, h1⟩ := hn0 n hnlarge
  let x : ℝ := n
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast h1
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  change 14 * x ^ (65 / 100 : ℝ) ≤ x ^ (7 / 9 : ℝ) at ha
  change 14 * x ^ (88 / 100 : ℝ) ≤ x ^ (8 / 9 : ℝ) at hb
  change ‖Real.log x‖ ≤ 1 / 8 * ‖x ^ (7 / 900 : ℝ)‖ at hc
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hc
  let r : ℕ := ⌈6 * x ^ (65 / 100 : ℝ)⌉₊
  let k : ℕ := ⌈x ^ (23 / 100 : ℝ)⌉₊
  let M := x ^ (7 / 9 : ℝ) / 2
  have hM : M ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (7 / 9 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    dsimp [M]; linarith
  have hM' : 0 < M := by dsimp [M]; positivity
  have hr1 : 6 * x ^ (65 / 100 : ℝ) ≤ r := Nat.le_ceil _
  have hr2 : (r : ℝ) ≤ 7 * x ^ (65 / 100 : ℝ) := by
    have hbig := Real.one_le_rpow hx1 (show (0 : ℝ) ≤ 65 / 100 by norm_num)
    have h := Nat.ceil_lt_add_one (a := 6 * x ^ (65 / 100 : ℝ)) (by positivity)
    change (r : ℝ) < _ at h; linarith
  have hk1 : x ^ (23 / 100 : ℝ) ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) ≤ 2 * x ^ (23 / 100 : ℝ) := by
    have hbig := Real.one_le_rpow hx1 (show (0 : ℝ) ≤ 23 / 100 by norm_num)
    have h := Nat.ceil_lt_add_one (a := x ^ (23 / 100 : ℝ)) (by positivity)
    change (k : ℝ) < _ at h; linarith
  have hxy : x ^ (7 / 900 : ℝ) / 2 = x ^ (23 / 100 : ℝ) * (M / x) := by
    dsimp [M]; field_simp [hx0.ne']
    rw [← Real.rpow_add hx0]
    calc
      _ = x ^ ((7 / 900 : ℝ) + 1) := by rw [Real.rpow_add hx0, Real.rpow_one]
      _ = _ := by norm_num
  have hsmall := tuple_union_bound x M k hx0 hM (calc
    3 * Real.log x < x ^ (7 / 900 : ℝ) / 2 := by
      linarith [Real.rpow_pos_of_pos hx0 (7 / 900)]
    _ = _ := hxy
    _ ≤ (k : ℝ) * (M / x) := by gcongr)
  have hsmall' : (F.card : ℝ) * (x - M) ^ k < (Fintype.card V : ℝ) ^ k := by
    rw [← hn]; change _ < x ^ k
    refine lt_of_le_of_lt ?_ hsmall
    exact mul_le_mul_of_nonneg_right (by dsimp [x]; exact_mod_cast hF) (pow_nonneg (sub_nonneg.mpr hM) _)
  obtain ⟨U, hU, hUk⟩ := multi_hit F k r (x-M) hsmall' (sub_nonneg.mpr hM) (by
    intro S hS
    rw [← hn]; change x - S.card + r ≤ x - M
    have hs := hFS S hS; change x ^ (7 / 9 : ℝ) ≤ S.card at hs
    dsimp [M]; linarith)
  refine ⟨U, ?_, fun S hS ↦ hr1.trans (by exact_mod_cast hUk S hS)⟩
  change (U.card : ℝ) ≤ 4 * x ^ (8 / 9 : ℝ)
  calc
    (U.card : ℝ) ≤ (r : ℝ) * k := by exact_mod_cast hU
    _ ≤ (7 * x ^ (65 / 100 : ℝ)) * (2 * x ^ (23 / 100 : ℝ)) := by gcongr
    _ = 14 * x ^ (88 / 100 : ℝ) := by
      rw [show (88 / 100 : ℝ) = 65 / 100 + 23 / 100 by norm_num, Real.rpow_add hx0]
      ring
    _ ≤ x ^ (8 / 9 : ℝ) := hb
    _ ≤ 4 * x ^ (8 / 9 : ℝ) := by linarith [Real.rpow_nonneg hx0.le (8 / 9)]

end Erdos184.CFS
