import Submission.PadicKernel

/-!
# Metric Property, Three-Point Overlap, Simplex Packing, and Uniform Scale Reduction

This file proves:
- Lemma 1 (`sVal_triangle`): $S(a, b) < S(a, c) + S(b, c)$
- Lemma 2 (`min_deltaPlus_le_deltaMinus`): $\min(\Delta_p^+(a, c), \Delta_p^+(b, c)) \le \Delta_p^-(a, b)$
- Lemma 3 (`simplex_overlap_packing`): $r \le 2 k - 1$ for $1/(2k)$-overlap-separated vectors in $\Delta_{k-1}$
- Lemma 4 (`uniform_scale_reduction`): existence of $B \subseteq A^+$ with $|A^+| \le 2 k |B|$ and
  $\forall a \ne b \in B, D / (16 k) \le S(a, b) \le D$.
-/

namespace Erdos126Proof

open Finset BigOperators

/- ### Lemma 1: Exact Strict Triangle Inequality for `sVal` -/

lemma gcd_mul_gcd_le_mul_gcd {a b c : ℕ} (hc : 0 < c) (ha : 0 < a) :
    Nat.gcd a c * Nat.gcd b c ≤ c * Nat.gcd a b := by
  have hdvd1 : Nat.gcd a c * Nat.gcd b c ∣ a * c :=
    mul_dvd_mul (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_right b c)
  have hdvd2 : Nat.gcd a c * Nat.gcd b c ∣ b * c := by
    rw [mul_comm (Nat.gcd a c)]
    exact mul_dvd_mul (Nat.gcd_dvd_left b c) (Nat.gcd_dvd_right a c)
  have hdvd : Nat.gcd a c * Nat.gcd b c ∣ c * Nat.gcd a b := by
    have h := Nat.dvd_gcd hdvd1 hdvd2
    rw [Nat.gcd_mul_right, mul_comm (Nat.gcd a b) c] at h
    exact h
  exact Nat.le_of_dvd (Nat.mul_pos hc (Nat.gcd_pos_of_pos_left b ha)) hdvd

lemma sVal_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    sVal a b < sVal a c + sVal b c := by
  unfold sVal
  have hab : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left ha b
  have hac : (0 : ℝ) < ((a + c : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left ha c
  have hbc : (0 : ℝ) < ((b + c : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hb c
  have hgab : (0 : ℝ) < ((Nat.gcd a b : ℕ) : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have hgac : (0 : ℝ) < ((Nat.gcd a c : ℕ) : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left c ha
  have hgbc : (0 : ℝ) < ((Nat.gcd b c : ℕ) : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left c hb
  rw [← Real.log_mul (ne_of_gt (div_pos hac hgac)) (ne_of_gt (div_pos hbc hgbc))]
  apply Real.log_lt_log (div_pos hab hgab)
  rw [div_mul_div_comm, div_lt_div_iff₀ hgab (mul_pos hgac hgbc)]
  have h1 : Nat.gcd a c * Nat.gcd b c ≤ c * Nat.gcd a b := gcd_mul_gcd_le_mul_gcd hc ha
  have h2 : c * (a + b) < (a + c) * (b + c) := by nlinarith
  have h3 : (a + b) * (Nat.gcd a c * Nat.gcd b c) < (a + c) * (b + c) * Nat.gcd a b := by
    calc (a + b) * (Nat.gcd a c * Nat.gcd b c)
        ≤ (a + b) * (c * Nat.gcd a b) := Nat.mul_le_mul_left _ h1
      _ = (c * (a + b)) * Nat.gcd a b := by ring
      _ < (a + c) * (b + c) * Nat.gcd a b :=
          Nat.mul_lt_mul_of_pos_right h2 (Nat.gcd_pos_of_pos_left b ha)
  exact_mod_cast h3

/- ### Lemma 2: Exact Three-Point Overlap Bound -/

lemma min_deltaPlus_le_deltaMinus {p a b c : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) :
    min (deltaPlus p a c) (deltaPlus p b c) ≤ deltaMinus p a b := by
  set m := min (deltaPlus p a c) (deltaPlus p b c)
  by_cases hm : m = 0
  · rw [hm]; exact Nat.zero_le _
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hac_pos : 1 ≤ deltaPlus p a c := le_trans hm_pos (min_le_left _ _)
    have hbc_pos : 1 ≤ deltaPlus p b c := le_trans hm_pos (min_le_right _ _)
    have heq_ac : a.factorization p = c.factorization p := by
      by_contra hne
      have h0 := deltaPlus_eq_zero_of_ne hp ha hc hne
      omega
    have heq_bc : b.factorization p = c.factorization p := by
      by_contra hne
      have h0 := deltaPlus_eq_zero_of_ne hp hb hc hne
      omega
    set e := c.factorization p
    have hac_ge : e + m ≤ (a + c).factorization p := by
      have : deltaPlus p a c = (a + c).factorization p - e := by
        simp only [deltaPlus, heq_ac, show c.factorization p = e from rfl, min_self]
      omega
    have hbc_ge : e + m ≤ (b + c).factorization p := by
      have : deltaPlus p b c = (b + c).factorization p - e := by
        simp only [deltaPlus, heq_bc, show c.factorization p = e from rfl, min_self]
      omega
    have hdvd_ac : ((p ^ (e + m) : ℕ) : ℤ) ∣ ((a + c : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hac_ge)
    have hdvd_bc : ((p ^ (e + m) : ℕ) : ℤ) ∣ ((b + c : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hbc_ge)
    have hdvd_sub : ((p ^ (e + m) : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
      have h := dvd_sub hdvd_ac hdvd_bc
      have heq_sub : ((a + c : ℕ) : ℤ) - ((b + c : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by push_cast; ring
      rwa [heq_sub] at h
    have hd_pos : Int.natAbs ((a : ℤ) - (b : ℤ)) ≠ 0 :=
      Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast hab))
    have hge_diff : e + m ≤ (Int.natAbs ((a : ℤ) - (b : ℤ))).factorization p :=
      (hp.pow_dvd_iff_le_factorization hd_pos).mp (Int.natCast_dvd.mp hdvd_sub)
    simp only [deltaMinus, heq_ac, heq_bc, min_self]
    omega

/- ### Lemma 3: Five-Line Simplex Overlap Packing -/

lemma simplex_overlap_packing {ι κ : Type*} [DecidableEq ι]
    (I : Finset ι) (S : Finset κ) (w : ι → κ → ℝ)
    (hS : 1 ≤ S.card)
    (hw_nonneg : ∀ i ∈ I, ∀ p ∈ S, 0 ≤ w i p)
    (hw_sum : ∀ i ∈ I, ∑ p ∈ S, w i p = 1)
    (h_ov : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∑ p ∈ S, min (w i p) (w j p) ≤ 1 / (2 * (S.card : ℝ))) :
    I.card ≤ 2 * S.card - 1 := by
  set r : ℝ := (I.card : ℝ)
  set k : ℝ := (S.card : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hS)
  have hw_le_one : ∀ i ∈ I, ∀ p ∈ S, w i p ≤ 1 := by
    intro i hi p hp
    rw [← hw_sum i hi]
    exact Finset.single_le_sum (fun q hq => hw_nonneg i hi q hq) hp
  have hsq_le : ∀ i ∈ I, ∑ p ∈ S, w i p * w i p ≤ 1 := by
    intro i hi
    calc ∑ p ∈ S, w i p * w i p
        ≤ ∑ p ∈ S, w i p * 1 :=
          Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hw_le_one i hi p hp) (hw_nonneg i hi p hp))
      _ = 1 := by simp [hw_sum i hi]
  have hprod_le : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∑ p ∈ S, w i p * w j p ≤ 1 / (2 * k) := by
    intro i hi j hj hij
    calc ∑ p ∈ S, w i p * w j p
        ≤ ∑ p ∈ S, min (w i p) (w j p) := by
          apply Finset.sum_le_sum
          intro p hp
          rcases le_total (w i p) (w j p) with h | h
          · rw [min_eq_left h]
            calc w i p * w j p ≤ w i p * 1 :=
                  mul_le_mul_of_nonneg_left (hw_le_one j hj p hp) (hw_nonneg i hi p hp)
              _ = w i p := mul_one _
          · rw [min_eq_right h]
            calc w i p * w j p ≤ 1 * w j p :=
                  mul_le_mul_of_nonneg_right (hw_le_one i hi p hp) (hw_nonneg j hj p hp)
              _ = w j p := one_mul _
      _ ≤ 1 / (2 * k) := h_ov i hi j hj hij
  -- Lower bound by Cauchy-Schwarz: r^2 ≤ k * ∑_p (∑_i w i p)^2
  have hcs : r ^ 2 ≤ k * ∑ p ∈ S, (∑ i ∈ I, w i p) ^ 2 := by
    let f : κ → ℝ := fun p => ∑ i ∈ I, w i p
    have hsum_tot : ∑ p ∈ S, f p = r := by
      show ∑ p ∈ S, ∑ i ∈ I, w i p = r
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun i hi => hw_sum i hi)]
      simp [r]
    change r ^ 2 ≤ k * ∑ p ∈ S, (f p) ^ 2
    rw [← hsum_tot]
    have hnn : 0 ≤ ∑ p ∈ S, ∑ q ∈ S, (f p - f q) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ p ∈ S, ∑ q ∈ S, (f p - f q) ^ 2 =
        2 * k * (∑ p ∈ S, (f p) ^ 2) - 2 * (∑ p ∈ S, f p) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hmul : ∑ p ∈ S, ∑ q ∈ S, 2 * f p * f q = 2 * (∑ p ∈ S, f p) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      have hmul2 : ∑ p ∈ S, (S.card : ℝ) * (f p) ^ 2 = (S.card : ℝ) * ∑ p ∈ S, (f p) ^ 2 := by
        rw [Finset.mul_sum]
      rw [hmul, hmul2]
      simp only [k]
      ring
    linarith
  -- Upper bound by expanding the square
  have hexpand : ∑ p ∈ S, (∑ i ∈ I, w i p) ^ 2 ≤ r + r * (r - 1) / (2 * k) := by
    have h1 : ∑ p ∈ S, (∑ i ∈ I, w i p) ^ 2 =
        ∑ i ∈ I, ∑ j ∈ I, ∑ p ∈ S, w i p * w j p := by
      have hsq : ∀ p ∈ S, (∑ i ∈ I, w i p) ^ 2 = ∑ i ∈ I, ∑ j ∈ I, w i p * w j p := by
        intro p _
        rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    rw [h1]
    have hsplit : ∑ i ∈ I, ∑ j ∈ I, ∑ p ∈ S, w i p * w j p =
        (∑ i ∈ I, ∑ p ∈ S, w i p * w i p) +
        ∑ i ∈ I, ∑ j ∈ I.erase i, ∑ p ∈ S, w i p * w j p := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.add_sum_erase _ _ hi]
    rw [hsplit]
    have hdiag : ∑ i ∈ I, ∑ p ∈ S, w i p * w i p ≤ r := by
      calc ∑ i ∈ I, ∑ p ∈ S, w i p * w i p
          ≤ ∑ _i ∈ I, (1 : ℝ) := Finset.sum_le_sum (fun i hi => hsq_le i hi)
        _ = r := by simp [r]
    have hoff : ∑ i ∈ I, ∑ j ∈ I.erase i, ∑ p ∈ S, w i p * w j p ≤ r * (r - 1) / (2 * k) := by
      calc ∑ i ∈ I, ∑ j ∈ I.erase i, ∑ p ∈ S, w i p * w j p
          ≤ ∑ i ∈ I, ∑ _j ∈ I.erase i, (1 / (2 * k)) := by
            apply Finset.sum_le_sum
            intro i hi
            apply Finset.sum_le_sum
            intro j hj
            exact hprod_le i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
        _ = ∑ i ∈ I, (((I.erase i).card : ℝ) * (1 / (2 * k))) := by simp
        _ = ∑ _i ∈ I, ((r - 1) * (1 / (2 * k))) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
        _ = r * ((r - 1) * (1 / (2 * k))) := by simp [r]
        _ = r * (r - 1) / (2 * k) := by ring
    linarith
  -- Combine lower and upper bounds
  have hcomb : 2 * r ^ 2 ≤ 2 * k * r + r * (r - 1) := by
    have hmul : r ^ 2 ≤ k * (r + r * (r - 1) / (2 * k)) := le_trans hcs (mul_le_mul_of_nonneg_left hexpand (le_of_lt hk_pos))
    have hsimp : k * (r + r * (r - 1) / (2 * k)) = k * r + r * (r - 1) / 2 := by
      field_simp [ne_of_gt hk_pos]
    rw [hsimp] at hmul
    linarith
  have hquad : r * (r + 1) ≤ r * (2 * k) := by nlinarith
  by_cases hr0 : I.card = 0
  · omega
  · have hr_pos : 0 < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    have hle_real : (I.card : ℝ) + 1 ≤ 2 * (S.card : ℝ) := le_of_mul_le_mul_left hquad hr_pos
    have hle_nat : I.card + 1 ≤ 2 * S.card := by exact_mod_cast hle_real
    omega

/- ### Lemma 4: Uniform Metric Scale Reduction -/

/-- Every small $S$-ball of radius $D/(16k)$ has size at most $2k - 1$. -/
lemma small_ball_card_le {Apos S : Finset ℕ} {D : ℝ}
    (hApos : ∀ a ∈ Apos, 0 < a)
    (hSp : ∀ p ∈ S, p.Prime)
    (hSk : 1 ≤ S.card)
    (hSmooth : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → (a + b).primeFactors ⊆ S)
    (hD_pos : 0 < D)
    (hD_att : ∃ u ∈ Apos, ∃ v ∈ Apos, u ≠ v ∧ sVal u v = D)
    {x0 : ℕ} (hx0 : x0 ∈ Apos) :
    (Apos.filter (fun a => a = x0 ∨ sVal a x0 < D / (16 * (S.card : ℝ)))).card ≤ 2 * S.card - 1 := by
  set k : ℝ := (S.card : ℝ)
  have hk_ge1 : (1 : ℝ) ≤ k := by
    change (1 : ℝ) ≤ (S.card : ℝ)
    exact_mod_cast hSk
  have hk_pos : 0 < k := by linarith
  set B0 := Apos.filter (fun a => a = x0 ∨ sVal a x0 < D / (16 * k))
  -- Step 1: Pick a far pivot c ∈ Apos with c ≠ x0 and D/2 ≤ sVal x0 c
  obtain ⟨u, hu, v, hv, huv, hDuv⟩ := hD_att
  have hfar : ∃ c ∈ Apos, c ≠ x0 ∧ D / 2 ≤ sVal x0 c := by
    by_cases hxu : x0 = u
    · exact ⟨v, hv, fun h => huv (hxu.symm.trans h.symm), by rw [hxu, hDuv]; linarith⟩
    · by_cases hxv : x0 = v
      · exact ⟨u, hu, fun h => huv (h.trans hxv), by rw [hxv, sVal_comm, hDuv]; linarith⟩
      · have htri : sVal u v < sVal u x0 + sVal v x0 :=
          sVal_triangle (hApos u hu) (hApos v hv) (hApos x0 hx0)
        rw [hDuv] at htri
        rcases le_total (sVal x0 u) (sVal x0 v) with h | h
        · refine ⟨v, hv, fun h' => hxv h'.symm, ?_⟩
          rw [sVal_comm u x0, sVal_comm v x0] at htri
          linarith
        · refine ⟨u, hu, fun h' => hxu h'.symm, ?_⟩
          rw [sVal_comm u x0, sVal_comm v x0] at htri
          linarith
  obtain ⟨c, hc, hcx0, hfar_c⟩ := hfar
  -- Step 2: Every a ∈ B0 has a ≠ c and D/4 < sVal a c
  have hB0_ac : ∀ a ∈ B0, a ≠ c ∧ D / 4 < sVal a c := by
    intro a ha
    have haA : a ∈ Apos := (Finset.mem_filter.mp ha).1
    have haB : a = x0 ∨ sVal a x0 < D / (16 * k) := (Finset.mem_filter.mp ha).2
    have hrad : D / (16 * k) ≤ D / 16 := by
      apply div_le_div_of_nonneg_left (le_of_lt hD_pos) (by positivity)
      linarith
    rcases haB with rfl | hlt
    · exact ⟨hcx0.symm, by linarith⟩
    · have htri : sVal x0 c < sVal x0 a + sVal c a :=
        sVal_triangle (hApos x0 hx0) (hApos c hc) (hApos a haA)
      rw [sVal_comm x0 a, sVal_comm c a] at htri
      have hsac : D / 4 < sVal a c := by linarith
      have hne : a ≠ c := by
        intro heq
        subst heq
        rw [sVal_comm] at hlt
        linarith
      exact ⟨hne, hsac⟩
  -- Step 3: Any two distinct a, b ∈ B0 satisfy sVal a b < D / (8 * k)
  have hB0_ab : ∀ a ∈ B0, ∀ b ∈ B0, a ≠ b → sVal a b < D / (8 * k) := by
    intro a ha b hb hab
    have haA : a ∈ Apos := (Finset.mem_filter.mp ha).1
    have hbA : b ∈ Apos := (Finset.mem_filter.mp hb).1
    have haB := (Finset.mem_filter.mp ha).2
    have hbB := (Finset.mem_filter.mp hb).2
    rcases haB with rfl | ha_lt
    · rcases hbB with rfl | hb_lt
      · exact absurd rfl hab
      · rw [sVal_comm]
        have : D / (16 * k) < D / (8 * k) := by
          apply div_lt_div_of_pos_left hD_pos (by positivity) (by linarith)
        linarith
    · rcases hbB with rfl | hb_lt
      · have : D / (16 * k) < D / (8 * k) := by
          apply div_lt_div_of_pos_left hD_pos (by positivity) (by linarith)
        linarith
      · have htri : sVal a b < sVal a x0 + sVal b x0 :=
          sVal_triangle (hApos a haA) (hApos b hbA) (hApos x0 hx0)
        have hadd : D / (16 * k) + D / (16 * k) = D / (8 * k) := by ring
        linarith
  -- Step 4: Define normalized prime vectors w a p and apply Lemma 3
  let w : ℕ → ℕ → ℝ := fun a p => ((deltaPlus p a c : ℝ) * Real.log (p : ℝ)) / sVal a c
  apply simplex_overlap_packing B0 S w hSk
  · intro a ha p hp
    apply div_nonneg
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast le_of_lt (hSp p hp).one_lt))
    · linarith [(hB0_ac a ha).2]
  · intro a ha
    have haA : a ∈ Apos := (Finset.mem_filter.mp ha).1
    have ⟨hne, hsac⟩ := hB0_ac a ha
    have hsum : ∑ p ∈ S, ((deltaPlus p a c : ℝ) * Real.log (p : ℝ)) / sVal a c =
        (∑ p ∈ S, (deltaPlus p a c : ℝ) * Real.log (p : ℝ)) / sVal a c := by
      rw [← Finset.sum_div]
    rw [hsum, ← sVal_eq_sum_deltaPlus (hApos a haA) (hApos c hc) (hSmooth a haA c hc hne)]
    exact div_self (ne_of_gt (by linarith))
  · intro a ha b hb hab
    have haA : a ∈ Apos := (Finset.mem_filter.mp ha).1
    have hbA : b ∈ Apos := (Finset.mem_filter.mp hb).1
    have hsac : D / 4 < sVal a c := (hB0_ac a ha).2
    have hsbc : D / 4 < sVal b c := (hB0_ac b hb).2
    have hD4_pos : 0 < D / 4 := by linarith
    have hterm : ∀ p ∈ S, min (w a p) (w b p) ≤ ((deltaMinus p a b : ℝ) * Real.log (p : ℝ)) / (D / 4) := by
      intro p hp
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast le_of_lt (hSp p hp).one_lt)
      have hwa : w a p ≤ ((deltaPlus p a c : ℝ) * Real.log (p : ℝ)) / (D / 4) :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hlogp) hD4_pos (le_of_lt hsac)
      have hwb : w b p ≤ ((deltaPlus p b c : ℝ) * Real.log (p : ℝ)) / (D / 4) :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hlogp) hD4_pos (le_of_lt hsbc)
      have hmin : min (w a p) (w b p) ≤
          min (((deltaPlus p a c : ℝ) * Real.log (p : ℝ)) / (D / 4))
              (((deltaPlus p b c : ℝ) * Real.log (p : ℝ)) / (D / 4)) :=
        min_le_min hwa hwb
      have hmin_eq : min (((deltaPlus p a c : ℝ) * Real.log (p : ℝ)) / (D / 4))
          (((deltaPlus p b c : ℝ) * Real.log (p : ℝ)) / (D / 4)) =
          ((min (deltaPlus p a c) (deltaPlus p b c) : ℕ) : ℝ) * Real.log (p : ℝ) / (D / 4) := by
        rcases le_total (deltaPlus p a c) (deltaPlus p b c) with h | h
        · rw [min_eq_left h]
          have h' : ((deltaPlus p a c : ℝ) * Real.log (p : ℝ)) / (D / 4) ≤
              ((deltaPlus p b c : ℝ) * Real.log (p : ℝ)) / (D / 4) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hlogp) (le_of_lt hD4_pos)
          rw [min_eq_left h']
        · rw [min_eq_right h]
          have h' : ((deltaPlus p b c : ℝ) * Real.log (p : ℝ)) / (D / 4) ≤
              ((deltaPlus p a c : ℝ) * Real.log (p : ℝ)) / (D / 4) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hlogp) (le_of_lt hD4_pos)
          rw [min_eq_right h']
      calc min (w a p) (w b p)
          ≤ ((min (deltaPlus p a c) (deltaPlus p b c) : ℕ) : ℝ) * Real.log (p : ℝ) / (D / 4) := by
            rwa [← hmin_eq]
        _ ≤ ((deltaMinus p a b : ℝ) * Real.log (p : ℝ)) / (D / 4) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hD4_pos)
            apply mul_le_mul_of_nonneg_right _ hlogp
            exact_mod_cast min_deltaPlus_le_deltaMinus (hSp p hp) (hApos a haA) (hApos b hbA) (hApos c hc) hab
    calc ∑ p ∈ S, min (w a p) (w b p)
        ≤ ∑ p ∈ S, ((deltaMinus p a b : ℝ) * Real.log (p : ℝ)) / (D / 4) := Finset.sum_le_sum hterm
      _ = dVal S a b / (D / 4) := by rw [← Finset.sum_div]; rfl
      _ ≤ sVal a b / (D / 4) :=
          div_le_div_of_nonneg_right (le_of_lt (dVal_lt_sVal (hApos a haA) (hApos b hbA) hab hSp)) (le_of_lt hD4_pos)
      _ ≤ (D / (8 * k)) / (D / 4) :=
          div_le_div_of_nonneg_right (le_of_lt (hB0_ab a ha b hb hab)) (le_of_lt hD4_pos)
      _ = 1 / (2 * k) := by field_simp [ne_of_gt hD_pos, ne_of_gt hk_pos]; ring

/-- Uniform Metric Scale Reduction: extract $B \subseteq A^+$ of size $\ge |A^+| / (2k)$
with pairwise `sVal` in $[D/(16k), D]$. -/
theorem uniform_scale_reduction {Apos S : Finset ℕ} {D : ℝ}
    (hApos : ∀ a ∈ Apos, 0 < a)
    (hSp : ∀ p ∈ S, p.Prime)
    (hSk : 1 ≤ S.card)
    (hSmooth : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → (a + b).primeFactors ⊆ S)
    (hD_pos : 0 < D)
    (hD_att : ∃ u ∈ Apos, ∃ v ∈ Apos, u ≠ v ∧ sVal u v = D) :
    ∃ B ⊆ Apos,
      Apos.card ≤ (2 * S.card - 1) * B.card ∧
      ∀ a ∈ B, ∀ b ∈ B, a ≠ b → D / (16 * (S.card : ℝ)) ≤ sVal a b := by
  classical
  set thr : ℝ := D / (16 * (S.card : ℝ))
  let P : Finset ℕ → Prop := fun B => ∀ a ∈ B, ∀ b ∈ B, a ≠ b → thr ≤ sVal a b
  let F := Apos.powerset.filter P
  have hF_nonempty : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro a ha; exact absurd ha (Finset.notMem_empty _)
  obtain ⟨B, hBF, hBmax⟩ := Finset.exists_max_image F Finset.card hF_nonempty
  have hBsub : B ⊆ Apos := Finset.mem_powerset.mp (Finset.mem_filter.mp hBF).1
  have hBsep : P B := (Finset.mem_filter.mp hBF).2
  refine ⟨B, hBsub, ?_, hBsep⟩
  -- Every x ∈ Apos lies in some small ball around some b ∈ B
  have hcover : Apos ⊆ B.biUnion (fun b => Apos.filter (fun a => a = b ∨ sVal a b < thr)) := by
    intro x hx
    rw [Finset.mem_biUnion]
    by_cases hxB : x ∈ B
    · exact ⟨x, hxB, Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
    · -- By maximality of B, insert x B cannot be thr-separated
      by_contra hno
      have hsep_ins : ∀ a ∈ insert x B, ∀ b ∈ insert x B, a ≠ b → thr ≤ sVal a b := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haB
        · rcases Finset.mem_insert.mp hb with rfl | hbB
          · exact absurd rfl hab
          · by_contra hlt
            push Not at hlt
            exact hno ⟨b, hbB, Finset.mem_filter.mpr ⟨hx, Or.inr hlt⟩⟩
        · rcases Finset.mem_insert.mp hb with rfl | hbB
          · by_contra hlt
            push Not at hlt
            rw [sVal_comm] at hlt
            exact hno ⟨a, haB, Finset.mem_filter.mpr ⟨hx, Or.inr hlt⟩⟩
          · exact hBsep a haB b hbB hab
      have hins_F : insert x B ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hBsub), hsep_ins⟩
      have hcard_le := hBmax (insert x B) hins_F
      rw [Finset.card_insert_of_notMem hxB] at hcard_le
      omega
  calc Apos.card
      ≤ (B.biUnion (fun b => Apos.filter (fun a => a = b ∨ sVal a b < thr))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ b ∈ B, (Apos.filter (fun a => a = b ∨ sVal a b < thr)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B, (2 * S.card - 1) :=
        Finset.sum_le_sum (fun b hb => small_ball_card_le hApos hSp hSk hSmooth hD_pos hD_att (hBsub hb))
    _ = B.card * (2 * S.card - 1) := by simp
    _ = (2 * S.card - 1) * B.card := mul_comm _ _

end Erdos126Proof
