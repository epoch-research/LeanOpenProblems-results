import Submission.Core

/-! Arithmetic of opposite and identical unit prefixes for a pair of positive integers. -/

namespace Erdos126

private lemma pair_val_same {u v p : ℕ} (hp : p.Prime) (hu : u ≠ 0) (hv : v ≠ 0)
    (hcop : u.Coprime v) :
    u.factorization p = v.factorization p ↔ (¬ p ∣ u) ∧ (¬ p ∣ v) := by
  have hn (hd : p ∣ u) (he : p ∣ v) : False := hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd he)
  constructor
  · intro h
    have he : p ∣ u ↔ p ∣ v := by
      rw [hp.dvd_iff_one_le_factorization hu, hp.dvd_iff_one_le_factorization hv, h]
    exact ⟨fun hd => hn hd (he.mp hd), fun hd => hn (he.mpr hd) hd⟩
  · rintro ⟨hd, he⟩
    rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.factorization_eq_zero_of_not_dvd he]

private lemma pair_unitRes {p u j : ℕ} (hp : p.Prime) (hu : ¬p ∣ u) :
    unitRes p j u = (u : ZMod (p^j)) := by
  simp only [unitRes, (Nat.ordCompl_eq_self_iff_zero_or_not_dvd u hp).2 (.inr hu)]

private lemma pair_hitPlus_base {p j u v : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hu : u ≠ 0) (hv : v ≠ 0) (hcop : u.Coprime v) : hitPlus p j u v ↔ p^j ∣ u+v := by
  rw [hitPlus, pair_val_same hp hu hv hcop]
  constructor
  · rintro ⟨⟨hd,he⟩, h⟩
    rw [pair_unitRes hp hd, pair_unitRes hp he, eq_neg_iff_add_eq_zero, ← Nat.cast_add,
      ZMod.natCast_eq_zero_iff] at h
    exact h
  · intro h
    have h' := (dvd_pow_self p hj.ne').trans h
    have hn (hd : p ∣ u) (he : p ∣ v) : False := hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd he)
    have hd : ¬p ∣ u := fun hd => hn hd ((Nat.dvd_add_iff_right hd).2 h')
    have he : ¬p ∣ v := fun he => hd ((Nat.dvd_add_iff_left he).2 h')
    refine ⟨⟨hd,he⟩, ?_⟩
    rw [pair_unitRes hp hd, pair_unitRes hp he, eq_neg_iff_add_eq_zero, ← Nat.cast_add,
      ZMod.natCast_eq_zero_iff]
    exact h

private lemma pair_hitMinus_base {p j u v : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hu : u ≠ 0) (hv : v ≠ 0) (hcop : u.Coprime v) (huv : u ≤ v) :
    hitMinus p j u v ↔ p^j ∣ v-u := by
  rw [hitMinus, pair_val_same hp hu hv hcop]
  constructor
  · rintro ⟨⟨hd,he⟩, h⟩
    rw [pair_unitRes hp hd, pair_unitRes hp he, ZMod.natCast_eq_natCast_iff,
      Nat.modEq_iff_dvd' huv] at h
    exact h
  · intro h
    have h' := (dvd_pow_self p hj.ne').trans h
    have hn (hd : p ∣ u) (he : p ∣ v) : False := hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd he)
    have hd : ¬p ∣ u := fun hd => hn hd ((Nat.dvd_sub_iff_left huv hd).1 h')
    have he : ¬p ∣ v := fun he => hd ((Nat.dvd_sub_iff_right huv he).1 h')
    refine ⟨⟨hd,he⟩, ?_⟩
    rw [pair_unitRes hp hd, pair_unitRes hp he, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' huv]
    exact h

private lemma pair_unit_scale {p : ℕ} (g j : ℕ) (hp : p.Prime) (hg : g ≠ 0) :
    IsUnit (unitRes p j g) :=
  (ZMod.isUnit_iff_coprime _ _).2 ((Nat.coprime_ordCompl hp hg).symm.pow_right j)

private lemma pair_unitRes_mul (p j g u : ℕ) :
    unitRes p j (g*u) = unitRes p j g * unitRes p j u := by
  unfold unitRes
  rw [Nat.ordCompl_mul, Nat.cast_mul]

private lemma pair_hitPlus_scale {g p j u v : ℕ} (hp : p.Prime) (hg : g ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) : hitPlus p j (g*u) (g*v) ↔ hitPlus p j u v := by
  have hunit := pair_unit_scale g j hp hg
  simp only [hitPlus, pair_unitRes_mul, ← mul_neg]
  simp only [Nat.factorization_mul hg hu, Nat.factorization_mul hg hv, Finsupp.add_apply,
    Nat.add_left_cancel_iff]
  exact and_congr_right (fun _ => ⟨hunit.mul_left_cancel, fun h => congrArg (unitRes p j g * ·) h⟩)

private lemma pair_hitMinus_scale {g p j u v : ℕ} (hp : p.Prime) (hg : g ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) : hitMinus p j (g*u) (g*v) ↔ hitMinus p j u v := by
  have hunit := pair_unit_scale g j hp hg
  simp only [hitMinus, pair_unitRes_mul]
  simp only [Nat.factorization_mul hg hu, Nat.factorization_mul hg hv, Finsupp.add_apply,
    Nat.add_left_cancel_iff]
  exact and_congr_right (fun _ => ⟨hunit.mul_left_cancel, fun h => congrArg (unitRes p j g * ·) h⟩)

/-- The omitted first binary digit. -/
private noncomputable def pairPen (p n : ℕ) : ℝ := if p = 2 ∧ 2 ∣ n then Real.log 2 else 0

private lemma pair_count_levels (P : ℕ → Prop) [DecidablePred P] {p T n : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hT : n ≤ T) (hP : ∀ j, 0 < j → (P j ↔ p^j ∣ n)) :
    (((levels p T).filter P).card : ℝ) * Real.log p =
      (n.factorization p : ℝ) * Real.log p - pairPen p n := by
  have hnlog : n.factorization p ≤ Nat.log p T :=
    Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hn.ne').trans hT)
  have hstart : 0 < startLvl p := by unfold startLvl; split <;> decide
  have hfilter : (levels p T).filter P = Finset.Icc (startLvl p) (n.factorization p) := by
    ext j
    simp only [levels, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj, _⟩, h⟩
      exact ⟨hj, (hp.pow_dvd_iff_le_factorization hn.ne').1 ((hP _ (hstart.trans_le hj)).1 h)⟩
    · rintro ⟨hj, h⟩
      exact ⟨⟨hj, h.trans hnlog⟩, (hP _ (hstart.trans_le hj)).2
        ((hp.pow_dvd_iff_le_factorization hn.ne').2 h)⟩
  rw [hfilter, Nat.card_Icc, startLvl]
  by_cases hp2 : p = 2
  · subst p
    by_cases hd : 2 ∣ n
    · have hv := (hp.dvd_iff_one_le_factorization hn.ne').1 hd
      have heq : n.factorization 2 + 1 - 2 = n.factorization 2 - 1 := by omega
      simp only [heq, pairPen, hd, and_self, if_true, Nat.cast_sub hv, Nat.cast_one,
        Nat.cast_ofNat]
      ring
    · simp [pairPen, hd, Nat.factorization_eq_zero_of_not_dvd hd]
  · simp [hp2, pairPen]

private lemma pair_sum_logs (S : Finset ℕ) (n : ℕ) (h : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  symm
  exact Finset.sum_subset h (fun p _ hp => by simp [Finsupp.notMem_support_iff.mp hp])

private lemma pair_sum_logs_le (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  rw [← pair_sum_logs (S ∪ n.primeFactors) n Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))

private lemma pair_sum_pen (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ S, pairPen p n ≤ Real.log 2 := by
  by_cases hn : 2 ∣ n
  · simp only [pairPen, hn, and_true, Finset.sum_ite_eq']
    split
    · rfl
    · exact Real.log_nonneg (by norm_num)
  · simpa [pairPen, hn] using Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)

private lemma pair_pen_sub {u v : ℕ} (huv : u ≤ v) (p : ℕ) : pairPen p (v-u) = pairPen p (u+v) := by
  have he : u+v = (v-u) + 2*u := by omega
  have h : 2 ∣ v-u ↔ 2 ∣ u+v := he ▸ Nat.dvd_add_iff_left (dvd_mul_right 2 u)
  simp only [pairPen, h]

private lemma pair_log_three {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    Real.log (u+v : ℕ) / 3 ≤ Real.log (u+v : ℕ) - Real.log 2 := by
  have hval : 3 ≤ u+v := by omega
  have hh : Real.log (3:ℝ) ≤ Real.log (u+v : ℕ) := Real.log_le_log (by norm_num) (by exact_mod_cast hval)
  have hpow : Real.log ((2:ℝ)^3) ≤ Real.log ((3:ℝ)^2) := Real.log_le_log (by norm_num) (by norm_num)
  simp only [Real.log_pow, Nat.cast_ofNat] at hpow
  linarith

private lemma pair_scaled_bounds (S : Finset ℕ) {g u v T : ℕ} (hg : g ≠ 0) (hu : 0 < u)
    (huv : u < v) (hcop : u.Coprime v) (hT : u+v ≤ T) (hS : ∀ p ∈ S, p.Prime)
    (hsub : (u+v).primeFactors ⊆ S) :
    (0 ≤ ∑ p ∈ S, (wPlus p T (g*u) (g*v) - wMinus p T (g*u) (g*v))) ∧
    Real.log (u+v : ℕ)/3 ≤ ∑ p ∈ S, wPlus p T (g*u) (g*v) := by
  classical
  have hv := hu.trans huv
  have plus (p : ℕ) (hp : p.Prime) : wPlus p T (g*u) (g*v) =
      ((u+v).factorization p : ℝ)*Real.log p - pairPen p (u+v) := by
    apply pair_count_levels _ hp (by omega) hT
    intro j hj
    exact (pair_hitPlus_scale hp hg hu.ne' hv.ne').trans
      (pair_hitPlus_base hp hj hu.ne' hv.ne' hcop)
  have minus (p : ℕ) (hp : p.Prime) : wMinus p T (g*u) (g*v) =
      ((v-u).factorization p : ℝ)*Real.log p - pairPen p (u+v) := by
    rw [← pair_pen_sub huv.le]
    apply pair_count_levels _ hp (by omega) (by omega)
    intro j hj
    exact (pair_hitMinus_scale hp hg hu.ne' hv.ne').trans
      (pair_hitMinus_base hp hj hu.ne' hv.ne' hcop huv.le)
  have hsplus := pair_sum_logs S (u+v) hsub
  have hsminus := pair_sum_logs_le S (v-u)
  constructor
  · calc
      0 ≤ Real.log (u+v : ℕ) - Real.log (v-u : ℕ) := sub_nonneg.mpr
        (Real.log_le_log (by exact_mod_cast Nat.sub_pos_of_lt huv) (by exact_mod_cast (show v-u ≤ u+v by omega)))
      _ ≤ (∑ p ∈ S, ((u+v).factorization p : ℝ)*Real.log p) -
          ∑ p ∈ S, ((v-u).factorization p : ℝ)*Real.log p := by linarith
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        rw [plus p (hS p hp), minus p (hS p hp)]
        ring
  · calc
      Real.log (u+v : ℕ)/3 ≤ Real.log (u+v : ℕ) - Real.log 2 := pair_log_three hu huv
      _ ≤ (∑ p ∈ S, ((u+v).factorization p : ℝ)*Real.log p) - ∑ p ∈ S, pairPen p (u+v) := by
        linarith [pair_sum_pen S (u+v)]
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun p hp => (plus p (hS p hp)).symm)

private lemma pair_bounds_lt (S : Finset ℕ) {a b T : ℕ} (ha : 0 < a) (hlt : a < b)
    (hT : normSum a b ≤ T) (hS : ∀ p ∈ S, p.Prime) (hsub : (a+b).primeFactors ⊆ S) :
    (0 ≤ ∑ p ∈ S, (wPlus p T a b - wMinus p T a b)) ∧
    Real.log (normSum a b : ℝ) / 3 ≤ ∑ p ∈ S, wPlus p T a b := by
  let g := a.gcd b
  let u := a / g
  let v := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd ha (a.gcd_dvd_left b)) hg
  have hu_eq : g*u = a := Nat.mul_div_cancel' (a.gcd_dvd_left b)
  have hv_eq : g*v = b := Nat.mul_div_cancel' (a.gcd_dvd_right b)
  have huv : u < v := Nat.lt_of_mul_lt_mul_left (show g*u < g*v by rwa [hu_eq, hv_eq])
  have hsum : a+b = g*(u+v) := by rw [mul_add, hu_eq, hv_eq]
  have heq : normSum a b = u+v := Nat.div_eq_of_eq_mul_right hg hsum
  have hsub' : (u+v).primeFactors ⊆ S :=
    (Nat.primeFactors_mono (hsum ▸ dvd_mul_left (u+v) g) (by omega : a+b ≠ 0)).trans hsub
  rw [heq] at hT ⊢
  simpa only [hu_eq, hv_eq] using pair_scaled_bounds S hg.ne' hu huv
    (Nat.coprime_div_gcd_div_gcd hg) hT hS hsub'

private lemma pair_wPlus_symm (p T a b : ℕ) : wPlus p T b a = wPlus p T a b := by
  have h (j : ℕ) : hitPlus p j b a ↔ hitPlus p j a b := by
    rw [hitPlus, hitPlus, eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm (unitRes p j b)]
    exact and_congr_left (fun _ => eq_comm)
  classical
  have hf : (levels p T).filter (fun j => hitPlus p j b a) =
      (levels p T).filter (fun j => hitPlus p j a b) := by ext j; simp only [Finset.mem_filter, h]
  simp only [wPlus, hf]

private lemma pair_wMinus_symm (p T a b : ℕ) : wMinus p T b a = wMinus p T a b := by
  have h (j : ℕ) : hitMinus p j b a ↔ hitMinus p j a b :=
    and_congr eq_comm eq_comm
  classical
  have hf : (levels p T).filter (fun j => hitMinus p j b a) =
      (levels p T).filter (fun j => hitMinus p j a b) := by ext j; simp only [Finset.mem_filter, h]
  simp only [wMinus, hf]

private lemma pair_bounds (S : Finset ℕ) {a b T : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hT : normSum a b ≤ T) (hS : ∀ p ∈ S, p.Prime) (hsub : (a+b).primeFactors ⊆ S) :
    (0 ≤ ∑ p ∈ S, (wPlus p T a b - wMinus p T a b)) ∧
    Real.log (normSum a b : ℝ) / 3 ≤ ∑ p ∈ S, wPlus p T a b := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact pair_bounds_lt S ha hlt hT hS hsub
  · have hs : normSum b a = normSum a b := by simp only [normSum, Nat.add_comm b a, Nat.gcd_comm b a]
    simpa only [hs, pair_wPlus_symm _ _ a b, pair_wMinus_symm _ _ a b] using
      pair_bounds_lt S hb hgt (hs ▸ hT) hS (Nat.add_comm b a ▸ hsub)

/-- The restricted prime support of the normalized sum accounts for at least as many
weighted opposite digits as identical digits. -/
theorem pair_balance (S : Finset ℕ) {a b T : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hT : normSum a b ≤ T) (hS : ∀ p ∈ S, p.Prime) (hsub : (a+b).primeFactors ⊆ S) :
    0 ≤ ∑ p ∈ S, (wPlus p T a b - wMinus p T a b) :=
  (pair_bounds S ha hb hab hT hS hsub).1

/-- Omitting the first binary digit costs at most two-thirds of the logarithmic height. -/
theorem pair_lower (S : Finset ℕ) {a b T : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hT : normSum a b ≤ T) (hS : ∀ p ∈ S, p.Prime) (hsub : (a+b).primeFactors ⊆ S) :
    Real.log (normSum a b : ℝ) / 3 ≤ ∑ p ∈ S, wPlus p T a b :=
  (pair_bounds S ha hb hab hT hS hsub).2

end Erdos126
