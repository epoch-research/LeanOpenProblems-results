import FormalConjecturesUtil

/-!
# Basic Factorization, Logarithm, and Collision-Entropy Lemmas
-/

namespace Erdos126

open Finset

def AddSmooth (A P : Finset ℕ) : Prop :=
  (∀ p ∈ P, p.Prime) ∧
  (∀ a ∈ A, 0 < a) ∧
  (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ P)

noncomputable def logGcdP (P : Finset ℕ) (a b : ℕ) : ℝ :=
  ∑ p ∈ P, (min (a.factorization p) (b.factorization p) : ℝ) * Real.log p

def absDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

lemma absDiff_pos_of_ne {a b : ℕ} (h : a ≠ b) : 0 < absDiff a b := by
  unfold absDiff
  split_ifs with hab
  · exact Nat.sub_pos_of_lt (lt_of_le_of_ne hab h)
  · exact Nat.sub_pos_of_lt (lt_of_not_ge hab)

lemma absDiff_lt_add {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : absDiff a b < a + b := by
  unfold absDiff
  split_ifs <;> omega

lemma absDiff_le_sub_of_mem_dyadic {a b X : ℕ} (ha1 : X ≤ 2 * a) (ha2 : a ≤ X)
    (hb1 : X ≤ 2 * b) (hb2 : b ≤ X) : 2 * absDiff a b ≤ X := by
  unfold absDiff
  split_ifs <;> omega

lemma mod_eq_iff_dvd_absDiff {a b m : ℕ} :
    a % m = b % m ↔ m ∣ absDiff a b := by
  unfold absDiff
  split_ifs with hab
  · exact Nat.modEq_iff_dvd' hab
  · have hba : b ≤ a := le_of_not_ge hab
    exact eq_comm.trans (Nat.modEq_iff_dvd' hba)

lemma prod_pow_factorization_dvd_self (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {x : ℕ} (hx : 0 < x) :
    (∏ p ∈ P, p ^ x.factorization p) ∣ x := by
  rw [← Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (hP p hp).ne_zero) hx.ne']
  intro q
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hP p hp).ne_zero)]
  simp only [Finset.sum_apply', Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  by_cases hq : q ∈ P
  · rw [Finset.sum_eq_single q]
    · simp [(hP q hq).factorization]
    · intro p hp hpq
      simp [(hP p hp).factorization, hpq]
    · intro hq'; exact absurd hq hq'
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro p hp
      have hpq : p ≠ q := fun h => hq (h ▸ hp)
      simp [(hP p hp).factorization, hpq]

lemma sum_factorization_mul_log_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {x : ℕ} (hx : 0 < x) :
    ∑ p ∈ P, (x.factorization p : ℝ) * Real.log p ≤ Real.log x := by
  have hdvd := prod_pow_factorization_dvd_self P hP hx
  have hprod_pos : (0 : ℝ) < (∏ p ∈ P, p ^ x.factorization p : ℕ) := by
    exact_mod_cast Finset.prod_pos fun p hp => pow_pos (hP p hp).pos _
  have hprod_le : ((∏ p ∈ P, p ^ x.factorization p : ℕ) : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hx hdvd
  calc ∑ p ∈ P, (x.factorization p : ℝ) * Real.log p
      = ∑ p ∈ P, Real.log ((p ^ x.factorization p : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        push_cast
        rw [Real.log_pow]
    _ = Real.log ((∏ p ∈ P, p ^ x.factorization p : ℕ) : ℝ) := by
        push_cast
        symm
        apply Real.log_prod
        intro p hp
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hP p hp).ne_zero)
    _ ≤ Real.log x := Real.log_le_log hprod_pos hprod_le

lemma log_eq_sum_factorization (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {x : ℕ} (hx : 0 < x) (hsub : x.primeFactors ⊆ P) :
    Real.log x = ∑ p ∈ P, (x.factorization p : ℝ) * Real.log p := by
  have hself : ∏ p ∈ P, p ^ x.factorization p = x := by
    have h1 := Nat.prod_factorization_pow_eq_self hx.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h1
    symm
    calc x = ∏ p ∈ x.primeFactors, p ^ x.factorization p := h1.symm
      _ = ∏ p ∈ P, p ^ x.factorization p := by
        refine Finset.prod_subset hsub ?_
        intro p _ hpnot
        have hz : x.factorization p = 0 := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpnot
          exact hpnot
        rw [hz, pow_zero]
  have hcast : (x : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ x.factorization p) := by
    exact_mod_cast hself.symm
  rw [hcast]
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hP p hp).ne_zero))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_pow]

lemma logGcdP_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a b : ℕ) :
    0 ≤ logGcdP P a b := by
  unfold logGcdP
  refine Finset.sum_nonneg fun p hp => ?_
  exact mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le))

lemma logGcdP_le_sum_left (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a b : ℕ) :
    logGcdP P a b ≤ ∑ p ∈ P, (a.factorization p : ℝ) * Real.log p := by
  unfold logGcdP
  refine Finset.sum_le_sum fun p hp => ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le))
  exact_mod_cast min_le_left _ _

lemma logGcdP_le_log_left (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {a : ℕ} (ha : 0 < a) (b : ℕ) :
    logGcdP P a b ≤ Real.log a :=
  (logGcdP_le_sum_left P hP a b).trans (sum_factorization_mul_log_le P hP ha)

lemma logGcdP_le_log_right (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ) {b : ℕ} (hb : 0 < b) :
    logGcdP P a b ≤ Real.log b := by
  have hle : logGcdP P a b ≤ ∑ p ∈ P, (b.factorization p : ℝ) * Real.log p := by
    unfold logGcdP
    refine Finset.sum_le_sum fun p hp => ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le))
    exact_mod_cast min_le_right _ _
  exact hle.trans (sum_factorization_mul_log_le P hP hb)

lemma logGcdP_le_log_sub_of_factorization_eq_zero (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {a b p0 : ℕ} (hp0 : p0 ∈ P) (ha0 : a.factorization p0 = 0) (hb : 0 < b) :
    logGcdP P a b ≤ Real.log b - (b.factorization p0 : ℝ) * Real.log p0 := by
  have hsum : logGcdP P a b + (b.factorization p0 : ℝ) * Real.log p0 ≤
      ∑ p ∈ P, (b.factorization p : ℝ) * Real.log p := by
    unfold logGcdP
    rw [← Finset.add_sum_erase P (fun p => (min (a.factorization p) (b.factorization p) : ℝ) * Real.log p) hp0]
    rw [← Finset.add_sum_erase P (fun p => (b.factorization p : ℝ) * Real.log p) hp0]
    have hmin0 : min (a.factorization p0 : ℝ) (b.factorization p0 : ℝ) * Real.log p0 = 0 := by
      simp [ha0]
    rw [hmin0, zero_add]
    rw [add_comm (∑ x ∈ P.erase p0, min _ _ * _)]
    refine add_le_add le_rfl ?_
    refine Finset.sum_le_sum fun p hp => ?_
    refine mul_le_mul_of_nonneg_right ?_
      (Real.log_nonneg (by exact_mod_cast (hP p (Finset.mem_of_mem_erase hp)).one_lt.le))
    exact_mod_cast min_le_right _ _
  linarith [sum_factorization_mul_log_le P hP hb]

lemma factorization_le_nat_log {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    x.factorization p ≤ Nat.log p x := by
  have hdvd : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
  have hle : p ^ x.factorization p ≤ x := Nat.le_of_dvd hx hdvd
  exact Nat.le_log_of_pow_le hp.one_lt hle

lemma nat_log_mul_log_le {p Y : ℕ} (hp : 2 ≤ p) (hY : 0 < Y) :
    (Nat.log p Y : ℝ) * Real.log p ≤ Real.log Y := by
  have hpow : p ^ Nat.log p Y ≤ Y := Nat.pow_log_le_self p hY.ne'
  have hpow_pos : (0 : ℝ) < (p ^ Nat.log p Y : ℕ) := by
    exact_mod_cast pow_pos (by omega : 0 < p) _
  have hle : ((p ^ Nat.log p Y : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hpow
  calc (Nat.log p Y : ℝ) * Real.log p
      = Real.log ((p ^ Nat.log p Y : ℕ) : ℝ) := by push_cast; rw [Real.log_pow]
    _ ≤ Real.log Y := Real.log_le_log hpow_pos hle

lemma card_Icc_dvd_le_factorization {p x T : ℕ} (hp : p.Prime) (hx : 0 < x) :
    (Finset.Icc 1 T).sum (fun t => if p ^ t ∣ x then 1 else 0) ≤ x.factorization p := by
  have hsub : (Finset.Icc 1 T).filter (fun t => p ^ t ∣ x) ⊆ Finset.Icc 1 (x.factorization p) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    refine ⟨ht.1.1, ?_⟩
    exact (hp.pow_dvd_iff_le_factorization hx.ne').mp ht.2
  calc (Finset.Icc 1 T).sum (fun t => if p ^ t ∣ x then 1 else 0)
      = ((Finset.Icc 1 T).filter (fun t => p ^ t ∣ x)).card := by
        rw [Finset.sum_boole, Finset.card_filter]; simp
    _ ≤ (Finset.Icc 1 (x.factorization p)).card := Finset.card_le_card hsub
    _ = x.factorization p := by simp [Nat.card_Icc]

lemma factorization_eq_card_Icc_dvd {p x T : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hT : x.factorization p ≤ T) :
    x.factorization p = (Finset.Icc 1 T).sum (fun t => if p ^ t ∣ x then 1 else 0) := by
  have heq : (Finset.Icc 1 T).filter (fun t => p ^ t ∣ x) = Finset.Icc 1 (x.factorization p) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hx.ne']
    omega
  have hsum : (Finset.Icc 1 T).sum (fun t => if p ^ t ∣ x then 1 else 0) =
      ((Finset.Icc 1 T).filter (fun t => p ^ t ∣ x)).card := by
    rw [Finset.sum_boole, Finset.card_filter]; simp
  rw [hsum, heq]
  simp [Nat.card_Icc]

lemma inv_le_log_sub_log_pred {u : ℕ} (hu : 2 ≤ u) :
    (u : ℝ)⁻¹ ≤ Real.log u - Real.log ((u - 1 : ℕ) : ℝ) := by
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hu1_pos : (0 : ℝ) < ((u - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u - 1)
  have hcast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
  have hratio_pos : (0 : ℝ) < ((u - 1 : ℕ) : ℝ) / u := div_pos hu1_pos hu_pos
  have hlog := Real.log_le_sub_one_of_pos hratio_pos
  rw [Real.log_div hu1_pos.ne' hu_pos.ne'] at hlog
  rw [hcast] at hlog
  have hcalc : ((u : ℝ) - 1) / u - 1 = -(u : ℝ)⁻¹ := by
    field_simp
    ring
  rw [hcast]
  linarith

lemma sum_inv_Icc_le_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ u ∈ Finset.Icc (a + 1) b, (u : ℝ)⁻¹ ≤ Real.log ((b : ℝ) / a) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [Real.log_div hb_pos.ne' ha_pos.ne']
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ k + 1)]
    have hinv := inv_le_log_sub_log_pred (by omega : 2 ≤ k + 1)
    have hpred : (k + 1 - 1 : ℕ) = k := by omega
    rw [hpred] at hinv
    have ih' := ih hk_pos
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    linarith

lemma sum_inv_Icc_one_le {b : ℕ} (hb : 1 ≤ b) :
    ∑ u ∈ Finset.Icc 1 b, (u : ℝ)⁻¹ ≤ 1 + Real.log b := by
  have hsplit : Finset.Icc 1 b = insert 1 (Finset.Icc 2 b) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h2 := sum_inv_Icc_le_log_div (a := 1) (b := b) le_rfl hb
  simp only [Nat.cast_one, div_one] at h2 ⊢
  linarith

lemma residue_collision_bound (B : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    ((B.offDiag).filter (fun x => m ∣ x.1 + x.2)).card ≤
      B.card + ((B.offDiag).filter (fun x => m ∣ absDiff x.1 x.2)).card := by
  classical
  let c : ℕ → ℕ := fun r => (B.filter (fun b => b % m = r)).card
  let negMod : ℕ → ℕ := fun r => (m - r % m) % m
  have hneg_mem : ∀ r ∈ Finset.range m, negMod r ∈ Finset.range m := fun r _ =>
    Finset.mem_range.mpr (Nat.mod_lt _ hm)
  have hneg_invol : ∀ r ∈ Finset.range m, negMod (negMod r) = r := by
    intro r hr
    rw [Finset.mem_range] at hr
    dsimp [negMod]
    rw [Nat.mod_eq_of_lt hr]
    by_cases hrz : r = 0
    · subst hrz; simp
    · have hlt : m - r < m := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      have hlt2 : m - (m - r) = r := by omega
      rw [hlt2, Nat.mod_eq_of_lt hr]
  have h_add_le : ((B.offDiag).filter (fun x => m ∣ x.1 + x.2)).card ≤
      ∑ r ∈ Finset.range m, c r * c (negMod r) := by
    have hmap : (B.offDiag).filter (fun x => m ∣ x.1 + x.2) ⊆
        (Finset.range m).biUnion (fun r =>
          (B.filter (fun b => b % m = r)) ×ˢ (B.filter (fun b => b % m = negMod r))) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_offDiag] at hx
      rcases hx with ⟨⟨hx1, hx2, _⟩, hdvd⟩
      rw [Finset.mem_biUnion]
      refine ⟨x.1 % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨hx1, rfl⟩, ⟨hx2, ?_⟩⟩
      dsimp [negMod]
      rw [Nat.mod_mod_of_dvd _ (dvd_refl m)]
      have hmod0 : (x.1 % m + x.2 % m) % m = 0 := by
        rw [← Nat.add_mod]
        exact Nat.mod_eq_zero_of_dvd hdvd
      have hr1 : x.1 % m < m := Nat.mod_lt _ hm
      have hr2 : x.2 % m < m := Nat.mod_lt _ hm
      by_cases hr1z : x.1 % m = 0
      · rw [hr1z] at hmod0 ⊢
        simp only [Nat.zero_add, Nat.mod_eq_of_lt hr2] at hmod0
        simp [hmod0]
      · have hsum_lt : x.1 % m + x.2 % m < 2 * m := by omega
        have hsum_eq : x.1 % m + x.2 % m = m := by
          by_contra hne
          have hlt_or_gt : x.1 % m + x.2 % m < m ∨ m < x.1 % m + x.2 % m := by omega
          rcases hlt_or_gt with hlt | hgt
          · rw [Nat.mod_eq_of_lt hlt] at hmod0
            omega
          · have hsub_lt : x.1 % m + x.2 % m - m < m := by omega
            have hmod_sub : (x.1 % m + x.2 % m) % m = x.1 % m + x.2 % m - m := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt]
            rw [hmod_sub] at hmod0
            omega
        have hlt : m - x.1 % m < m := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
    calc ((B.offDiag).filter (fun x => m ∣ x.1 + x.2)).card
        ≤ ((Finset.range m).biUnion (fun r =>
            (B.filter (fun b => b % m = r)) ×ˢ (B.filter (fun b => b % m = negMod r)))).card :=
          Finset.card_le_card hmap
      _ ≤ ∑ r ∈ Finset.range m,
            ((B.filter (fun b => b % m = r)) ×ˢ (B.filter (fun b => b % m = negMod r))).card :=
          Finset.card_biUnion_le
      _ = ∑ r ∈ Finset.range m, c r * c (negMod r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.card_product]
  have h_eq_sq : ∑ r ∈ Finset.range m, c r * c r =
      B.card + ((B.offDiag).filter (fun x => m ∣ absDiff x.1 x.2)).card := by
    have hprod_eq : (B ×ˢ B).filter (fun x => x.1 % m = x.2 % m) =
        (Finset.range m).biUnion (fun r =>
          (B.filter (fun b => b % m = r)) ×ˢ (B.filter (fun b => b % m = r))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        exact ⟨a % m, Nat.mod_lt _ hm, ⟨ha, rfl⟩, ⟨hb, hab.symm⟩⟩
      · rintro ⟨r, _, ⟨ha, hra⟩, ⟨hb, hrb⟩⟩
        exact ⟨⟨ha, hb⟩, hra.trans hrb.symm⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) (fun r =>
        (B.filter (fun b => b % m = r)) ×ˢ (B.filter (fun b => b % m = r))) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ hab1 hab2
      simp only [Finset.mem_product, Finset.mem_filter] at hab1 hab2
      exact hne (hab1.1.2.symm.trans hab2.1.2)
    have hsum_sq : ∑ r ∈ Finset.range m, c r * c r =
        ((B ×ˢ B).filter (fun x => x.1 % m = x.2 % m)).card := by
      rw [hprod_eq, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_product]
    have hpart : (B ×ˢ B).filter (fun x => x.1 % m = x.2 % m) =
        B.diag ∪ (B.offDiag).filter (fun x => m ∣ absDiff x.1 x.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_diag,
        Finset.mem_offDiag, ← mod_eq_iff_dvd_absDiff]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases h : a = b
        · left; exact ⟨ha, h⟩
        · right; exact ⟨⟨ha, hb, h⟩, hab⟩
      · rintro (⟨ha, rfl⟩ | ⟨⟨ha, hb, _⟩, hab⟩)
        · exact ⟨⟨ha, ha⟩, rfl⟩
        · exact ⟨⟨ha, hb⟩, hab⟩
    have hdisj_diag : Disjoint B.diag ((B.offDiag).filter (fun x => m ∣ absDiff x.1 x.2)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_diag, Finset.mem_filter, Finset.mem_offDiag] at h1 h2
      exact h2.1.2.2 h1.2
    rw [hsum_sq, hpart, Finset.card_union_of_disjoint hdisj_diag, Finset.diag_card]
  have hcs : (∑ r ∈ Finset.range m, (c r : ℝ) * (c (negMod r) : ℝ)) ^ 2 ≤
      (∑ r ∈ Finset.range m, (c r : ℝ) ^ 2) *
      (∑ r ∈ Finset.range m, (c (negMod r) : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun r => (c r : ℝ))
      (fun r => (c (negMod r) : ℝ))
  have hperm : ∑ r ∈ Finset.range m, (c (negMod r) : ℝ) ^ 2 =
      ∑ r ∈ Finset.range m, (c r : ℝ) ^ 2 := by
    refine Finset.sum_nbij' negMod negMod hneg_mem hneg_mem hneg_invol hneg_invol (fun _ _ => rfl)
  rw [hperm, ← sq] at hcs
  have hle_real : ∑ r ∈ Finset.range m, (c r : ℝ) * (c (negMod r) : ℝ) ≤
      ∑ r ∈ Finset.range m, (c r : ℝ) ^ 2 := by
    have hnn1 : 0 ≤ ∑ r ∈ Finset.range m, (c r : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ r ∈ Finset.range m, (c r : ℝ) * (c (negMod r) : ℝ) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  have hle_nat : ∑ r ∈ Finset.range m, c r * c (negMod r) ≤
      ∑ r ∈ Finset.range m, c r * c r := by
    have hle_real' : ((∑ r ∈ Finset.range m, c r * c (negMod r) : ℕ) : ℝ) ≤
        ((∑ r ∈ Finset.range m, c r * c r : ℕ) : ℝ) := by
      push_cast
      simpa only [sq] using hle_real
    exact_mod_cast hle_real'
  exact h_add_le.trans (hle_nat.trans h_eq_sq.le)

end Erdos126
