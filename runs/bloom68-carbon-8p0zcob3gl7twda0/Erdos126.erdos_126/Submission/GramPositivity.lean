import FormalConjecturesUtil
import Submission.SUnits

/-!
# Orbit-Free `ZMod` Character Identity and Gram Positivity Inequality

Proves the exact residue-pair identity over `ZMod m` (valid uniformly for all `m ≥ 1`,
including powers of `2`) and deduces the master Gram positivity inequality over any finite
set of primes `S'`.
-/

namespace Erdos126

/-- Absolute difference `|x - y|` on `ℕ`. -/
def distNat (x y : ℕ) : ℕ :=
  max x y - min x y

lemma distNat_comm (x y : ℕ) : distNat x y = distNat y x := by
  simp [distNat, max_comm, min_comm]

lemma distNat_pos_of_ne {x y : ℕ} (h : x ≠ y) : 0 < distNat x y := by
  unfold distNat
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt)]
    omega
  · rw [max_eq_left (le_of_lt hgt), min_eq_right (le_of_lt hgt)]
    omega

lemma distNat_lt_add {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : distNat x y < x + y := by
  unfold distNat
  rcases le_total x y with hle | hge
  · rw [max_eq_right hle, min_eq_left hle]
    omega
  · rw [max_eq_left hge, min_eq_right hge]
    omega

lemma zmod_eq_iff_dvd_distNat (m x y : ℕ) :
    ((x : ZMod m) = (y : ZMod m)) ↔ m ∣ distNat x y := by
  unfold distNat
  rcases le_total x y with hle | hge
  · rw [max_eq_right hle, min_eq_left hle]
    have hy : y = x + (y - x) := (Nat.add_sub_of_le hle).symm
    constructor
    · intro hxy
      have hcast : (y : ZMod m) = (x : ZMod m) + ((y - x : ℕ) : ZMod m) := by
        conv_lhs => rw [hy]
        push_cast
        rfl
      have hzero : ((y - x : ℕ) : ZMod m) = 0 := by
        rw [← hxy] at hcast
        simpa using hcast.symm
      exact (ZMod.natCast_eq_zero_iff (y - x) m).mp hzero
    · intro hdvd
      have hzero : ((y - x : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff (y - x) m).mpr hdvd
      conv_rhs => rw [hy]
      push_cast
      rw [hzero, add_zero]
  · rw [max_eq_left hge, min_eq_right hge]
    have hx : x = y + (x - y) := (Nat.add_sub_of_le hge).symm
    constructor
    · intro hxy
      have hcast : (x : ZMod m) = (y : ZMod m) + ((x - y : ℕ) : ZMod m) := by
        conv_lhs => rw [hx]
        push_cast
        rfl
      have hzero : ((x - y : ℕ) : ZMod m) = 0 := by
        rw [hxy] at hcast
        simpa using hcast.symm
      exact (ZMod.natCast_eq_zero_iff (x - y) m).mp hzero
    · intro hdvd
      have hzero : ((x - y : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff (x - y) m).mpr hdvd
      conv_lhs => rw [hx]
      push_cast
      rw [hzero, add_zero]

/-- Antisymmetric residue indicator on `ZMod m`; vanishes automatically when `r = -r`. -/
def psiMod (m : ℕ) [DecidableEq (ZMod m)] (r : ZMod m) (x : ℕ) : ℝ :=
  (if (x : ZMod m) = r then 1 else 0) - (if (x : ZMod m) = -r then 1 else 0)

lemma sum_psiMod_mul (m : ℕ) [NeZero m] [DecidableEq (ZMod m)] (x y : ℕ) :
    (∑ r : ZMod m, psiMod m r x * psiMod m r y) =
      2 * ((if (x : ZMod m) = (y : ZMod m) then (1 : ℝ) else 0) -
           (if (((x + y : ℕ) : ZMod m) = 0) then (1 : ℝ) else 0)) := by
  have expand : ∀ r : ZMod m, psiMod m r x * psiMod m r y =
      (if r = (x : ZMod m) then (if (y : ZMod m) = r then (1 : ℝ) else 0) else 0) -
      (if r = (x : ZMod m) then (if (y : ZMod m) = -r then (1 : ℝ) else 0) else 0) -
      (if r = (y : ZMod m) then (if (x : ZMod m) = -r then (1 : ℝ) else 0) else 0) +
      (if r = -(x : ZMod m) then (if (y : ZMod m) = -r then (1 : ℝ) else 0) else 0) := by
    intro r
    unfold psiMod
    have h1 : (if (x : ZMod m) = r then (1 : ℝ) else 0) * (if (y : ZMod m) = r then 1 else 0) =
        if r = (x : ZMod m) then (if (y : ZMod m) = r then 1 else 0) else 0 := by
      by_cases hx : r = (x : ZMod m)
      · subst hx; simp
      · have hx' : (x : ZMod m) ≠ r := Ne.symm hx
        simp [hx, hx']
    have h2 : (if (x : ZMod m) = r then (1 : ℝ) else 0) * (if (y : ZMod m) = -r then 1 else 0) =
        if r = (x : ZMod m) then (if (y : ZMod m) = -r then 1 else 0) else 0 := by
      by_cases hx : r = (x : ZMod m)
      · subst hx; simp
      · have hx' : (x : ZMod m) ≠ r := Ne.symm hx
        simp [hx, hx']
    have h3 : (if (x : ZMod m) = -r then (1 : ℝ) else 0) * (if (y : ZMod m) = r then 1 else 0) =
        if r = (y : ZMod m) then (if (x : ZMod m) = -r then 1 else 0) else 0 := by
      by_cases hy : r = (y : ZMod m)
      · subst hy; simp
      · have hy' : (y : ZMod m) ≠ r := Ne.symm hy
        simp [hy, hy']
    have h4 : (if (x : ZMod m) = -r then (1 : ℝ) else 0) * (if (y : ZMod m) = -r then 1 else 0) =
        if r = -(x : ZMod m) then (if (y : ZMod m) = -r then 1 else 0) else 0 := by
      by_cases hx : r = -(x : ZMod m)
      · subst hx; simp
      · have hx' : (x : ZMod m) ≠ -r := fun h => hx (by rw [h, neg_neg])
        simp [hx, hx']
    calc
      ((if (x : ZMod m) = r then (1 : ℝ) else 0) - (if (x : ZMod m) = -r then 1 else 0)) *
        ((if (y : ZMod m) = r then (1 : ℝ) else 0) - (if (y : ZMod m) = -r then 1 else 0))
        = (if (x : ZMod m) = r then (1 : ℝ) else 0) * (if (y : ZMod m) = r then 1 else 0) -
          (if (x : ZMod m) = r then (1 : ℝ) else 0) * (if (y : ZMod m) = -r then 1 else 0) -
          (if (x : ZMod m) = -r then (1 : ℝ) else 0) * (if (y : ZMod m) = r then 1 else 0) +
          (if (x : ZMod m) = -r then (1 : ℝ) else 0) * (if (y : ZMod m) = -r then 1 else 0) := by
            ring
      _ = _ := by rw [h1, h2, h3, h4]
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ite_true, neg_neg]
  have h1 : ((y : ZMod m) = (x : ZMod m)) ↔ ((x : ZMod m) = (y : ZMod m)) := eq_comm
  have h2 : ((y : ZMod m) = -(x : ZMod m)) ↔ (((x + y : ℕ) : ZMod m) = 0) := by
    rw [Nat.cast_add, add_comm, ← eq_neg_iff_add_eq_zero]
  have h3 : ((x : ZMod m) = -(y : ZMod m)) ↔ (((x + y : ℕ) : ZMod m) = 0) := by
    rw [Nat.cast_add, ← eq_neg_iff_add_eq_zero]
  simp_rw [h1, h2, h3]
  ring

lemma sum_offDiag_mod_ineq (m : ℕ) [NeZero m] (B : Finset ℕ) :
    0 ≤ (B.card : ℝ) + ∑ p ∈ B.offDiag,
      ((if m ∣ distNat p.1 p.2 then (1 : ℝ) else 0) -
       (if m ∣ (p.1 + p.2) then (1 : ℝ) else 0)) := by
  classical
  have hsq : 0 ≤ (1 / 2 : ℝ) * ∑ r ∈ (Finset.univ : Finset (ZMod m)),
      (∑ x ∈ B, psiMod m r x) ^ 2 := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hexp : (1 / 2 : ℝ) * (∑ r ∈ (Finset.univ : Finset (ZMod m)),
      (∑ x ∈ B, psiMod m r x) ^ 2) =
      ∑ x ∈ B, ∑ y ∈ B,
        ((if (x : ZMod m) = (y : ZMod m) then (1 : ℝ) else 0) -
         (if (((x + y : ℕ) : ZMod m) = 0) then (1 : ℝ) else 0)) := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod m))) (t := B)]
    simp_rw [sum_psiMod_mul, ← Finset.mul_sum]
    ring
  rw [hexp, ← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag B), Finset.sum_diag] at hsq
  have hdiag : (∑ x ∈ B,
      ((if (x : ZMod m) = (x : ZMod m) then (1 : ℝ) else 0) -
       (if (((x + x : ℕ) : ZMod m) = 0) then (1 : ℝ) else 0))) ≤ (B.card : ℝ) := by
    calc
      (∑ x ∈ B,
        ((if (x : ZMod m) = (x : ZMod m) then (1 : ℝ) else 0) -
         (if (((x + x : ℕ) : ZMod m) = 0) then (1 : ℝ) else 0)))
        ≤ ∑ _x ∈ B, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          split_ifs <;> norm_num
      _ = (B.card : ℝ) := by simp
  have hoff : (∑ p ∈ B.offDiag,
      ((if (p.1 : ZMod m) = (p.2 : ZMod m) then (1 : ℝ) else 0) -
       (if (((p.1 + p.2 : ℕ) : ZMod m) = 0) then (1 : ℝ) else 0))) =
      ∑ p ∈ B.offDiag,
        ((if m ∣ distNat p.1 p.2 then (1 : ℝ) else 0) -
         (if m ∣ (p.1 + p.2) then (1 : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro p _
    simp_rw [zmod_eq_iff_dvd_distNat, ZMod.natCast_eq_zero_iff]
  linarith

lemma sum_Icc_dvd_eq_padicValNat {q n M : ℕ} (hq : Nat.Prime q) (hn : 0 < n) (hnM : n ≤ M) :
    (∑ e ∈ Finset.Icc 1 (Nat.log q M), (if q ^ e ∣ n then (1 : ℝ) else 0)) =
      (padicValNat q n : ℝ) := by
  classical
  have hlt : q ^ padicValNat q n < q ^ (Nat.log q M + 1) := by
    have hdvd : q ^ padicValNat q n ≤ n := Nat.le_of_dvd hn pow_padicValNat_dvd
    have hsucc : M < q ^ (Nat.log q M + 1) := Nat.lt_pow_succ_log_self hq.one_lt M
    omega
  have hv_le : padicValNat q n ≤ Nat.log q M := by
    have := (Nat.pow_lt_pow_iff_right hq.one_lt).mp hlt
    omega
  have hfilter : (Finset.Icc 1 (Nat.log q M)).filter (fun e => q ^ e ∣ n) =
      Finset.Icc 1 (padicValNat q n) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc, padicValNat_dvd_iff_le hq hn.ne']
    omega
  rw [← Finset.sum_filter, hfilter]
  simp [Nat.card_Icc]

lemma natLog_mul_log_le {q M : ℕ} (hq : Nat.Prime q) (hM : 0 < M) :
    (Nat.log q M : ℝ) * Real.log (q : ℝ) ≤ Real.log (M : ℝ) := by
  have hpow : q ^ Nat.log q M ≤ M := Nat.pow_log_le_self q hM.ne'
  have hlog : Real.log ((q ^ Nat.log q M : ℕ) : ℝ) ≤ Real.log (M : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast pow_pos hq.pos _
    · exact_mod_cast hpow
  simpa [Nat.cast_pow, Real.log_pow] using hlog

/-- Master Gram Positivity Inequality over any finite prime set `S'`. -/
theorem gram_positivity_bound {S' B : Finset ℕ} (hS' : IsPrimeSet S')
    (hpos : ∀ x ∈ B, 0 < x) {M : ℕ} (hM : 0 < M)
    (hsum_le : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ≤ M) :
    0 ≤ (B.card : ℝ) * (S'.card : ℝ) * Real.log (M : ℝ) +
      ∑ p ∈ B.offDiag, (uS S' (distNat p.1 p.2) - uS S' (p.1 + p.2)) := by
  classical
  have hprime_term : ∀ q ∈ S',
      0 ≤ (B.card : ℝ) * Real.log (M : ℝ) +
        ∑ p ∈ B.offDiag,
          ((padicValNat q (distNat p.1 p.2) : ℝ) * Real.log (q : ℝ) -
           (padicValNat q (p.1 + p.2) : ℝ) * Real.log (q : ℝ)) := by
    intro q hq
    have hqPrime : Nat.Prime q := hS' q hq
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    set E := Nat.log q M
    have hsumE : 0 ≤ ∑ e ∈ Finset.Icc 1 E,
        ((B.card : ℝ) + ∑ p ∈ B.offDiag,
          ((if q ^ e ∣ distNat p.1 p.2 then (1 : ℝ) else 0) -
           (if q ^ e ∣ (p.1 + p.2) then (1 : ℝ) else 0))) := by
      apply Finset.sum_nonneg
      intro e _
      have : NeZero (q ^ e) := ⟨(pow_pos hqPrime.pos e).ne'⟩
      exact sum_offDiag_mod_ineq (q ^ e) B
    rw [Finset.sum_add_distrib] at hsumE
    have hcardE : (∑ _e ∈ Finset.Icc 1 E, (B.card : ℝ)) = (E : ℝ) * (B.card : ℝ) := by
      simp [Nat.card_Icc, mul_comm]
    have hoffE : (∑ e ∈ Finset.Icc 1 E, ∑ p ∈ B.offDiag,
        ((if q ^ e ∣ distNat p.1 p.2 then (1 : ℝ) else 0) -
         (if q ^ e ∣ (p.1 + p.2) then (1 : ℝ) else 0))) =
        ∑ p ∈ B.offDiag,
          ((padicValNat q (distNat p.1 p.2) : ℝ) - (padicValNat q (p.1 + p.2) : ℝ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rcases Finset.mem_offDiag.mp hp with ⟨hx, hy, hne⟩
      have hd_pos : 0 < distNat p.1 p.2 := distNat_pos_of_ne hne
      have hs_le : p.1 + p.2 ≤ M := hsum_le p.1 hx p.2 hy hne
      have hd_le : distNat p.1 p.2 ≤ M :=
        le_of_lt (lt_of_lt_of_le (distNat_lt_add (hpos p.1 hx) (hpos p.2 hy)) hs_le)
      have hs_pos : 0 < p.1 + p.2 := Nat.add_pos_left (hpos p.1 hx) p.2
      rw [Finset.sum_sub_distrib,
        sum_Icc_dvd_eq_padicValNat hqPrime hd_pos hd_le,
        sum_Icc_dvd_eq_padicValNat hqPrime hs_pos hs_le]
    rw [hcardE, hoffE] at hsumE
    have hmul : 0 ≤ ((E : ℝ) * (B.card : ℝ) + ∑ p ∈ B.offDiag,
        ((padicValNat q (distNat p.1 p.2) : ℝ) - (padicValNat q (p.1 + p.2) : ℝ))) *
        Real.log (q : ℝ) := mul_nonneg hsumE hlogq
    have hEbound : (E : ℝ) * (B.card : ℝ) * Real.log (q : ℝ) ≤
        (B.card : ℝ) * Real.log (M : ℝ) := by
      calc
        (E : ℝ) * (B.card : ℝ) * Real.log (q : ℝ) =
            (B.card : ℝ) * ((E : ℝ) * Real.log (q : ℝ)) := by ring
        _ ≤ (B.card : ℝ) * Real.log (M : ℝ) :=
            mul_le_mul_of_nonneg_left (natLog_mul_log_le hqPrime hM) (Nat.cast_nonneg _)
    have hdist : (∑ p ∈ B.offDiag,
        ((padicValNat q (distNat p.1 p.2) : ℝ) - (padicValNat q (p.1 + p.2) : ℝ))) *
        Real.log (q : ℝ) =
        ∑ p ∈ B.offDiag,
          ((padicValNat q (distNat p.1 p.2) : ℝ) * Real.log (q : ℝ) -
           (padicValNat q (p.1 + p.2) : ℝ) * Real.log (q : ℝ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    linarith
  have htotal : 0 ≤ ∑ q ∈ S',
      ((B.card : ℝ) * Real.log (M : ℝ) +
        ∑ p ∈ B.offDiag,
          ((padicValNat q (distNat p.1 p.2) : ℝ) * Real.log (q : ℝ) -
           (padicValNat q (p.1 + p.2) : ℝ) * Real.log (q : ℝ))) :=
    Finset.sum_nonneg hprime_term
  rw [Finset.sum_add_distrib] at htotal
  have hfirst : (∑ _q ∈ S', (B.card : ℝ) * Real.log (M : ℝ)) =
      (B.card : ℝ) * (S'.card : ℝ) * Real.log (M : ℝ) := by
    simp [mul_assoc, mul_comm]
  have hsecond : (∑ q ∈ S', ∑ p ∈ B.offDiag,
      ((padicValNat q (distNat p.1 p.2) : ℝ) * Real.log (q : ℝ) -
       (padicValNat q (p.1 + p.2) : ℝ) * Real.log (q : ℝ))) =
      ∑ p ∈ B.offDiag, (uS S' (distNat p.1 p.2) - uS S' (p.1 + p.2)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_sub_distrib]
    rfl
  linarith

end Erdos126
