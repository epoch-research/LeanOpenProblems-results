import Submission.PrimeSumBound

/-!
# Scalar valuation layers and signed residues

The baseline is the common valuation, with the unavoidable extra factor of `2`
when the two `2`-adic valuations agree.  All residues below are residues of the
original natural numbers, with a Boolean sign; no normalization is involved.
-/

namespace ValuationLayers

/-- The common valuation, including the equal-valuation correction at `2`. -/
def baseline (p a b : ℕ) : ℕ :=
  min (padicValNat p a) (padicValNat p b) +
    if p = 2 ∧ padicValNat p a = padicValNat p b then 1 else 0

lemma baseline_symm (p a b : ℕ) : baseline p a b = baseline p b a := by
  simp only [baseline, min_comm, eq_comm]

lemma baseline_eq_of_valuation_eq {p a b : ℕ}
    (hv : padicValNat p a = padicValNat p b) :
    baseline p a b = padicValNat p a + if p = 2 then 1 else 0 := by
  simp [baseline, ← hv]

lemma baseline_eq_min_of_ne {p a b : ℕ}
    (hv : padicValNat p a ≠ padicValNat p b) :
    baseline p a b = min (padicValNat p a) (padicValNat p b) := by
  simp [baseline, hv]

/-- A common divisor divides the natural distance, including on the diagonal. -/
lemma dvd_dist {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ Nat.dist a b := by
  exact Nat.dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)

lemma dvd_left_of_dvd_dist {d a b : ℕ} (hb : d ∣ b) (hd : d ∣ Nat.dist a b) :
    d ∣ a := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hd
    exact (Nat.dvd_sub_iff_right h hb).mp hd
  · rw [Nat.dist_eq_sub_of_le_right h] at hd
    exact (Nat.dvd_sub_iff_left h hb).mp hd

private lemma pow_min_dvd_left (p a b : ℕ) :
    p ^ min (padicValNat p a) (padicValNat p b) ∣ a :=
  (Nat.pow_dvd_pow p (min_le_left _ _)).trans pow_padicValNat_dvd

private lemma pow_min_dvd_right (p a b : ℕ) :
    p ^ min (padicValNat p a) (padicValNat p b) ∣ b :=
  (Nat.pow_dvd_pow p (min_le_right _ _)).trans pow_padicValNat_dvd

private lemma two_dvd_units_add {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    2 ∣ a.divMaxPow 2 + b.divMaxPow 2 := by
  have hua := Nat.not_dvd_divMaxPow (p := 2) (by omega) ha
  have hub := Nat.not_dvd_divMaxPow (p := 2) (by omega) hb
  simp only [Nat.dvd_iff_mod_eq_zero] at hua hub ⊢
  omega

private lemma two_dvd_units_dist {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    2 ∣ Nat.dist (a.divMaxPow 2) (b.divMaxPow 2) := by
  have hua := Nat.not_dvd_divMaxPow (p := 2) (by omega) ha
  have hub := Nat.not_dvd_divMaxPow (p := 2) (by omega) hb
  simp only [Nat.dvd_iff_mod_eq_zero, Nat.dist] at hua hub ⊢
  omega

/-- The baseline power divides the sum. Primality is not needed for this
power-divisibility statement. -/
lemma pow_baseline_dvd_add {p a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    p ^ baseline p a b ∣ a + b := by
  by_cases h : p = 2 ∧ padicValNat p a = padicValNat p b
  · rcases h with ⟨rfl, hv⟩
    have heq : a + b = 2 ^ padicValNat 2 a * (a.divMaxPow 2 + b.divMaxPow 2) := by
      rw [Nat.mul_add, Nat.pow_padicValNat_mul_divMaxPow, hv,
        Nat.pow_padicValNat_mul_divMaxPow]
    rw [baseline_eq_of_valuation_eq hv, if_pos rfl, heq, pow_succ]
    exact Nat.mul_dvd_mul_left _ (two_dvd_units_add ha hb)
  · simp only [baseline, if_neg h, Nat.add_zero]
    exact Nat.dvd_add (pow_min_dvd_left p a b) (pow_min_dvd_right p a b)

/-- The baseline power divides the distance, even when the distance is zero. -/
lemma pow_baseline_dvd_dist {p a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    p ^ baseline p a b ∣ Nat.dist a b := by
  by_cases h : p = 2 ∧ padicValNat p a = padicValNat p b
  · rcases h with ⟨rfl, hv⟩
    have heq : Nat.dist a b =
        2 ^ padicValNat 2 a * Nat.dist (a.divMaxPow 2) (b.divMaxPow 2) := by
      rw [← Nat.dist_mul_left, Nat.pow_padicValNat_mul_divMaxPow, hv,
        Nat.pow_padicValNat_mul_divMaxPow]
    rw [baseline_eq_of_valuation_eq hv, if_pos rfl, heq, pow_succ]
    exact Nat.mul_dvd_mul_left _ (two_dvd_units_dist ha hb)
  · simp only [baseline, if_neg h, Nat.add_zero]
    exact dvd_dist (pow_min_dvd_left p a b) (pow_min_dvd_right p a b)

lemma baseline_le_valuation_add {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) : baseline p a b ≤ padicValNat p (a + b) := by
  exact (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (by omega)).mp
    (pow_baseline_dvd_add ha hb)

lemma baseline_le_valuation_dist {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    baseline p a b ≤ padicValNat p (Nat.dist a b) := by
  exact (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.dist_pos_of_ne hab).ne').mp
    (pow_baseline_dvd_dist ha hb)

/-- Unequal valuations give no cancellation in the sum. -/
lemma valuation_add_eq_min_of_ne {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hv : padicValNat p a ≠ padicValNat p b) :
    padicValNat p (a + b) = min (padicValNat p a) (padicValNat p b) := by
  apply le_antisymm
  · rcases lt_or_gt_of_ne hv with h | h
    · simpa only [min_eq_left h.le] using PrimeSumBound.valuation_add_le_of_lt hp ha hb h
    · simpa only [Nat.add_comm b a, min_eq_right h.le] using
        PrimeSumBound.valuation_add_le_of_lt hp hb ha h
  · simpa only [baseline_eq_min_of_ne hv] using baseline_le_valuation_add hp ha hb

lemma valuation_dist_le_of_lt {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hv : padicValNat p a < padicValNat p b) :
    padicValNat p (Nat.dist a b) ≤ padicValNat p a := by
  have hab : a ≠ b := by
    rintro rfl
    exact (lt_irrefl _ hv)
  by_contra h
  have hd : p ^ (padicValNat p a + 1) ∣ Nat.dist a b :=
    (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.dist_pos_of_ne hab).ne').mpr (by omega)
  have hpb : p ^ (padicValNat p a + 1) ∣ b :=
    (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hb).mpr (by omega)
  have hpa := dvd_left_of_dvd_dist hpb hd
  have := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one ha).mp hpa
  omega

/-- Unequal valuations give no cancellation in the distance. They already
imply `a ≠ b`, so a separate distinctness assumption is unnecessary. -/
lemma valuation_dist_eq_min_of_ne {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hv : padicValNat p a ≠ padicValNat p b) :
    padicValNat p (Nat.dist a b) = min (padicValNat p a) (padicValNat p b) := by
  have hab : a ≠ b := fun h => hv (congrArg (padicValNat p) h)
  apply le_antisymm
  · rcases lt_or_gt_of_ne hv with h | h
    · simpa only [min_eq_left h.le] using valuation_dist_le_of_lt hp ha hb h
    · simpa only [Nat.dist_comm b a, min_eq_right h.le] using
        valuation_dist_le_of_lt hp hb ha h
  · simpa only [baseline_eq_min_of_ne hv] using baseline_le_valuation_dist hp ha hb hab

/-- Equal prime-unit colors force the valuation of the sum to be exactly the
baseline, including the correction at `2`. -/
lemma valuation_add_eq_baseline_of_color_eq {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : PrimeSumBound.color p a = PrimeSumBound.color p b) :
    padicValNat p (a + b) = baseline p a b := by
  by_cases hv : padicValNat p a = padicValNat p b
  · apply le_antisymm _ (baseline_le_valuation_add hp ha hb)
    simpa [baseline, hv] using PrimeSumBound.valuation_add_le_of_color_eq hp ha hb hc
  · rw [valuation_add_eq_min_of_ne hp ha hb hv, baseline_eq_min_of_ne hv]

/-- The natural absolute value of a difference of casts is `Nat.dist`. -/
lemma natAbs_sub_natCast (a b : ℕ) :
    ((a : ℤ) - (b : ℤ)).natAbs = Nat.dist a b := by
  rcases le_total a b with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h, Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h, Nat.dist_eq_sub_of_le_right h]

/-- Congruence of natural casts is divisibility of their natural distance.
This includes zero moduli and equal inputs. -/
lemma natCast_modEq_iff_dvd_dist {m a b : ℕ} :
    Int.ModEq (m : ℤ) (a : ℤ) (b : ℤ) ↔ m ∣ Nat.dist a b := by
  rw [Int.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast,
    natAbs_sub_natCast, Nat.dist_comm]

/-- Give the original natural number a Boolean sign (`true` means positive). -/
def signedNat (s : Bool) (n : ℕ) : ℤ := if s then n else -(n : ℤ)

@[simp] lemma signedNat_true (n : ℕ) : signedNat true n = (n : ℤ) := rfl

@[simp] lemma signedNat_false (n : ℕ) : signedNat false n = -(n : ℤ) := rfl

/-- With the same sign, congruence tests the difference. No primality or
positivity assumptions are needed. -/
lemma signedNat_modEq_iff_dvd_dist (s : Bool) (m a b : ℕ) :
    Int.ModEq (m : ℤ) (signedNat s a) (signedNat s b) ↔ m ∣ Nat.dist a b := by
  cases s <;> simp only [signedNat, Bool.false_eq_true, ↓reduceIte,
    Int.neg_modEq_neg, natCast_modEq_iff_dvd_dist]

lemma signedNat_modEq_iff_dvd_dist_of_eq {s t : Bool} {m a b : ℕ} (h : s = t) :
    Int.ModEq (m : ℤ) (signedNat s a) (signedNat t b) ↔ m ∣ Nat.dist a b := by
  subst t
  exact signedNat_modEq_iff_dvd_dist s m a b

/-- With opposite signs, congruence tests the sum. No primality or
positivity assumptions are needed. -/
lemma signedNat_modEq_iff_dvd_add_of_ne {s t : Bool} (h : s ≠ t) (m a b : ℕ) :
    Int.ModEq (m : ℤ) (signedNat s a) (signedNat t b) ↔ m ∣ a + b := by
  cases s <;> cases t <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false,
    not_false_eq_true, ne_eq, not_true_eq_false]
  · simp only [signedNat, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add,
      Int.modEq_iff_dvd, ← Nat.cast_add, Int.natCast_dvd_natCast, Nat.add_comm]
  · simp only [Int.modEq_iff_dvd, signedNat, Bool.false_eq_true, ↓reduceIte,
      sub_eq_add_neg, ← neg_add, Int.dvd_neg, ← Nat.cast_add,
      Int.natCast_dvd_natCast, Nat.add_comm]

lemma signedNat_emod_eq_iff_dvd_dist_of_eq {s t : Bool} {m a b : ℕ} (h : s = t) :
    signedNat s a % (m : ℤ) = signedNat t b % (m : ℤ) ↔ m ∣ Nat.dist a b :=
  signedNat_modEq_iff_dvd_dist_of_eq h

lemma signedNat_emod_eq_iff_dvd_add_of_ne {s t : Bool} {m a b : ℕ} (h : s ≠ t) :
    signedNat s a % (m : ℤ) = signedNat t b % (m : ℤ) ↔ m ∣ a + b :=
  signedNat_modEq_iff_dvd_add_of_ne h m a b

/-- The signed prime-power residue of the original input. -/
def signedResidue (p k a : ℕ) : ℤ :=
  signedNat (PrimeSumBound.color p a) a % (p : ℤ) ^ k

/-- Equal colors turn equality of signed residues into divisibility of the
distance. Primality, positivity, and distinctness are not needed here. -/
lemma signedResidue_eq_iff_dvd_dist_of_color_eq {p k a b : ℕ}
    (hc : PrimeSumBound.color p a = PrimeSumBound.color p b) :
    signedResidue p k a = signedResidue p k b ↔ p ^ k ∣ Nat.dist a b := by
  simpa only [signedResidue, Nat.cast_pow] using
    (signedNat_emod_eq_iff_dvd_dist_of_eq (m := p ^ k) (a := a) (b := b) hc)

/-- Different colors turn equality of signed residues into divisibility of
the sum. Primality and positivity are not needed here. -/
lemma signedResidue_eq_iff_dvd_add_of_color_ne {p k a b : ℕ}
    (hc : PrimeSumBound.color p a ≠ PrimeSumBound.color p b) :
    signedResidue p k a = signedResidue p k b ↔ p ^ k ∣ a + b := by
  simpa only [signedResidue, Nat.cast_pow] using
    (signedNat_emod_eq_iff_dvd_add_of_ne (m := p ^ k) (a := a) (b := b) hc)

/-- At distinct inputs of the same color, the signed-residue levels are
exactly the levels up to the valuation of the distance. -/
lemma signedResidue_eq_iff_le_valuation_dist {p k a b : ℕ} (hp : p.Prime)
    (hab : a ≠ b) (hc : PrimeSumBound.color p a = PrimeSumBound.color p b) :
    signedResidue p k a = signedResidue p k b ↔ k ≤ padicValNat p (Nat.dist a b) := by
  rw [signedResidue_eq_iff_dvd_dist_of_color_eq hc,
    Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.dist_pos_of_ne hab).ne']

/-- At inputs of different colors, the signed-residue levels are exactly the
levels up to the valuation of the sum. Different colors ensure a nonzero sum. -/
lemma signedResidue_eq_iff_le_valuation_add {p k a b : ℕ} (hp : p.Prime)
    (hc : PrimeSumBound.color p a ≠ PrimeSumBound.color p b) :
    signedResidue p k a = signedResidue p k b ↔ k ≤ padicValNat p (a + b) := by
  have hab : a ≠ b := fun h => hc (congrArg (PrimeSumBound.color p) h)
  rw [signedResidue_eq_iff_dvd_add_of_color_ne hc,
    Nat.pow_dvd_iff_le_padicValNat hp.ne_one (by omega)]

/-- Congruence levels of the original signed inputs are nested. -/
lemma signedResidue_eq_of_le {p k l a b : ℕ} (hkl : k ≤ l)
    (h : signedResidue p l a = signedResidue p l b) :
    signedResidue p k a = signedResidue p k b := by
  change Int.ModEq ((p : ℤ) ^ l) (signedNat (PrimeSumBound.color p a) a)
    (signedNat (PrimeSumBound.color p b) b) at h
  exact h.of_dvd (pow_dvd_pow (p : ℤ) hkl)

/-- Exact truncated interval count, valid for every cutoff. Taking `q = e + δ`
gives the valuation-layer count with a baseline correction. -/
lemma sum_layers_eq_nat (D q v : ℕ) :
    (∑ k : Fin (D + 1), if q < k.val ∧ k.val ≤ v then (1 : ℝ) else 0) =
      ((min v D - q : ℕ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if q < k ∧ k ≤ v then (1 : ℝ) else 0)]
  have hf : (Finset.range (D + 1)).filter (fun k => q < k ∧ k ≤ v) =
      Finset.Ioc q (min v D) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, le_min_iff]
    omega
  rw [← Finset.sum_filter, hf]
  simp

/-- If the cutoff includes the upper endpoint, the count is the real-valued
difference of endpoints. Instantiate `q` with `e + δ` for corrected layers. -/
lemma sum_layers_eq_sub {D q v : ℕ} (hq : q ≤ v) (hv : v ≤ D) :
    (∑ k : Fin (D + 1), if q < k.val ∧ k.val ≤ v then (1 : ℝ) else 0) =
      (v : ℝ) - (q : ℝ) := by
  rw [sum_layers_eq_nat, min_eq_left hv, Nat.cast_sub hq]

/-- The interval count is at most the difference of endpoints, with no
restriction on the cutoff `D`. -/
lemma sum_layers_le_sub (D : ℕ) {q v : ℕ} (hq : q ≤ v) :
    (∑ k : Fin (D + 1), if q < k.val ∧ k.val ≤ v then (1 : ℝ) else 0) ≤
      (v : ℝ) - (q : ℝ) := by
  rw [sum_layers_eq_nat, ← Nat.cast_sub hq]
  exact_mod_cast Nat.sub_le_sub_right (min_le_left v D) q

end ValuationLayers
