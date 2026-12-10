import Submission.LocalDefs

/-!
# Elementary local prime-valuation identities

The sum/difference valuation contrast is a symmetric ultrametric similarity on
positive, distinct natural numbers.  Its sign is determined by `Elementary.primeBit`.
All valuations below are natural-number factorizations; nonzero hypotheses are
kept explicit wherever divisibility is converted into a valuation bound.
-/

namespace Erdos126.Arithmetic

/-- Divisibility of an absolute difference is congruence, without an order assumption. -/
lemma dvd_dist_iff_modEq {d a b : ℕ} :
    d ∣ Nat.dist a b ↔ Nat.ModEq d a b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h]
    exact Nat.ModEq.comm

lemma dvd_dist_of_dvd {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ Nat.dist a b :=
  dvd_dist_iff_modEq.mpr (ha.modEq_zero_nat.trans hb.zero_modEq_nat)

lemma factorization_le_of_not_pow_dvd {p n k : ℕ} (hp : p.Prime)
    (hn : n ≠ 0) (h : ¬p ^ (k + 1) ∣ n) : n.factorization p ≤ k := by
  by_contra hle
  exact h ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))

lemma factorization_min_le_add {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    min (a.factorization p) (b.factorization p) ≤ (a + b).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (by omega : a + b ≠ 0)).mp
  exact Nat.dvd_add
    ((hp.pow_dvd_iff_le_factorization ha).mpr (min_le_left _ _))
    ((hp.pow_dvd_iff_le_factorization hb).mpr (min_le_right _ _))

lemma factorization_min_le_dist {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    min (a.factorization p) (b.factorization p) ≤ (Nat.dist a b).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hab).ne').mp
  exact dvd_dist_of_dvd
    ((hp.pow_dvd_iff_le_factorization ha).mpr (min_le_left _ _))
    ((hp.pow_dvd_iff_le_factorization hb).mpr (min_le_right _ _))

/-- With different input valuations, a sum has exactly the smaller valuation. -/
lemma factorization_add_eq_min_of_ne {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hval : a.factorization p ≠ b.factorization p) :
    (a + b).factorization p = min (a.factorization p) (b.factorization p) := by
  apply le_antisymm _ (factorization_min_le_add hp ha hb)
  rcases lt_or_gt_of_ne hval with h | h
  · rw [min_eq_left h.le]
    exact Elementary.factorization_add_le_of_lt hp ha hb h
  · rw [min_eq_right h.le, Nat.add_comm]
    exact Elementary.factorization_add_le_of_lt hp hb ha h

lemma factorization_dist_le_of_lt {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hval : a.factorization p < b.factorization p) :
    (Nat.dist a b).factorization p ≤ a.factorization p := by
  have hab : a ≠ b := by rintro rfl; exact (lt_irrefl _ hval)
  apply factorization_le_of_not_pow_dvd hp (Nat.dist_pos_of_ne hab).ne'
  intro hd
  have hpb : p ^ (a.factorization p + 1) ∣ b :=
    (hp.pow_dvd_iff_le_factorization hb).mpr (by omega)
  have hpa : p ^ (a.factorization p + 1) ∣ a :=
    Nat.modEq_zero_iff_dvd.mp ((dvd_dist_iff_modEq.mp hd).trans hpb.modEq_zero_nat)
  exact Nat.pow_succ_factorization_not_dvd ha hp hpa

/-- With different input valuations, the absolute difference has the smaller valuation. -/
lemma factorization_dist_eq_min_of_ne {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hval : a.factorization p ≠ b.factorization p) :
    (Nat.dist a b).factorization p = min (a.factorization p) (b.factorization p) := by
  have hab : a ≠ b := by rintro rfl; exact hval rfl
  apply le_antisymm _ (factorization_min_le_dist hp ha hb hab)
  rcases lt_or_gt_of_ne hval with h | h
  · rw [min_eq_left h.le]
    exact factorization_dist_le_of_lt hp ha hb h
  · rw [min_eq_right h.le, Nat.dist_comm]
    exact factorization_dist_le_of_lt hp hb ha h

lemma factorization_two (p : ℕ) : (2 : ℕ).factorization p = if p = 2 then 1 else 0 := by
  simp [Nat.prime_two.factorization, Finsupp.single_apply, eq_comm]

lemma ordCompl_ne_of_factorization_eq {p a b : ℕ} (hab : a ≠ b)
    (hval : a.factorization p = b.factorization p) :
    a / p ^ a.factorization p ≠ b / p ^ b.factorization p := by
  intro h
  apply hab
  calc
    a = p ^ a.factorization p * (a / p ^ a.factorization p) :=
      (Nat.ordProj_mul_ordCompl_eq_self a p).symm
    _ = p ^ b.factorization p * (b / p ^ b.factorization p) := by rw [h, hval]
    _ = b := Nat.ordProj_mul_ordCompl_eq_self b p

/-- Remove a common prime power from the sum and the absolute difference. -/
lemma factorization_add_dist_of_eq {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (_hb : b ≠ 0) (hab : a ≠ b)
    (hval : a.factorization p = b.factorization p) :
    let u := a / p ^ a.factorization p
    let v := b / p ^ b.factorization p
    (a + b).factorization p = a.factorization p + (u + v).factorization p ∧
      (Nat.dist a b).factorization p =
        a.factorization p + (Nat.dist u v).factorization p := by
  let u := a / p ^ a.factorization p
  let v := b / p ^ b.factorization p
  have hau : p ^ a.factorization p * u = a := Nat.ordProj_mul_ordCompl_eq_self a p
  have hbv : p ^ a.factorization p * v = b := by
    rw [hval]
    exact Nat.ordProj_mul_ordCompl_eq_self b p
  have hu : 0 < u := Nat.ordCompl_pos p ha
  have huv : u ≠ v := ordCompl_ne_of_factorization_eq hab hval
  have hs : a + b = p ^ a.factorization p * (u + v) := by
    rw [mul_add, hau, hbv]
  have hd : Nat.dist a b = p ^ a.factorization p * Nat.dist u v := by
    rw [← Nat.dist_mul_left, hau, hbv]
  change (a + b).factorization p = a.factorization p + (u + v).factorization p ∧
    (Nat.dist a b).factorization p = a.factorization p + (Nat.dist u v).factorization p
  have hs0 : u + v ≠ 0 := (add_pos_of_pos_of_nonneg hu (Nat.zero_le v)).ne'
  rw [hs, hd, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hs0,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.dist_pos_of_ne huv).ne',
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self hp]
  exact ⟨rfl, rfl⟩

/-- For prime-free units, the minimum sum/difference valuation is `1` at `2`
and `0` at every odd prime. -/
lemma factorization_add_dist_min_units {p u v : ℕ} (hp : p.Prime)
    (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) (hpu : ¬p ∣ u) (hpv : ¬p ∣ v) :
    min ((u + v).factorization p) ((Nat.dist u v).factorization p) =
      if p = 2 then 1 else 0 := by
  by_cases htwo : p = 2
  · subst p
    rw [if_pos rfl]
    have hu2 : u % 2 = 1 := by
      simp only [Nat.dvd_iff_mod_eq_zero] at hpu
      omega
    have hv2 : v % 2 = 1 := by
      simp only [Nat.dvd_iff_mod_eq_zero] at hpv
      omega
    have hs2 : 2 ∣ u + v := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hu2, hv2]
    have hd2 : 2 ∣ Nat.dist u v := dvd_dist_iff_modEq.mpr (by
      change u % 2 = v % 2
      rw [hu2, hv2])
    have hslo : 1 ≤ (u + v).factorization 2 :=
      (hp.dvd_iff_one_le_factorization (by omega)).mp hs2
    have hdlo : 1 ≤ (Nat.dist u v).factorization 2 :=
      (hp.dvd_iff_one_le_factorization (Nat.dist_pos_of_ne huv).ne').mp hd2
    apply le_antisymm _ (le_min hslo hdlo)
    by_cases hmod : u % 4 = v % 4
    · have hs4 : ¬4 ∣ u + v := Elementary.not_four_dvd_add_of_same_odd_bit hpu hpv
        (by rw [hmod])
      have hsle : (u + v).factorization 2 ≤ 1 :=
        factorization_le_of_not_pow_dvd hp (by omega) (by simpa using hs4)
      exact (min_le_left _ _).trans hsle
    · have hd4 : ¬4 ∣ Nat.dist u v := fun hd => hmod (dvd_dist_iff_modEq.mp hd)
      have hdle : (Nat.dist u v).factorization 2 ≤ 1 :=
        factorization_le_of_not_pow_dvd hp (Nat.dist_pos_of_ne huv).ne'
          (by simpa using hd4)
      exact (min_le_right _ _).trans hdle
  · rw [if_neg htwo]
    by_cases hmod : u % p = v % p
    · have hs : ¬p ∣ u + v := Elementary.not_dvd_add_of_same_half hp.pos
        (hp.eq_two_or_odd.resolve_left htwo) hpu hpv (by rw [hmod])
      rw [Nat.factorization_eq_zero_of_not_dvd hs, Nat.zero_min]
    · have hd : ¬p ∣ Nat.dist u v := fun hd => hmod (dvd_dist_iff_modEq.mp hd)
      rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.min_zero]

/-- The exact common part of the sum and difference valuations, including
 the extra factor of two when the input valuations agree. -/
theorem factorization_add_dist_min {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    min ((a + b).factorization p) ((Nat.dist a b).factorization p) =
      min (a.factorization p) (b.factorization p) +
        if p = 2 ∧ a.factorization p = b.factorization p then 1 else 0 := by
  by_cases hval : a.factorization p = b.factorization p
  · obtain ⟨hs, hd⟩ := factorization_add_dist_of_eq hp ha.ne' hb.ne' hab hval
    rw [hs, hd, min_add_add_left]
    rw [factorization_add_dist_min_units hp (Nat.ordCompl_pos p ha.ne')
      (Nat.ordCompl_pos p hb.ne') (ordCompl_ne_of_factorization_eq hab hval)
      (Nat.not_dvd_ordCompl hp ha.ne') (Nat.not_dvd_ordCompl hp hb.ne')]
    simp [hval]
  · rw [factorization_add_eq_min_of_ne hp ha.ne' hb.ne' hval,
      factorization_dist_eq_min_of_ne hp ha.ne' hb.ne' hval]
    simp [hval]

/-- Different bits bound cancellation in the difference, just as equal bits
bound cancellation in the sum. -/
lemma factorization_dist_le_of_eq_ne_bits {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hval : a.factorization p = b.factorization p)
    (hbit : Elementary.primeBit p a ≠ Elementary.primeBit p b) :
    (Nat.dist a b).factorization p ≤ a.factorization p + (2 : ℕ).factorization p := by
  let u := a / p ^ a.factorization p
  let v := b / p ^ b.factorization p
  have huv : u ≠ v := ordCompl_ne_of_factorization_eq hab hval
  have hd := (factorization_add_dist_of_eq hp ha hb hab hval).2
  change (Nat.dist a b).factorization p =
    a.factorization p + (Nat.dist u v).factorization p at hd
  rw [hd]
  apply Nat.add_le_add_left
  by_cases htwo : p = 2
  · subst p
    rw [Nat.prime_two.factorization_self]
    apply factorization_le_of_not_pow_dvd hp (Nat.dist_pos_of_ne huv).ne'
    intro h4
    have hmod : u % 4 = v % 4 :=
      dvd_dist_iff_modEq.mp (by simpa using h4)
    apply hbit
    simp only [Elementary.primeBit, ↓reduceIte, decide_eq_decide]
    change (u % 4 = 1 ↔ v % 4 = 1)
    rw [hmod]
  · rw [factorization_two, if_neg htwo]
    have hnd : ¬p ∣ Nat.dist u v := by
      intro hdvd
      have hmod : u % p = v % p := dvd_dist_iff_modEq.mp hdvd
      apply hbit
      simp only [Elementary.primeBit, if_neg htwo, decide_eq_decide]
      change (u % p ≤ p / 2 ↔ v % p ≤ p / 2)
      rw [hmod]
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]

/-- Equal bits put the sum valuation below the difference valuation. -/
lemma factorization_add_le_dist_of_bits_eq {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hbit : Elementary.primeBit p a = Elementary.primeBit p b) :
    (a + b).factorization p ≤ (Nat.dist a b).factorization p := by
  by_cases hval : a.factorization p = b.factorization p
  · have hmin := factorization_add_dist_min hp ha hb hab
    have hle := Elementary.factorization_add_le_of_eq hp ha.ne' hb.ne' hval hbit
    rw [factorization_two] at hle
    simp only [← hval, min_self, and_true] at hmin
    have := min_le_right ((a + b).factorization p) ((Nat.dist a b).factorization p)
    omega
  · rw [factorization_add_eq_min_of_ne hp ha.ne' hb.ne' hval,
      factorization_dist_eq_min_of_ne hp ha.ne' hb.ne' hval]

/-- Different bits put the difference valuation below the sum valuation. -/
lemma factorization_dist_le_add_of_bits_ne {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hbit : Elementary.primeBit p a ≠ Elementary.primeBit p b) :
    (Nat.dist a b).factorization p ≤ (a + b).factorization p := by
  by_cases hval : a.factorization p = b.factorization p
  · have hmin := factorization_add_dist_min hp ha hb hab
    have hle := factorization_dist_le_of_eq_ne_bits hp ha.ne' hb.ne' hab hval hbit
    rw [factorization_two] at hle
    simp only [← hval, min_self, and_true] at hmin
    have := min_le_left ((a + b).factorization p) ((Nat.dist a b).factorization p)
    omega
  · rw [factorization_add_eq_min_of_ne hp ha.ne' hb.ne' hval,
      factorization_dist_eq_min_of_ne hp ha.ne' hb.ne' hval]

/-- Symmetry holds even at zero and on the diagonal. -/
theorem primeDepth_symm (p a b : ℕ) : primeDepth p a b = primeDepth p b a := by
  unfold primeDepth
  rw [Nat.add_comm a b, Nat.dist_comm a b]

/-- Distinct valuation strata have zero depth. -/
lemma primeDepth_eq_zero_of_factorization_ne {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hval : a.factorization p ≠ b.factorization p) : primeDepth p a b = 0 := by
  rw [primeDepth, factorization_add_eq_min_of_ne hp ha hb hval,
    factorization_dist_eq_min_of_ne hp ha hb hval, Nat.dist_self]

/-- The bit signs recover the signed valuation difference over the reals. -/
theorem primeDepth_signed {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (if Elementary.primeBit p a ≠ Elementary.primeBit p b then (primeDepth p a b : ℝ)
      else -(primeDepth p a b : ℝ)) =
      ((a + b).factorization p : ℝ) - ((Nat.dist a b).factorization p : ℝ) := by
  by_cases hbit : Elementary.primeBit p a ≠ Elementary.primeBit p b
  · have hle := factorization_dist_le_add_of_bits_ne hp ha hb hab hbit
    rw [if_pos hbit, primeDepth, Nat.dist_eq_sub_of_le_right hle, Nat.cast_sub hle]
  · have hle := factorization_add_le_dist_of_bits_eq hp ha hb hab (not_ne_iff.mp hbit)
    rw [if_neg hbit, primeDepth, Nat.dist_eq_sub_of_le hle, Nat.cast_sub hle]
    ring

/-- The positive, opposite-bit part of the depth is exactly `primeCancel`. -/
theorem primeDepth_positive {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (if Elementary.primeBit p a ≠ Elementary.primeBit p b then primeDepth p a b else 0) =
      primeCancel p a b := by
  by_cases hbit : Elementary.primeBit p a ≠ Elementary.primeBit p b
  · have hle := factorization_dist_le_add_of_bits_ne hp ha hb hab hbit
    rw [if_pos hbit, primeDepth, Nat.dist_eq_sub_of_le_right hle, primeCancel]
  · have hle := factorization_add_le_dist_of_bits_eq hp ha hb hab (not_ne_iff.mp hbit)
    rw [if_neg hbit, primeCancel, Nat.sub_eq_zero_of_le hle]

/-- A subtraction-free form of the cancellation identity, useful when taking logarithms. -/
theorem primeCancel_add_min {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    primeCancel p a b + min (a.factorization p) (b.factorization p) +
        (if p = 2 ∧ a.factorization p = b.factorization p then 1 else 0) =
      (a + b).factorization p := by
  have hmin := factorization_add_dist_min hp ha hb hab
  unfold primeCancel
  omega

/-- Remove the gcd valuation and the obligatory factor of two from the sum valuation. -/
theorem primeCancel_eq_sub {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    primeCancel p a b = (a + b).factorization p -
      min (a.factorization p) (b.factorization p) -
        (if p = 2 ∧ a.factorization p = b.factorization p then 1 else 0) := by
  have h := primeCancel_add_min hp ha hb hab
  omega

/-- Real-valued version of the cancellation formula; no truncated subtraction remains. -/
theorem primeCancel_cast_eq {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (primeCancel p a b : ℝ) = ((a + b).factorization p : ℝ) -
      (min (a.factorization p) (b.factorization p) : ℝ) -
        (if p = 2 ∧ a.factorization p = b.factorization p then 1 else 0) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (primeCancel_add_min hp ha hb hab)
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_min] at h
  linarith

/-- The factorization of a difference of natural squares, with absolute differences. -/
lemma dist_sq_eq_mul (a b : ℕ) :
    Nat.dist (a ^ 2) (b ^ 2) = (a + b) * Nat.dist a b := by
  simp only [Nat.dist, Nat.sq_sub_sq, Nat.add_comm b a, mul_add]

lemma factorization_dist_sq (p : ℕ) {a b : ℕ} (hab : a ≠ b) :
    (Nat.dist (a ^ 2) (b ^ 2)).factorization p =
      (a + b).factorization p + (Nat.dist a b).factorization p := by
  rw [dist_sq_eq_mul, Nat.factorization_mul (by omega : a + b ≠ 0)
    (Nat.dist_pos_of_ne hab).ne', Finsupp.add_apply]

/-- The elementary valuation inequality for absolute differences.
It is just transitivity of congruence modulo a common prime power. -/
lemma factorization_dist_ultrametric {p a b c : ℕ} (hp : p.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hcb : c ≠ b) :
    min ((Nat.dist a c).factorization p) ((Nat.dist c b).factorization p) ≤
      (Nat.dist a b).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hab).ne').mp
  apply dvd_dist_iff_modEq.mpr
  exact (dvd_dist_iff_modEq.mp
    ((hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hac).ne').mpr
      (min_le_left _ _))).trans
    (dvd_dist_iff_modEq.mp
      ((hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hcb).ne').mpr
        (min_le_right _ _)))

/-- Within one valuation stratum, depth is the square-difference valuation
minus a constant.  At `2`, the constant contains precisely the extra shift `2`. -/
lemma primeDepth_eq_dist_sq_sub_of_eq {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hval : a.factorization p = b.factorization p) :
    primeDepth p a b = (Nat.dist (a ^ 2) (b ^ 2)).factorization p -
      2 * (a.factorization p + if p = 2 then 1 else 0) := by
  have hdist (x y : ℕ) : Nat.dist x y = x + y - 2 * min x y := by
    unfold Nat.dist
    omega
  rw [primeDepth, hdist, factorization_dist_sq p hab,
    factorization_add_dist_min hp ha hb hab]
  simp only [← hval, min_self, and_true]

/-- Reverse ultrametric inequality for the local depths of positive,
pairwise-distinct natural numbers. -/
theorem primeDepth_ultrametric {p a b c : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    min (primeDepth p a c) (primeDepth p c b) ≤ primeDepth p a b := by
  by_cases hacval : a.factorization p = c.factorization p
  · by_cases hcbval : c.factorization p = b.factorization p
    · have hinj : Function.Injective (fun n : ℕ => n ^ 2) :=
        Nat.pow_left_injective (by decide)
      have hsquare := factorization_dist_ultrametric (a := a ^ 2) (b := b ^ 2)
        (c := c ^ 2) hp (fun h => hab (hinj h)) (fun h => hac (hinj h))
        (fun h => hbc.symm (hinj h))
      rw [primeDepth_eq_dist_sq_sub_of_eq hp ha hc hac hacval,
        primeDepth_eq_dist_sq_sub_of_eq hp hc hb hbc.symm hcbval,
        primeDepth_eq_dist_sq_sub_of_eq hp ha hb hab (hacval.trans hcbval),
        ← hacval, Nat.sub_min_sub_right]
      exact Nat.sub_le_sub_right hsquare _
    · rw [primeDepth_eq_zero_of_factorization_ne hp hc.ne' hb.ne' hcbval, Nat.min_zero]
      exact Nat.zero_le _
  · rw [primeDepth_eq_zero_of_factorization_ne hp ha.ne' hc.ne' hacval, Nat.zero_min]
    exact Nat.zero_le _

end Erdos126.Arithmetic

#print axioms Erdos126.Arithmetic.primeDepth_symm
#print axioms Erdos126.Arithmetic.primeDepth_ultrametric
#print axioms Erdos126.Arithmetic.primeDepth_signed
#print axioms Erdos126.Arithmetic.primeDepth_positive
#print axioms Erdos126.Arithmetic.factorization_add_dist_min
#print axioms Erdos126.Arithmetic.primeCancel_add_min
#print axioms Erdos126.Arithmetic.primeCancel_eq_sub
#print axioms Erdos126.Arithmetic.primeCancel_cast_eq
