import FormalConjecturesUtil

/-!
# The local signed valuation kernel

For a prime `p`, the signed difference between the valuations of `|a-b|`
and `a+b` admits one sign per positive integer. Its absolute value is an
ultrametric similarity off the diagonal. The prime two uses units modulo
four; odd primes use the lower half of the nonzero residues modulo `p`.

The kernel in this file is the raw kernel: no artificial diagonal is imposed.
-/

namespace E126Valuation

/-- The raw signed valuation difference (also defined on the diagonal). -/
def delta (p a b : ℕ) : ℤ :=
  (((a : ℤ) - b).natAbs.factorization p : ℤ) - ((a + b).factorization p : ℤ)

/-- The magnitude of the raw signed valuation difference. -/
def mag (p a b : ℕ) : ℕ := (delta p a b).natAbs

lemma delta_symm (p a b : ℕ) : delta p a b = delta p b a := by
  unfold delta
  rw [show (b : ℤ) - a = -((a : ℤ) - b) by ring, Int.natAbs_neg, Nat.add_comm b a]

lemma mag_symm (p a b : ℕ) : mag p a b = mag p b a := by
  simp only [mag, delta_symm p a b]

@[simp] lemma mag_cast_real (p a b : ℕ) :
    (mag p a b : ℝ) = |(delta p a b : ℝ)| := by
  simp only [mag, Nat.cast_natAbs, Int.cast_abs]

/-- Choose the representative in the lower half of the residue interval. -/
def residueSign (m u : ℕ) : ℤ := if 2 * (u % m) < m then 1 else -1

/-- The positive prime-to-`p` part of a positive integer. -/
def unit (p a : ℕ) : ℕ := ordCompl[p] a

/-- One sign per integer, using modulo four at two and modulo `p` otherwise. -/
def primeSign (p a : ℕ) : ℤ :=
  residueSign (if p = 2 then 4 else p) (unit p a)

/-- The signed, prime-to-`p` part of `a`. -/
def signedUnit (p a : ℕ) : ℤ := primeSign p a * (unit p a : ℤ)

/-- Real-valued version of the globally chosen sign. -/
def epsilon (p a : ℕ) : ℝ := (primeSign p a : ℝ)

lemma residueSign_eq (m u : ℕ) : residueSign m u = 1 ∨ residueSign m u = -1 := by
  unfold residueSign
  split_ifs <;> simp

lemma primeSign_eq (p a : ℕ) : primeSign p a = 1 ∨ primeSign p a = -1 :=
  residueSign_eq _ _

@[simp] lemma primeSign_natAbs (p a : ℕ) : (primeSign p a).natAbs = 1 := by
  rcases primeSign_eq p a with h | h <;> simp [h]

@[simp] lemma epsilon_sq (p a : ℕ) : epsilon p a ^ 2 = 1 := by
  rcases primeSign_eq p a with h | h <;> simp [epsilon, h]

@[simp] lemma abs_epsilon (p a : ℕ) : |epsilon p a| = 1 := by
  rcases primeSign_eq p a with h | h <;> simp [epsilon, h]

@[simp] lemma signedUnit_natAbs (p a : ℕ) : (signedUnit p a).natAbs = unit p a := by
  simp [signedUnit, Int.natAbs_mul]

/-- The same kernel for integer arguments, expressed with `padicValInt`. -/
def intDelta (p : ℕ) (x y : ℤ) : ℤ :=
  (padicValInt p (x - y) : ℤ) - (padicValInt p (x + y) : ℤ)

lemma delta_eq_intDelta {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    delta p a b = intDelta p a b := by
  simp only [delta, intDelta, Nat.factorization_def _ hp, padicValInt]
  rw [← Nat.cast_add, Int.natAbs_natCast]

@[simp] lemma val_neg (p : ℕ) (z : ℤ) : padicValInt p (-z) = padicValInt p z := by
  simp [padicValInt]

lemma intDelta_signs (p : ℕ) (x y s t : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    intDelta p (s * x) (t * y) = s * t * intDelta p x y := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simp
  · simp only [one_mul, neg_one_mul, mul_neg, mul_one, intDelta,
      sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  · simp only [one_mul, neg_one_mul, mul_one, intDelta]
    rw [show -x - y = -(x + y) by ring, show -x + y = -(x - y) by ring,
      val_neg, val_neg]
    ring
  · simp only [neg_one_mul, neg_mul_neg, one_mul, mul_one, intDelta]
    rw [show -x - -y = -(x - y) by ring, show -x + -y = -(x + y) by ring,
      val_neg, val_neg]

section ValuationLemmas

variable {p : ℕ} [Fact p.Prime]

lemma val_add_min {x y : ℤ} (hxy : x + y ≠ 0) :
    min (padicValInt p x) (padicValInt p y) ≤ padicValInt p (x + y) := by
  apply (padicValInt_dvd_iff _ _).mp ?_ |>.resolve_left hxy
  exact dvd_add
    ((pow_dvd_pow (p : ℤ) (min_le_left _ _)).trans (padicValInt_dvd x))
    ((pow_dvd_pow (p : ℤ) (min_le_right _ _)).trans (padicValInt_dvd y))

lemma val_add_eq_min {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hv : padicValInt p x ≠ padicValInt p y) :
    padicValInt p (x + y) = min (padicValInt p x) (padicValInt p y) := by
  have h₁ := val_add_min (p := p) hxy
  have h₂ := val_add_min (p := p) (x := x + y) (y := -y) (by simpa using hx)
  have h₃ := val_add_min (p := p) (x := x + y) (y := -x) (by simpa [add_comm, add_left_comm] using hy)
  simp only [val_neg, add_neg_cancel_right] at h₂
  rw [show x + y + -x = y by ring, val_neg] at h₃
  omega

lemma val_sub_eq_min {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0)
    (hv : padicValInt p x ≠ padicValInt p y) :
    padicValInt p (x - y) = min (padicValInt p x) (padicValInt p y) := by
  simpa only [sub_eq_add_neg, val_neg] using
    val_add_eq_min (p := p) hx (neg_ne_zero.mpr hy) (by simpa only [sub_eq_add_neg] using hxy)
      (by simpa using hv)

lemma val_sub_min {x y z : ℤ} (hxy : x - y ≠ 0) :
    min (padicValInt p (x - z)) (padicValInt p (z - y)) ≤ padicValInt p (x - y) := by
  simpa only [sub_add_sub_cancel] using
    val_add_min (p := p) (x := x - z) (y := z - y) (by simpa using hxy)

lemma intDelta_mul (k x y : ℤ) (hk : k ≠ 0) (hsub : x - y ≠ 0) (hadd : x + y ≠ 0) :
    intDelta p (k * x) (k * y) = intDelta p x y := by
  simp only [intDelta, ← mul_sub, ← mul_add, padicValInt.mul hk hsub,
    padicValInt.mul hk hadd, Nat.cast_add]
  ring

end ValuationLemmas

lemma delta_eq_zero_of_layer_ne {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hv : a.factorization p ≠ b.factorization p) :
    delta p a b = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : a ≠ b := fun h => hv (h ▸ rfl)
  have ha' : (a : ℤ) ≠ 0 := by omega
  have hb' : (b : ℤ) ≠ 0 := by omega
  have hsub : (a : ℤ) - b ≠ 0 := by omega
  have hadd : (a : ℤ) + b ≠ 0 := by omega
  have hv' : padicValInt p a ≠ padicValInt p b := by
    simpa only [padicValInt.of_nat, ← Nat.factorization_def _ hp] using hv
  rw [delta_eq_intDelta hp, intDelta, val_sub_eq_min ha' hb' hsub hv',
    val_add_eq_min ha' hb' hadd hv', sub_self]

lemma unit_ne_of_layer_eq {p a b : ℕ} (hv : a.factorization p = b.factorization p)
    (hab : a ≠ b) : unit p a ≠ unit p b := by
  intro hu
  apply hab
  calc
    a = ordProj[p] a * unit p a := (Nat.ordProj_mul_ordCompl_eq_self a p).symm
    _ = ordProj[p] b * unit p b := by rw [hv, hu]
    _ = b := Nat.ordProj_mul_ordCompl_eq_self b p

lemma signedUnit_ne_of_layer_eq {p a b : ℕ} (hv : a.factorization p = b.factorization p)
    (hab : a ≠ b) : signedUnit p a ≠ signedUnit p b := by
  intro h
  have := congrArg Int.natAbs h
  simp only [signedUnit_natAbs] at this
  exact unit_ne_of_layer_eq hv hab this

lemma delta_eq_unit_intDelta {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hv : a.factorization p = b.factorization p) :
    delta p a b = intDelta p (unit p a) (unit p b) := by
  let : Fact p.Prime := ⟨hp⟩
  have hua := Nat.ordCompl_pos p ha.ne'
  have hub := Nat.ordCompl_pos p hb.ne'
  have hu := unit_ne_of_layer_eq hv hab
  have ea : (a : ℤ) = ((ordProj[p] a : ℕ) : ℤ) * (unit p a : ℤ) := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self a p).symm
  have eb : (b : ℤ) = ((ordProj[p] a : ℕ) : ℤ) * (unit p b : ℤ) := by
    rw [hv]
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self b p).symm
  rw [delta_eq_intDelta hp]
  conv_lhs => rw [ea, eb]
  apply intDelta_mul
  · exact_mod_cast (Nat.ordProj_pos a p).ne'
  · exact sub_ne_zero.mpr (by exact_mod_cast hu)
  · omega

lemma signed_intDelta_eq {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hv : a.factorization p = b.factorization p) :
    intDelta p (signedUnit p a) (signedUnit p b) =
      primeSign p a * primeSign p b * delta p a b := by
  rw [delta_eq_unit_intDelta hp ha hb hab hv]
  exact intDelta_signs p _ _ _ _ (primeSign_eq p a) (primeSign_eq p b)

/-- The residue of the chosen signed representative. -/
lemma residueSign_mul_mod {m u : ℕ} (hu : ¬m ∣ u) :
    (residueSign m u * (u : ℤ)) % (m : ℤ) =
      if 2 * (u % m) < m then (↑(u % m) : ℤ) else (m : ℤ) - (↑(u % m) : ℤ) := by
  unfold residueSign
  split_ifs with h
  · simp only [one_mul, Int.natCast_mod]
  · simp only [neg_one_mul, Int.neg_emod, Int.natCast_dvd_natCast, hu, ↓reduceIte,
      Int.natAbs_natCast, Int.natCast_mod]

lemma residueSign_mod_bounds {m u : ℕ} (hm : 0 < m) (hu : ¬m ∣ u)
    (hmid : 2 * (u % m) ≠ m) :
    0 < (residueSign m u * (u : ℤ)) % (m : ℤ) ∧
      2 * ((residueSign m u * (u : ℤ)) % (m : ℤ)) < (m : ℤ) := by
  have hlt := Nat.mod_lt u hm
  have hnz : u % m ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hu
  rw [residueSign_mul_mod hu]
  split_ifs <;> omega

lemma signedUnit_mod_bounds {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) :
    0 < signedUnit p a % (p : ℤ) ∧
      2 * (signedUnit p a % (p : ℤ)) < (p : ℤ) := by
  have hu : ¬p ∣ unit p a := Nat.not_dvd_ordCompl hp ha.ne'
  have hmid : 2 * (unit p a % p) ≠ p := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    omega
  simpa only [signedUnit, primeSign, if_neg hp2] using
    residueSign_mod_bounds hp.pos hu hmid

lemma signedUnit_two_mod_four {a : ℕ} (ha : 0 < a) : signedUnit 2 a % 4 = 1 := by
  have hodd : ¬2 ∣ unit 2 a := Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
  have hfour : ¬4 ∣ unit 2 a := fun h => hodd ((by decide : 2 ∣ 4).trans h)
  have hres : unit 2 a % 4 = 1 ∨ unit 2 a % 4 = 3 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hodd
    omega
  change (residueSign 4 (unit 2 a) * (unit 2 a : ℤ)) % 4 = 1
  have hmod := residueSign_mul_mod hfour
  norm_num only [Nat.cast_ofNat] at hmod
  rw [hmod]
  rcases hres with hres | hres <;> norm_num [hres]

lemma signedUnit_add_val_odd {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (hb : 0 < b) :
    padicValInt p (signedUnit p a + signedUnit p b) = 0 := by
  obtain ⟨ha₀, ha₁⟩ := signedUnit_mod_bounds hp hp2 ha
  obtain ⟨hb₀, hb₁⟩ := signedUnit_mod_bounds hp hp2 hb
  apply padicValInt.eq_zero_of_not_dvd
  intro hdvd
  have hmod := Int.emod_eq_zero_of_dvd hdvd
  rw [Int.add_emod, Int.emod_eq_of_lt (by omega) (by omega)] at hmod
  omega

lemma val_two_of_mod_four {z : ℤ} (hz : z % 4 = 2) : padicValInt 2 z = 1 := by
  have hnz : z ≠ 0 := by intro h; simp [h] at hz
  have hdvd : (2 : ℤ) ^ 1 ∣ z := by
    rw [pow_one, Int.dvd_iff_emod_eq_zero]
    omega
  have hlow := ((padicValInt_dvd_iff_of_ne_one (by decide : 2 ≠ 1) 1 z).mp hdvd).resolve_left hnz
  have hhigh : ¬2 ≤ padicValInt 2 z := by
    intro h
    have hd := (padicValInt_dvd_iff_of_ne_one (by decide : 2 ≠ 1) 2 z).mpr (Or.inr h)
    norm_num only [show (2 : ℤ) ^ 2 = 4 by norm_num, Int.dvd_iff_emod_eq_zero, hz] at hd
  omega

lemma signedUnit_add_val_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    padicValInt 2 (signedUnit 2 a + signedUnit 2 b) = 1 := by
  apply val_two_of_mod_four
  rw [Int.add_emod, signedUnit_two_mod_four ha, signedUnit_two_mod_four hb]
  norm_num

/-- The shift required for the prime two. -/
def offset (p : ℕ) : ℕ := if p = 2 then 1 else 0

lemma signedUnit_add_val {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    padicValInt p (signedUnit p a + signedUnit p b) = offset p := by
  by_cases hp2 : p = 2
  · subst p
    simpa [offset] using signedUnit_add_val_two ha hb
  · simpa [offset, hp2] using signedUnit_add_val_odd hp hp2 ha hb

lemma offset_le_signedUnit_sub_val {p a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hne : signedUnit p a ≠ signedUnit p b) :
    offset p ≤ padicValInt p (signedUnit p a - signedUnit p b) := by
  by_cases hp2 : p = 2
  · subst p
    have hdvd : (2 : ℤ) ^ 2 ∣ signedUnit 2 a - signedUnit 2 b := by
      rw [show (2 : ℤ) ^ 2 = 4 by norm_num, Int.dvd_iff_emod_eq_zero, Int.sub_emod,
        signedUnit_two_mod_four ha, signedUnit_two_mod_four hb]
      norm_num
    have hlow := ((padicValInt_dvd_iff_of_ne_one (by decide : 2 ≠ 1) 2 _).mp hdvd).resolve_left
      (sub_ne_zero.mpr hne)
    simp only [offset, ↓reduceIte]
    omega
  · simp [offset, hp2]

lemma signed_intDelta_nonneg {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : signedUnit p a ≠ signedUnit p b) :
    0 ≤ intDelta p (signedUnit p a) (signedUnit p b) := by
  rw [intDelta, signedUnit_add_val hp ha hb]
  exact sub_nonneg.mpr (by exact_mod_cast offset_le_signedUnit_sub_val ha hb hne)

/-- On one valuation layer, the magnitude is the valuation of the difference
of the globally signed units, with a shift of one precisely at two. -/
lemma mag_eq_signedUnit_val_sub {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hv : a.factorization p = b.factorization p) :
    mag p a b = padicValInt p (signedUnit p a - signedUnit p b) - offset p := by
  have hne := signedUnit_ne_of_layer_eq hv hab
  have hn := signed_intDelta_nonneg hp ha hb hne
  have hmag : (intDelta p (signedUnit p a) (signedUnit p b)).natAbs = mag p a b := by
    rw [signed_intDelta_eq hp ha hb hab hv]
    simp only [Int.natAbs_mul, primeSign_natAbs, one_mul, mag]
  have h := Int.natAbs_of_nonneg hn
  rw [hmag, intDelta, signedUnit_add_val hp ha hb] at h
  have hle := offset_le_signedUnit_sub_val ha hb hne
  exact_mod_cast h

/-- The same globally chosen signs work simultaneously for every distinct
positive pair. -/
theorem abs_delta_eq {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    |(delta p a b : ℝ)| = epsilon p a * epsilon p b * (delta p a b : ℝ) := by
  by_cases hv : a.factorization p = b.factorization p
  · have hn := signed_intDelta_nonneg hp ha hb (signedUnit_ne_of_layer_eq hv hab)
    rw [signed_intDelta_eq hp ha hb hab hv] at hn
    have hn' : 0 ≤ epsilon p a * epsilon p b * (delta p a b : ℝ) := by
      unfold epsilon
      exact_mod_cast hn
    calc
      |(delta p a b : ℝ)| = |epsilon p a * epsilon p b * (delta p a b : ℝ)| := by
        simp only [abs_mul, abs_epsilon, one_mul]
      _ = _ := abs_of_nonneg hn'
  · simp [delta_eq_zero_of_layer_ne hp ha hb hv]

/-- Existential form of the global signing assertion. -/
theorem exists_epsilon {p : ℕ} (hp : p.Prime) :
    ∃ ε : ℕ → ℝ, (∀ a, 0 < a → ε a ^ 2 = 1) ∧
      ∀ a b, 0 < a → 0 < b → a ≠ b →
        |(delta p a b : ℝ)| = ε a * ε b * (delta p a b : ℝ) := by
  refine ⟨epsilon p, fun a _ => epsilon_sq p a, ?_⟩
  intro a b ha hb hab
  exact abs_delta_eq hp ha hb hab

/-- Off the diagonal, the unsigned valuation kernel is an ultrametric
similarity. No assertion is made about its raw diagonal. -/
theorem mag_ultrametric {p a b c : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    min (mag p a c) (mag p c b) ≤ mag p a b := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hvac : a.factorization p = c.factorization p
  · by_cases hvcb : c.factorization p = b.factorization p
    · have hvab := hvac.trans hvcb
      rw [mag_eq_signedUnit_val_sub hp ha hc hac hvac,
        mag_eq_signedUnit_val_sub hp hc hb hbc.symm hvcb,
        mag_eq_signedUnit_val_sub hp ha hb hab hvab]
      have h := val_sub_min (p := p) (z := signedUnit p c)
        (sub_ne_zero.mpr (signedUnit_ne_of_layer_eq hvab hab))
      omega
    · simp [mag, delta_eq_zero_of_layer_ne hp hc hb hvcb]
  · simp [mag, delta_eq_zero_of_layer_ne hp ha hc hvac]

end E126Valuation
