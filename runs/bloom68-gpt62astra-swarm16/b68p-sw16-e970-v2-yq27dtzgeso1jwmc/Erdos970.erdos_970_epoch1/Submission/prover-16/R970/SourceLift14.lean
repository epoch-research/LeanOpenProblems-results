import Mathlib

/-!
# Lifting a local intercept to the physical source

`source v rv c b` is the rational `rv + v*c/b`, where `c,b` need not be reduced.
A fit always refers to the **canonical** numerator and denominator. `row B m rm` is
`(B-rm)/m`, so its denominator is the conductor on the original prefix `m`.
Moduli and positive denominators are natural numbers; all phases are signed integers.
At a terminal prime `P`, as at any test, the **input** `b` must be a unit for an
unreduced congruence to imply a fit. `0 < b < P` suffices. For example `c=b=P=2`,
`t=rv=0`, `v=1` satisfies the input congruence but the source is `1`, not `0` mod `2`.
-/

namespace Erdos970.SourceLift14

/-- The rational source in physical coordinates. -/
def source (v : ℕ) (rv c : ℤ) (b : ℕ) : ℚ := (rv : ℚ) + (v : ℚ) * c / b

/-- Coordinate on the row `n = rm + m*j`. -/
def row (B : ℚ) (m : ℕ) (rm : ℤ) : ℚ := (B - rm) / m

/-- No division in a residue ring: match the canonical physical fraction by multiplication. -/
abbrev Fits (B : ℚ) (l : ℕ) (a : ℤ) : Prop := (B.den : ℤ) * a ≡ B.num [ZMOD (l : ℤ)]

/-- The product over the *actual* discrepant prime labels. This is definitionally
`TransferAudit14.defect m a B.num B.den` in a client importing both modules. -/
def defect (m : ℕ) (a : ℕ → ℤ) (B : ℚ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p : ℕ => ¬ (p : ℤ) ∣ (B.den : ℤ) * a p - B.num), p

section Local

variable {v b l : ℕ} {rv c a t : ℤ}

theorem source_eq_divInt (hb : 0 < b) :
    source v rv c b = Rat.divInt (rv * b + (v : ℤ) * c) b := by
  rw [source, Rat.divInt_eq_div]
  push_cast
  field_simp

theorem source_den_dvd (hb : 0 < b) : (source v rv c b).den ∣ b := by
  rw [source_eq_divInt hb]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

/-- Transfer a single local intercept match, e.g. `t=b_r` or `t=t_P`.
Only `b` being a unit at the test is needed; `c/b` is not assumed primitive. -/
theorem source_fit (hb : 0 < b) (hu : b.Coprime l)
    (ha : a ≡ rv + (v : ℤ) * t [ZMOD (l : ℤ)])
    (ht : (b : ℤ) * t ≡ c [ZMOD (l : ℤ)]) :
    (source v rv c b).den.Coprime l ∧ Fits (source v rv c b) l a := by
  let B := source v rv c b
  have he : B.num * (b : ℤ) = (rv * b + (v : ℤ) * c) * B.den := by
    apply (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr B.den_nz)
      (Int.natCast_ne_zero.mpr hb.ne')).mp
    rw [Rat.num_divInt_den]
    exact source_eq_divInt hb
  have hraw : (b : ℤ) * a ≡ rv * b + (v : ℤ) * c [ZMOD (l : ℤ)] := calc
    _ ≡ (b : ℤ) * (rv + (v : ℤ) * t) [ZMOD (l : ℤ)] := ha.mul_left _
    _ = rv * b + (v : ℤ) * ((b : ℤ) * t) := by ring
    _ ≡ _ [ZMOD (l : ℤ)] := (ht.mul_left _).add_left _
  have hmul : (b : ℤ) * ((B.den : ℤ) * a) ≡ (b : ℤ) * B.num [ZMOD (l : ℤ)] := calc
    _ = ((b : ℤ) * a) * B.den := by ring
    _ ≡ (rv * b + (v : ℤ) * c) * B.den [ZMOD (l : ℤ)] := hraw.mul_right _
    _ = _ := he.symm.trans (mul_comm ..)
  refine ⟨hu.coprime_dvd_left (source_den_dvd hb), Int.modEq_iff_dvd.mpr ?_⟩
  exact Int.dvd_of_dvd_mul_right_of_gcd_one (by simpa only [mul_sub] using hmul.dvd)
    (by simpa only [Int.gcd_natCast_natCast] using hu.symm.gcd_eq_one)

/-- A prime terminal bigger than the local denominator is automatically an eligible test. -/
theorem source_fit_prime {P : ℕ} (hb : 0 < b) (hP : P.Prime) (hlt : b < P)
    (ha : a ≡ rv + (v : ℤ) * t [ZMOD (P : ℤ)]) (ht : (b : ℤ) * t ≡ c [ZMOD (P : ℤ)]) :
    (source v rv c b).den.Coprime P ∧ Fits (source v rv c b) P a :=
  source_fit hb (hP.coprime_iff_not_dvd.mpr fun d => hlt.not_ge (Nat.le_of_dvd hb d)).symm ha ht

/-- Fit at the terminal and simultaneously on the entire set of matched tests;
no loss of tests to normalization. The test set need not consist of primes. -/
theorem source_fits_on (R : Set ℕ) (phase pre : ℕ → ℤ) {P : ℕ} {tP : ℤ}
    (hb : 0 < b) (hP : b.Coprime P)
    (hterm : phase P ≡ rv + (v : ℤ) * tP [ZMOD (P : ℤ)])
    (htP : (b : ℤ) * tP ≡ c [ZMOD (P : ℤ)])
    (hr : ∀ r ∈ R, b.Coprime r ∧ phase r ≡ rv + (v : ℤ) * pre r [ZMOD (r : ℤ)] ∧
      (b : ℤ) * pre r ≡ c [ZMOD (r : ℤ)]) :
    ((source v rv c b).den.Coprime P ∧ Fits (source v rv c b) P (phase P)) ∧
      ∀ r ∈ R, (source v rv c b).den.Coprime r ∧ Fits (source v rv c b) r (phase r) := by
  refine ⟨source_fit hb hP hterm htP, fun r h => ?_⟩
  obtain ⟨hu, ha, ht⟩ := hr r h
  exact source_fit hb hu ha ht

/-- A canonical fit automatically has unit denominator. In particular a prime
of the old denominator cannot disappear from the defect by a choice of label. -/
theorem Fits.den_coprime {B : ℚ} (hf : Fits B l a) : B.den.Coprime l := by
  apply Nat.coprime_of_dvd'
  intro p _ hden hl
  have e := hf.of_dvd (Int.natCast_dvd_natCast.mpr hl)
  have hn := e.dvd_iff.mp (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hden) a)
  have hd := Nat.dvd_gcd (by simpa using Int.natAbs_dvd_natAbs.mpr hn) hden
  simpa only [B.reduced.gcd_eq_one] using hd

/-- On a prime field the product test gives literal agreement with the fraction. -/
theorem eq_div_of_fit {B : ℚ} [Fact l.Prime] (hf : Fits B l a) :
    (a : ZMod l) = (B.num : ZMod l) / (B.den : ZMod l) := by
  have hne : (B.den : ZMod l) ≠ 0 := fun he =>
    (Fact.out : l.Prime).coprime_iff_not_dvd.mp hf.den_coprime.symm ((ZMod.natCast_eq_zero_iff ..).mp he)
  apply (eq_div_iff hne).mpr
  simpa only [Int.cast_mul, Int.cast_natCast, mul_comm] using
    (ZMod.intCast_eq_intCast_iff _ _ l).mpr hf

/-- Equivalently the actual prime-field value of the canonical rational. -/
theorem eq_cast_of_fit {B : ℚ} [Fact l.Prime] (hf : Fits B l a) : (a : ZMod l) = (B : ZMod l) :=
  (eq_div_of_fit hf).trans (Rat.cast_def B).symm

end Local

section Conductor

/-- Whenever `v=m*h` and `rv=rm+m*k`, rebasing the lift gives `k+h*c/b`. -/
theorem row_source_eq {m h b : ℕ} {rv rm k c : ℤ} (hm : 0 < m)
    (hk : rv = rm + (m : ℤ) * k) :
    row (source (m*h) rv c b) m rm = source h k c b := by
  rw [row, source, source, hk]
  push_cast
  simp only [div_eq_mul_inv]
  field_simp
  ring

/-- The cost is on `m`, even though the source was tested after adjoining `h`.
No coprimality hypotheses involving `m,h,b` are necessary. -/
theorem row_source_den_dvd {m v b : ℕ} {rv rm c : ℤ} (hm : 0 < m) (hmv : m ∣ v)
    (hr : rv ≡ rm [ZMOD (m : ℤ)]) (hb : 0 < b) :
    (row (source v rv c b) m rm).den ∣ b := by
  obtain ⟨h, rfl⟩ := hmv
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hr.symm
  rw [row_source_eq hm hk]
  exact source_den_dvd hb

/-- An arbitrary rational on an actual row, before cancelling the displayed integers. -/
theorem row_eq_divInt (B : ℚ) (m : ℕ) (rm : ℤ) :
    row B m rm = Rat.divInt (B.num - (B.den : ℤ) * rm) ((B.den*m : ℕ) : ℤ) := by
  rw [row, Rat.divInt_eq_div]
  push_cast
  rw [← div_div]
  congr 1
  rw [sub_div, B.num_div_den, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr B.den_nz)]

/-- Exact conductor without a squarefreeness assumption. Multiplying the
old denominator by `m` only cancels primes against `B.num-B.den*rm`. -/
theorem row_den_eq_gcd (B : ℚ) {m : ℕ} (rm : ℤ) (hm : 0 < m) :
    (row B m rm).den = B.den * (m / m.gcd (B.num - (B.den : ℤ) * rm).natAbs) := by
  have hc : B.den.Coprime (B.num - (B.den : ℤ) * rm).natAbs := by
    change Nat.gcd B.den _ = 1
    have hi : (B.den : ℤ).gcd (B.num - (B.den : ℤ) * rm) = 1 := by
      rw [Int.gcd_sub_mul_left_right, Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact B.reduced.symm.gcd_eq_one
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hi
  rw [row_eq_divInt, Rat.den_divInt, if_neg (Int.natCast_ne_zero.mpr (Nat.mul_ne_zero B.den_nz hm.ne')),
    Int.gcd_eq_natAbs, Int.natAbs_natCast, hc.gcd_mul_left_cancel m,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_left ..)]

/-- Squarefree factor accounting, also valid for `n=0` (every prime fits). -/
theorem prod_misses_eq_div_gcd {m : ℕ} (hs : Squarefree m) (n : ℕ) :
    (∏ p ∈ m.primeFactors with ¬ p ∣ n, p) = m / m.gcd n := by
  let g := m.gcd n
  have hg0 : m.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left n hs.ne_zero.bot_lt).ne'
  have hsub : g.primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono (Nat.gcd_dvd_left ..) hs.ne_zero
  have he : m.primeFactors.filter (fun p => ¬ p ∣ n) = m.primeFactors \ g.primeFactors := by
    ext p
    by_cases hp : p ∈ m.primeFactors
    · have ⟨hpri, hd, _⟩ := Nat.mem_primeFactors.mp hp
      simp only [Finset.mem_filter, Finset.mem_sdiff, hp, true_and, g,
        Nat.mem_primeFactors_of_ne_zero hg0, hpri, Nat.dvd_gcd_iff, hd]
    · simp [hp]
  rw [he, Nat.prod_primeFactors_sdiff_of_squarefree hs hsub,
    Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd (Nat.gcd_dvd_left m n))]

/-- The phase consistency here is only required at primes of `m`. In
particular primes dividing both `m` and `B.den` are not omitted. -/
theorem row_den_eq_den_mul_defect (B : ℚ) {m : ℕ} (rm : ℤ) (a : ℕ → ℤ) (hs : Squarefree m)
    (ha : ∀ p ∈ m.primeFactors, rm ≡ a p [ZMOD (p : ℤ)]) :
    (row B m rm).den = B.den * defect m a B := by
  rw [row_den_eq_gcd B rm hs.ne_zero.bot_lt, ← prod_misses_eq_div_gcd hs]
  congr 1
  unfold defect
  congr 1
  apply Finset.filter_congr
  intro p hp
  apply not_congr
  have he := (((ha p hp).mul_left (B.den : ℤ)).sub_right B.num).dvd_iff
  rw [← he, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast,
    show (B.den : ℤ) * rm - B.num = -(B.num - (B.den : ℤ) * rm) by ring, Int.natAbs_neg]

/-- The defect itself divides the input denominator, even without coprimality with `m`. -/
theorem defect_source_dvd {m v b : ℕ} {rv rm c : ℤ} (a : ℕ → ℤ) (hs : Squarefree m)
    (ha : ∀ p ∈ m.primeFactors, rm ≡ a p [ZMOD (p : ℤ)])
    (hmv : m ∣ v) (hr : rv ≡ rm [ZMOD (m : ℤ)]) (hb : 0 < b) :
    defect m a (source v rv c b) ∣ b := by
  have hd := row_source_den_dvd (c := c) hs.ne_zero.bot_lt hmv hr hb
  rw [row_den_eq_den_mul_defect _ rm a hs ha] at hd
  exact (dvd_mul_left ..).trans hd

/-- Extend a prefix `m` to the actual row `T=m*g` without asking for agreement
at any new prime. Useful on a whole fitted column. -/
theorem row_den_mul_dvd (B : ℚ) {m g : ℕ} {rm rT : ℤ} (hm : 0 < m)
    (hr : rT ≡ rm [ZMOD (m : ℤ)]) :
    (row B (m*g) rT).den ∣ (row B m rm).den * g := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp hr.symm
  have he : row B (m*g) rT = row (row B m rm) g k := by
    rw [row, row, row, hk, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ← div_div]
    congr 1
    field_simp
    ring
  rw [he, row_eq_divInt]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

end Conductor

section Bounds

variable {m v b : ℕ} {rv rm c : ℤ} {H Z K J : ℝ}

/-- Normalization cannot increase the magnitude of the integer numerator,
including when the unreduced numerator vanishes. -/
theorem source_num_le_rep (hb : 0 < b) :
    (source v rv c b).num.natAbs ≤ (rv * b + (v : ℤ) * c).natAbs := by
  rw [source_eq_divInt hb, Rat.num_divInt, Int.sign_eq_one_of_pos (Int.natCast_pos.mpr hb), one_mul]
  exact Int.natAbs_ediv_le_natAbs ..

theorem rep_natAbs_le (hr0 : 0 ≤ rv) (hrv : rv < (v : ℤ)) :
    (rv * b + (v : ℤ) * c).natAbs ≤ v * (b + c.natAbs) := by
  have hr : rv.natAbs ≤ v := by
    simpa only [Int.natAbs_natCast] using (Int.natAbs_lt_natAbs_of_nonneg_of_lt hr0 hrv).le
  calc
    _ ≤ (rv * b).natAbs + ((v : ℤ) * c).natAbs := Int.natAbs_add_le ..
    _ ≤ _ := by simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_add]; gcongr

/-- Polynomial bounds entirely in integer input data, with no height assumption
on a reduced presentation of `c/b`. -/
theorem source_height (hb : 0 < b) (hr0 : 0 ≤ rv) (hrv : rv < (v : ℤ)) :
    (source v rv c b).num.natAbs ≤ v * (b + c.natAbs) ∧ (source v rv c b).den ≤ b :=
  ⟨(source_num_le_rep hb).trans (rep_natAbs_le hr0 hrv), Nat.le_of_dvd hb (source_den_dvd hb)⟩

/-- Multiplication by the *input* denominator controls the physical displacement. -/
theorem mul_abs_source_le (hb : 0 < b) (hr0 : 0 ≤ rv) (hrv : rv < (v : ℤ)) :
    (b : ℝ) * |(source v rv c b : ℝ)| ≤ (v : ℝ) * (b + |(c : ℝ)|) := by
  let n : ℤ := rv * b + (v : ℤ) * c
  have he : (b : ℝ) * (source v rv c b : ℝ) = (n : ℝ) := by
    rw [source_eq_divInt hb, Rat.divInt_eq_div]
    push_cast
    dsimp [n]
    push_cast
    field_simp
  have hn : (n.natAbs : ℝ) ≤ ((v * (b + c.natAbs) : ℕ) : ℝ) := by
    exact_mod_cast rep_natAbs_le (b := b) (c := c) hr0 hrv
  calc
    _ = |(n : ℝ)| := by
      simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)] using
        congrArg (fun x : ℝ => |x|) he
    _ ≤ _ := by simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_mul, Nat.cast_add] using hn

/-- Economy on the **original** row; the triangle-inequality bound in unscaled variables. -/
theorem economy_raw (hm : 0 < m) (hmv : m ∣ v) (hr : rv ≡ rm [ZMOD (m : ℤ)])
    (hb : 0 < b) (hr0 : 0 ≤ rv) (hrv : rv < (v : ℤ)) (hH : 0 < H) :
    ((row (source v rv c b) m rm).den : ℝ) * (1 + |(source v rv c b : ℝ)| / H) ≤
      (b : ℝ) * (1 + (v : ℝ) / H) + (v : ℝ) * |(c : ℝ)| / H := by
  let B := source v rv c b
  have hd : ((row B m rm).den : ℝ) ≤ b :=
    Nat.cast_le.mpr (Nat.le_of_dvd hb (row_source_den_dvd hm hmv hr hb))
  calc
    _ ≤ (b : ℝ) * (1 + |(B : ℝ)| / H) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = (b : ℝ) + (b : ℝ) * |(B : ℝ)| / H := by ring
    _ ≤ (b : ℝ) + (v : ℝ) * (b + |(c : ℝ)|) / H :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (mul_abs_source_le hb hr0 hrv) hH.le)
    _ = _ := by ring

private theorem rescale {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hZ : 1 ≤ Z) :
    x * (y + z) ≤ (x * Z) * (y + z / Z) := by
  have hz : 0 < Z := zero_lt_one.trans_le hZ
  calc
    _ ≤ x * (y * Z + z) := mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_right hy hZ) le_rfl) hx
    _ = _ := by field_simp

/-- The explicit intermediate bound also costs at most `(1+J)*K` (constant one). -/
theorem raw_le_budget (hH : 0 < H) (hZ : 1 ≤ Z) (hK : (b : ℝ) + |(c : ℝ)| / Z ≤ K)
    (hJ : (v : ℝ) * Z / H ≤ J) :
    (b : ℝ) * (1 + (v : ℝ) / H) + (v : ℝ) * |(c : ℝ)| / H ≤ (1 + J) * K := by
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ
  have hbK : (b : ℝ) ≤ K := (le_add_of_nonneg_right (by positivity)).trans hK
  have hJ0 : 0 ≤ J := (show 0 ≤ (v : ℝ) * Z / H by positivity).trans hJ
  calc
    _ = (b : ℝ) + (v : ℝ) * (b + |(c : ℝ)|) / H := by ring
    _ ≤ (b : ℝ) + ((v : ℝ) * Z) * (b + |(c : ℝ)| / Z) / H := add_le_add le_rfl
      (div_le_div_of_nonneg_right (rescale (Nat.cast_nonneg v) (Nat.cast_nonneg b) hZ) hH.le)
    _ = (b : ℝ) + ((v : ℝ) * Z / H) * (b + |(c : ℝ)| / Z) := by ring
    _ ≤ K + J * K := add_le_add hbK (mul_le_mul hJ hK (by positivity) hJ0)
    _ = _ := by ring

/-- Quantitative source economy with no unspecified constant. -/
theorem source_economy (hm : 0 < m) (hmv : m ∣ v) (hr : rv ≡ rm [ZMOD (m : ℤ)])
    (hb : 0 < b) (hr0 : 0 ≤ rv) (hrv : rv < (v : ℤ)) (hH : 0 < H) (hZ : 1 ≤ Z)
    (hK : (b : ℝ) + |(c : ℝ)| / Z ≤ K) (hJ : (v : ℝ) * Z / H ≤ J) :
    ((row (source v rv c b) m rm).den : ℝ) * (1 + |(source v rv c b : ℝ)| / H) ≤ (1 + J) * K :=
  (economy_raw hm hmv hr hb hr0 hrv hH).trans (raw_le_budget hH hZ hK hJ)

/-- The same input bounds control the global dictionary's physical height. -/
theorem source_height_scaled (hb : 0 < b) (hr0 : 0 ≤ rv) (hrv : rv < (v : ℤ))
    (hH : 0 < H) (hZ : 1 ≤ Z) (hK : (b : ℝ) + |(c : ℝ)| / Z ≤ K) (hJ : (v : ℝ) * Z / H ≤ J) :
    |((source v rv c b).num : ℝ)| ≤ J * H * K ∧ ((source v rv c b).den : ℝ) ≤ K := by
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ
  have hv : (v : ℝ) * Z ≤ J * H := (div_le_iff₀ hH).mp hJ
  obtain ⟨hn, hd⟩ := source_height (c := c) hb hr0 hrv
  have hn' : ((source v rv c b).num.natAbs : ℝ) ≤ ((v * (b + c.natAbs) : ℕ) : ℝ) := by
    exact_mod_cast hn
  simp only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_mul, Nat.cast_add] at hn'
  constructor
  · exact hn'.trans ((rescale (Nat.cast_nonneg v) (Nat.cast_nonneg b) hZ).trans
      (mul_le_mul hv hK (by positivity) ((show 0 ≤ (v : ℝ) * Z by positivity).trans hv)))
  · exact (Nat.cast_le.mpr hd).trans ((le_add_of_nonneg_right (by positivity)).trans hK)

/-- In particular the usual coarse `H³` cutoff suffices once `1≤H`, `J,K≤H`. -/
theorem source_height_cube (hb : 0 < b) (hr0 : 0 ≤ rv) (hrv : rv < (v : ℤ))
    (hH : 1 ≤ H) (hZ : 1 ≤ Z) (hK : (b : ℝ) + |(c : ℝ)| / Z ≤ K) (hJ : (v : ℝ) * Z / H ≤ J)
    (hJH : J ≤ H) (hKH : K ≤ H) :
    |((source v rv c b).num : ℝ)| ≤ H ^ 3 ∧ ((source v rv c b).den : ℝ) ≤ H ^ 3 := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ
  have hK0 : 0 ≤ K := (show 0 ≤ (b : ℝ) + |(c : ℝ)| / Z by positivity).trans hK
  obtain ⟨hn, hd⟩ := source_height_scaled hb hr0 hrv hH0 hZ hK hJ
  constructor
  · refine hn.trans ?_
    calc
      _ ≤ H * H * H := by gcongr
      _ = _ := by ring
  · exact hd.trans (hKH.trans (le_self_pow₀ hH (by decide)))

end Bounds

section Extension

/-- Multiplying the prefix by `g` costs at most `g` in physical economy. -/
theorem row_economy_mul_le (B : ℚ) {m g : ℕ} {rm rT : ℤ} {H : ℝ} (hm : 0 < m)
    (hg : 0 < g) (hr : rT ≡ rm [ZMOD (m : ℤ)]) (hH : 0 < H) :
    ((row B (m*g) rT).den : ℝ) * (1 + |(B : ℝ)| / H) ≤
      (g : ℝ) * (((row B m rm).den : ℝ) * (1 + |(B : ℝ)| / H)) := by
  have hd := Nat.le_of_dvd (Nat.mul_pos (row B m rm).den_pos hg) (row_den_mul_dvd B hm hr)
  calc
    _ ≤ (((row B m rm).den * g : ℕ) : ℝ) * (1 + |(B : ℝ)| / H) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)
    _ = _ := by push_cast; ring

/-- Graph coordinates on a fixed `T=m*g`, as used before varying `P`:
for `A=(B-rT)/T` this bounds `A.den + |A.num|/R` using the physical `B`. -/
theorem row_graph_height (B : ℚ) {T : ℕ} {rT : ℤ} {R : ℝ} (hr0 : 0 ≤ rT)
    (hrt : rT < (T : ℤ)) (hR : 0 < R) :
    ((row B T rT).den : ℝ) + |((row B T rT).num : ℝ)| / R ≤
      ((row B T rT).den : ℝ) * (1 + (|(B : ℝ)| + T) / ((T : ℝ) * R)) := by
  let A := row B T rT
  have hn : (A : ℝ) * A.den = A.num := (eq_div_iff (Nat.cast_ne_zero.mpr A.den_nz)).mp (Rat.cast_def A)
  have habs : |(A.num : ℝ)| = |(B : ℝ) - rT| / T * A.den := by
    rw [← hn, abs_mul, abs_of_nonneg (Nat.cast_nonneg A.den : (0 : ℝ) ≤ A.den)]
    simp [A, row, abs_div]
  have hdisp : |(B : ℝ) - rT| ≤ |(B : ℝ)| + T := by
    have h := abs_sub (B : ℝ) (rT : ℝ)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ rT by exact_mod_cast hr0)] at h
    exact h.trans (add_le_add le_rfl (by exact_mod_cast hrt.le))
  calc
    _ = (A.den : ℝ) * (1 + |(B : ℝ) - rT| / ((T : ℝ) * R)) := by rw [habs]; ring
    _ ≤ _ := by gcongr

end Extension

end Erdos970.SourceLift14
