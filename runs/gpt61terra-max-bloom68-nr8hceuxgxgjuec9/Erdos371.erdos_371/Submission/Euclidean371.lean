import Submission.Unconditional371

/-!
# A Euclidean sign-reversing step for consecutive largest prime factors

This module is independent of `Submission.Spec` and does not prove the density
conjecture.  It records an exact arithmetic descent, including its exceptional
prime-endpoint cases.  `Nat.maxPrimeFac` uses the conventions `P(0)=0` and
`P(1)=1`.
-/

namespace Erdos371Euclidean

/-- The sign of a rise/fall in the largest prime factor of consecutive integers. -/
def comparisonSign (n : ℕ) : ℤ :=
  if Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) then 1 else -1

/-- A prime times a smaller positive factor has that prime as its greatest prime factor. -/
lemma maxPrimeFac_prime_mul_of_lt {r x : ℕ} (hr : r.Prime)
    (hx0 : 0 < x) (hxr : x < r) : Nat.maxPrimeFac (r * x) = r := by
  rw [Nat.maxPrimeFac_mul hr.ne_zero (Nat.ne_of_gt hx0), hr.maxPrimeFac_eq_self,
    max_eq_left]
  exact Nat.maxPrimeFac_le.trans (le_of_lt hxr)

/-- A product of two positive factors smaller than `r` has largest prime factor smaller than `r`. -/
lemma maxPrimeFac_mul_lt {x y r : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxr : x < r) (hyr : y < r) : Nat.maxPrimeFac (x * y) < r := by
  rw [Nat.maxPrimeFac_mul (Nat.ne_of_gt hx) (Nat.ne_of_gt hy)]
  exact max_lt (lt_of_le_of_lt Nat.maxPrimeFac_le hxr)
    (lt_of_le_of_lt Nat.maxPrimeFac_le hyr)

/--
All arithmetic and comparison conclusions of one Euclidean step.  The
arguments `k,d,c,m` are recorded explicitly so the exact identities and
orientation can be used separately.  In particular, the comparison reverses
whenever `c > 0`, including the boundary case `c = a`.
-/
structure EuclideanStep (n p q a b k d c m : ℕ) : Prop where
  p_prime : p.Prime
  q_prime : q.Prime
  q_lt_p : q < p
  a_pos : 0 < a
  a_lt_q : a < q
  q_not_dvd_a : ¬ q ∣ a
  b_pos : 0 < b
  b_lt_p : b < p
  quotient : k = p / q
  remainder : d = p % q
  quotient_pos : 0 < k
  remainder_pos : 0 < d
  remainder_lt : d < q
  p_eq : p = k * q + d
  residual : c = b - k * a
  b_eq : b = k * a + c
  c_le_a : c ≤ a
  zero_residual_iff : c = 0 ↔ n + 1 = p
  full_residual_iff : c = a ↔ n = p
  unit_cofactor_iff : a = 1 ↔ n = p ∨ n + 1 = p
  strict_residual_iff : (0 < c ∧ c < a) ↔ n ≠ p ∧ n + 1 ≠ p
  index : m = n - k * q * a
  index_decomp : n = k * q * a + m
  orientations :
    (n = p * a ∧ n + 1 = q * b ∧ m = d * a ∧ m + 1 = q * c) ∨
    (n = q * b ∧ n + 1 = p * a ∧ m = q * c ∧ m + 1 = d * a)
  product_bound : n + 1 < p * q
  contraction : (k + 1) * m < n
  original_p : Nat.maxPrimeFac (p * a) = p
  original_other_lt : Nat.maxPrimeFac (q * b) < p
  reduced_other_lt : Nat.maxPrimeFac (d * a) < q
  reduced_q : 0 < c → Nat.maxPrimeFac (q * c) = q
  index_pos : 0 < c → 0 < m
  rise_iff_fall : 0 < c →
    (Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ↔
      Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac m)
  fall_iff_rise : 0 < c →
    (Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n ↔
      Nat.maxPrimeFac m < Nat.maxPrimeFac (m + 1))
  sign_flip : 0 < c → comparisonSign n = -comparisonSign m

/--
The exact Euclidean reduction.  Positivity of `b`, nondivisibility of `a`
by `q`, and the product bound are *derived*.  The residual is allowed to be
zero or equal to `a`, and these cases are classified exactly in the result.
-/
theorem euclidean_step {n p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (ha : 0 < a) (haq : a < q)
    (hpair : (n = p * a ∧ n + 1 = q * b) ∨
      (n = q * b ∧ n + 1 = p * a)) :
    EuclideanStep n p q a b (p / q) (p % q)
      (b - (p / q) * a) (n - (p / q) * q * a) := by
  let k := p / q
  let d := p % q
  let c := b - k * a
  let m := n - k * q * a
  change EuclideanStep n p q a b k d c m
  have hqndp : ¬ q ∣ p := by
    intro h
    have heq := (Nat.prime_dvd_prime_iff_eq hq hp).1 h
    omega
  have hqnda : ¬ q ∣ a := Nat.not_dvd_of_pos_of_lt ha haq
  have hkpos : 0 < k := Nat.div_pos (le_of_lt hqp) hq.pos
  have hdpos : 0 < d := by
    have hdne : p % q ≠ 0 := by
      intro h
      exact hqndp (Nat.dvd_of_mod_eq_zero h)
    exact Nat.pos_of_ne_zero hdne
  have hdlt : d < q := Nat.mod_lt p hq.pos
  have hpdecomp : p = k * q + d := by
    dsimp [k, d]
    simpa [Nat.mul_comm] using (Nat.div_add_mod p q).symm
  have hpa_n : p * a ≤ n + 1 := by rcases hpair with h | h <;> omega
  have hqb_n : q * b ≤ n + 1 := by rcases hpair with h | h <;> omega
  have hn_pa : n + 1 ≤ p * a + 1 := by rcases hpair with h | h <;> omega
  have hpa_qb : p * a ≤ q * b + 1 := by rcases hpair with h | h <;> omega
  have hp_le_pa : p ≤ p * a := Nat.le_mul_of_pos_right p ha
  have hqbpos : 0 < q * b := by have := hp.two_le; omega
  have hbpos : 0 < b := Nat.pos_of_mul_pos_left hqbpos
  have hpqbound : n + 1 < p * q := by
    have h := Nat.mul_le_mul_left p (show a + 1 ≤ q by omega)
    simp only [Nat.mul_add, Nat.mul_one] at h
    have := hp.two_le
    omega
  have hblt : b < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    calc
      q * b ≤ n + 1 := hqb_n
      _ < p * q := hpqbound
      _ = q * p := by ac_rfl
  have hpa_eq : p * a = k * q * a + d * a := by rw [hpdecomp]; ring
  have hdapos : 0 < d * a := Nat.mul_pos hdpos ha
  have hbge : k * a ≤ b := by
    apply Nat.le_of_mul_le_mul_left (c := q) (hc := hq.pos)
    have hbase : q * (k * a) = k * q * a := by ring
    rw [hbase]
    omega
  have hb_eq : b = k * a + c := by dsimp [c]; omega
  have hqb_eq : q * b = k * q * a + q * c := by rw [hb_eq]; ring
  have hbase_le : k * q * a ≤ n := by rcases hpair with h | h <;> omega
  have hn_eq : n = k * q * a + m := by dsimp [m]; omega
  have hred :
      (n = p * a ∧ n + 1 = q * b ∧ m = d * a ∧ m + 1 = q * c) ∨
      (n = q * b ∧ n + 1 = p * a ∧ m = q * c ∧ m + 1 = d * a) := by
    rcases hpair with ⟨hn, hs⟩ | ⟨hn, hs⟩
    · left; refine ⟨hn, hs, ?_, ?_⟩ <;> omega
    · right; refine ⟨hn, hs, ?_, ?_⟩ <;> omega
  have hqc_da : q * c ≤ d * a + 1 := by rcases hred with h | h <;> omega
  have h_da1_qa : d * a + 1 ≤ q * a := by
    have h := Nat.mul_le_mul_right a (show d + 1 ≤ q by omega)
    simp only [Nat.add_mul, Nat.one_mul] at h
    omega
  have hcle : c ≤ a := by
    apply Nat.le_of_mul_le_mul_left (c := q) (hc := hq.pos)
    omega
  have hdaq : d * a < q * a := Nat.mul_lt_mul_of_pos_right hdlt ha
  have hmle : m ≤ d * a := by rcases hred with h | h <;> omega
  have hmlt : m < q * a := lt_of_le_of_lt hmle hdaq
  have hmult : k * m < k * q * a := by
    simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left hmlt hkpos
  have hcontract : (k + 1) * m < n := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hzero_aone (hc : c = 0) : a = 1 := by
    have hqc : q * c = 0 := by simp [hc]
    rcases hred with ⟨_, _, _, hlast⟩ | ⟨_, _, hm, hs⟩
    · omega
    · have hda1 : d * a = 1 := by omega
      have hle : a ≤ d * a := Nat.le_mul_of_pos_left a hdpos
      omega
  have hzero_fwd (hc : c = 0) : n + 1 = p := by
    have ha1 := hzero_aone hc
    rcases hred with ⟨_, _, _, hlast⟩ | ⟨_, hs, _, _⟩
    · simp [hc] at hlast
    · simpa [ha1] using hs
  have hzero_rev (hs : n + 1 = p) : c = 0 := by
    rcases hred with ⟨_, hqside, _, _⟩ | ⟨_, hpside, hm, hm1⟩
    · have hdvd : q ∣ p := ⟨b, by omega⟩
      exact False.elim (hqndp hdvd)
    · have hpa : p * a = p := by omega
      have ha1 : a = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hpa)
      rw [ha1, Nat.mul_one] at hm1
      have hqclt : q * c < q := by omega
      by_contra hc
      have hcpos : 0 < c := Nat.pos_of_ne_zero hc
      have hqle : q ≤ q * c := Nat.le_mul_of_pos_right q hcpos
      omega
  have hfull_aone (hc : c = a) : a = 1 := by
    have hdalqc : d * a < q * c := by simpa [hc] using hdaq
    have hle := Nat.mul_le_mul_right a (show d + 1 ≤ q by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hle
    rcases hred with ⟨_, _, hm, hs⟩ | ⟨_, _, hm, hs⟩
    · rw [hc] at hs
      omega
    · omega
  have hfull_fwd (hc : c = a) : n = p := by
    have ha1 := hfull_aone hc
    have hdalqc : d * a < q * c := by simpa [hc] using hdaq
    rcases hred with ⟨hn, _, _, _⟩ | ⟨_, _, hm, hs⟩
    · simpa [ha1] using hn
    · omega
  have hfull_rev (hn : n = p) : c = a := by
    rcases hred with ⟨hpside, _, _, _⟩ | ⟨hqside, _, _, _⟩
    · have hpa : p * a = p := by omega
      have ha1 : a = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hpa)
      have hcz : c ≠ 0 := by
        intro hc
        have hs := hzero_fwd hc
        omega
      omega
    · have hdvd : q ∣ p := ⟨b, by omega⟩
      exact False.elim (hqndp hdvd)
  have hzero_iff : c = 0 ↔ n + 1 = p := ⟨hzero_fwd, hzero_rev⟩
  have hfull_iff : c = a ↔ n = p := ⟨hfull_fwd, hfull_rev⟩
  have haone_iff : a = 1 ↔ n = p ∨ n + 1 = p := by
    constructor
    · intro ha1
      by_cases hc : c = 0
      · exact Or.inr (hzero_fwd hc)
      · have hca : c = a := by omega
        exact Or.inl (hfull_fwd hca)
    · rintro (hn | hs)
      · exact hfull_aone (hfull_rev hn)
      · exact hzero_aone (hzero_rev hs)
  have hstrict : (0 < c ∧ c < a) ↔ n ≠ p ∧ n + 1 ≠ p := by
    constructor
    · rintro ⟨hc0, hca⟩
      constructor
      · intro hn; have := hfull_rev hn; omega
      · intro hn; have := hzero_rev hn; omega
    · rintro ⟨hn, hs⟩
      have hc0 : c ≠ 0 := by intro hc; exact hs (hzero_fwd hc)
      have hca : c ≠ a := by intro hc; exact hn (hfull_fwd hc)
      omega
  have hpmax : Nat.maxPrimeFac (p * a) = p :=
    maxPrimeFac_prime_mul_of_lt hp ha (lt_trans haq hqp)
  have hqbmax : Nat.maxPrimeFac (q * b) < p :=
    maxPrimeFac_mul_lt hq.pos hbpos hqp hblt
  have hdamax : Nat.maxPrimeFac (d * a) < q :=
    maxPrimeFac_mul_lt hdpos ha hdlt haq
  have hconclusions (hc : 0 < c) :
      Nat.maxPrimeFac (q * c) = q ∧ 0 < m ∧
      (Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ↔
        Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac m) ∧
      (Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n ↔
        Nat.maxPrimeFac m < Nat.maxPrimeFac (m + 1)) ∧
      comparisonSign n = -comparisonSign m := by
    have hcq : c < q := lt_of_le_of_lt hcle haq
    have hqcmax : Nat.maxPrimeFac (q * c) = q := maxPrimeFac_prime_mul_of_lt hq hc hcq
    have hqcpos : 0 < q * c := Nat.mul_pos hq.pos hc
    have hmpos : 0 < m := by rcases hred with h | h <;> omega
    have horig : Nat.maxPrimeFac (q * b) < Nat.maxPrimeFac (p * a) := by
      rw [hpmax]; exact hqbmax
    have hsmall : Nat.maxPrimeFac (d * a) < Nat.maxPrimeFac (q * c) := by
      rw [hqcmax]; exact hdamax
    have hflip1 : Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ↔
        Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac m := by
      rcases hred with ⟨hn, hs, hm, hm1⟩ | ⟨hn, hs, hm, hm1⟩
      · rw [hs, hn, hm1, hm]; omega
      · rw [hs, hn, hm1, hm]; omega
    have hflip2 : Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n ↔
        Nat.maxPrimeFac m < Nat.maxPrimeFac (m + 1) := by
      have hnne := Erdos371Aux.maxPrimeFac_succ_ne n
      have hmne := Erdos371Aux.maxPrimeFac_succ_ne m
      omega
    have hsign : comparisonSign n = -comparisonSign m := by
      unfold comparisonSign
      by_cases hn : Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)
      · have hmfall := hflip1.mp hn
        have hmnot : ¬ Nat.maxPrimeFac m < Nat.maxPrimeFac (m + 1) := by omega
        simp [hn, hmnot]
      · have hnr : Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n := by
          have hnne := Erdos371Aux.maxPrimeFac_succ_ne n
          omega
        have hmr := hflip2.mp hnr
        simp [hn, hmr]
    exact ⟨hqcmax, hmpos, hflip1, hflip2, hsign⟩
  refine
    { p_prime := hp
      q_prime := hq
      q_lt_p := hqp
      a_pos := ha
      a_lt_q := haq
      q_not_dvd_a := hqnda
      b_pos := hbpos
      b_lt_p := hblt
      quotient := rfl
      remainder := rfl
      quotient_pos := hkpos
      remainder_pos := hdpos
      remainder_lt := hdlt
      p_eq := hpdecomp
      residual := rfl
      b_eq := hb_eq
      c_le_a := hcle
      zero_residual_iff := hzero_iff
      full_residual_iff := hfull_iff
      unit_cofactor_iff := haone_iff
      strict_residual_iff := hstrict
      index := rfl
      index_decomp := hn_eq
      orientations := hred
      product_bound := hpqbound
      contraction := hcontract
      original_p := hpmax
      original_other_lt := hqbmax
      reduced_other_lt := hdamax
      reduced_q := fun hc => (hconclusions hc).1
      index_pos := fun hc => (hconclusions hc).2.1
      rise_iff_fall := fun hc => (hconclusions hc).2.2.1
      fall_iff_rise := fun hc => (hconclusions hc).2.2.2.1
      sign_flip := fun hc => (hconclusions hc).2.2.2.2 }

/--
Version with an explicitly supplied residual and an unoriented consecutive
pair.  In particular, the hypotheses `0 < c` and `c < a` in the requested
arithmetic lemma may be used directly, but are not required to construct the
step.  The index is exactly the smaller member of the original pair.
-/
theorem consecutive_factor_step {p q a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (ha : 0 < a) (haq : a < q) (hb : b = (p / q) * a + c)
    (hconsecutive : p * a = q * b + 1 ∨ q * b = p * a + 1) :
    EuclideanStep (min (p * a) (q * b)) p q a b (p / q) (p % q) c
      (min (p * a) (q * b) - (p / q) * q * a) := by
  let n := min (p * a) (q * b)
  have hpair : (n = p * a ∧ n + 1 = q * b) ∨
      (n = q * b ∧ n + 1 = p * a) := by
    rcases hconsecutive with h | h
    · right
      have hn : n = q * b := min_eq_right (by omega)
      exact ⟨hn, by omega⟩
    · left
      have hn : n = p * a := min_eq_left (by omega)
      exact ⟨hn, by omega⟩
  have hc : b - (p / q) * a = c := by omega
  simpa only [hc] using euclidean_step hp hq hqp ha haq hpair

/-- The descended index is strictly less than half the old index, even if it is zero. -/
theorem EuclideanStep.twice_index_lt {n p q a b k d c m : ℕ}
    (h : EuclideanStep n p q a b k d c m) : 2 * m < n := by
  have hle : 2 * m ≤ (k + 1) * m :=
    Nat.mul_le_mul_right m (by have := h.quotient_pos; omega)
  exact lt_of_le_of_lt hle h.contraction

/-- The original and reduced consecutive pairs have the same arithmetic orientation. -/
theorem EuclideanStep.corresponding_consecutive {n p q a b k d c m : ℕ}
    (h : EuclideanStep n p q a b k d c m) :
    (p * a = q * b + 1 ∧ d * a = q * c + 1) ∨
      (q * b = p * a + 1 ∧ q * c = d * a + 1) := by
  rcases h.orientations with hleft | hright
  · right; omega
  · left; omega

/--
An explicit statement of the sign-flipping arithmetic lemma.  The requested
assumptions `q ∤ a`, `0 < b`, and `c < a` are not all needed: the first two
are derived, and `c ≤ a` suffices.  The precise condition for strictness is
also stated.  `n` is the lower member of the original pair.
-/
theorem consecutive_factor_sign_flip {p q a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (ha : 0 < a) (haq : a < q) (hb : b = (p / q) * a + c)
    (hc : 0 < c)
    (hconsecutive : p * a = q * b + 1 ∨ q * b = p * a + 1) :
    let n := min (p * a) (q * b)
    let m := n - (p / q) * q * a
    p = (p / q) * q + p % q ∧ 0 < p / q ∧ 0 < p % q ∧ p % q < q ∧
    ¬ q ∣ a ∧ 0 < b ∧ b < p ∧ c ≤ a ∧ c < q ∧ (c < a ↔ n ≠ p) ∧
    ((p * a = q * b + 1 ∧ (p % q) * a = q * c + 1) ∨
      (q * b = p * a + 1 ∧ q * c = (p % q) * a + 1)) ∧
    ((n = p * a ∧ n + 1 = q * b ∧ m = (p % q) * a ∧ m + 1 = q * c) ∨
      (n = q * b ∧ n + 1 = p * a ∧ m = q * c ∧ m + 1 = (p % q) * a)) ∧
    n = (p / q) * q * a + m ∧ 0 < m ∧ ((p / q) + 1) * m < n ∧ 2 * m < n ∧
    Nat.maxPrimeFac (p * a) = p ∧ Nat.maxPrimeFac (q * b) < p ∧
    Nat.maxPrimeFac ((p % q) * a) < q ∧ Nat.maxPrimeFac (q * c) = q ∧
    (Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ↔
      Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac m) ∧
    (Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n ↔
      Nat.maxPrimeFac m < Nat.maxPrimeFac (m + 1)) ∧
    comparisonSign n = -comparisonSign m := by
  dsimp only
  have h := consecutive_factor_step hp hq hqp ha haq hb hconsecutive
  have hcq : c < q := lt_of_le_of_lt h.c_le_a haq
  have hstrict : c < a ↔ min (p * a) (q * b) ≠ p := by
    constructor
    · intro hca hn
      have heq := h.full_residual_iff.mpr hn
      omega
    · intro hn
      have hne : c ≠ a := by intro heq; exact hn (h.full_residual_iff.mp heq)
      have hle := h.c_le_a
      omega
  exact ⟨h.p_eq, h.quotient_pos, h.remainder_pos, h.remainder_lt,
    h.q_not_dvd_a, h.b_pos, h.b_lt_p, h.c_le_a, hcq, hstrict,
    h.corresponding_consecutive, h.orientations, h.index_decomp, h.index_pos hc, h.contraction,
    h.twice_index_lt, h.original_p, h.original_other_lt, h.reduced_other_lt,
    h.reduced_q hc, h.rise_iff_fall hc, h.fall_iff_rise hc, h.sign_flip hc⟩

/-- The `p`-side is indeed the larger greatest prime factor of the original pair. -/
theorem EuclideanStep.original_max {n p q a b k d c m : ℕ}
    (h : EuclideanStep n p q a b k d c m) :
    p = max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)) := by
  rcases h.orientations with ⟨hn, hs, _, _⟩ | ⟨hn, hs, _, _⟩
  · rw [hs, hn, h.original_p, max_eq_left h.original_other_lt.le]
  · rw [hs, hn, h.original_p, max_eq_right h.original_other_lt.le]

/-- The other original side carries the smaller of the two greatest prime factors. -/
theorem EuclideanStep.original_other_eq_min {n p q a b k d c m : ℕ}
    (h : EuclideanStep n p q a b k d c m) :
    Nat.maxPrimeFac (q * b) = min (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)) := by
  rcases h.orientations with ⟨hn, hs, _, _⟩ | ⟨hn, hs, _, _⟩
  · rw [hs, hn, h.original_p, min_eq_right h.original_other_lt.le]
  · rw [hs, hn, h.original_p, min_eq_left h.original_other_lt.le]

/-- The excluded zero residual occurs exactly when the successor is prime. -/
theorem EuclideanStep.zero_residual_iff_successor_prime {n p q a b k d c m : ℕ}
    (h : EuclideanStep n p q a b k d c m) : c = 0 ↔ (n + 1).Prime := by
  constructor
  · intro hc
    rw [h.zero_residual_iff.mp hc]
    exact h.p_prime
  · intro hsprime
    have hsucc : Nat.maxPrimeFac (n + 1) = n + 1 := hsprime.maxPrimeFac_eq_self
    have hleft : Nat.maxPrimeFac n ≤ Nat.maxPrimeFac (n + 1) := by
      have hn : Nat.maxPrimeFac n ≤ n := Nat.maxPrimeFac_le
      omega
    have heq : n + 1 = p := by
      rw [h.original_max, max_eq_right hleft, hsucc]
    exact h.zero_residual_iff.mpr heq

/-- The exact condition for the requested `1 ≤ c < a`. -/
theorem EuclideanStep.strict_residual_iff_prime_exclusions {n p q a b k d c m : ℕ}
    (h : EuclideanStep n p q a b k d c m) :
    (0 < c ∧ c < a) ↔ n ≠ p ∧ ¬ (n + 1).Prime := by
  constructor
  · intro hc
    have hn := h.strict_residual_iff.mp hc
    refine ⟨hn.1, ?_⟩
    intro hsprime
    have hz := h.zero_residual_iff_successor_prime.mpr hsprime
    omega
  · rintro ⟨hn, hsprime⟩
    have hs : n + 1 ≠ p := by
      intro heq
      apply hsprime
      rw [heq]
      exact h.p_prime
    exact h.strict_residual_iff.mpr ⟨hn, hs⟩

/-- At the zero-residual endpoint the descended index is zero and both signs are `+1`. -/
theorem EuclideanStep.zero_residual_exception {n p q a b k d c m : ℕ}
    (h : EuclideanStep n p q a b k d c m) (hc : c = 0) :
    m = 0 ∧ n + 1 = p ∧ comparisonSign n = 1 ∧ comparisonSign m = 1 := by
  have hnprime := h.zero_residual_iff.mp hc
  rcases h.orientations with ⟨_, _, _, hm1⟩ | ⟨hn, hs, hm, _⟩
  · simp [hc] at hm1
  · have hm0 : m = 0 := by simpa [hc] using hm
    have hnrise : Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) := by
      rw [hs, hn, h.original_p]
      exact h.original_other_lt
    refine ⟨hm0, hnprime, ?_, ?_⟩
    · simp [comparisonSign, hnrise]
    · simp [comparisonSign, hm0, Nat.maxPrimeFac_zero, Nat.maxPrimeFac_one]

/-- A divisor of a positive number below `r*s` has positive cofactor below `s`. -/
lemma divisor_cofactor_lt {x r s : ℕ} (hx : 0 < x) (hbound : x < r * s)
    (hdiv : r ∣ x) : ∃ t, x = r * t ∧ 0 < t ∧ t < s := by
  obtain ⟨t, ht⟩ := hdiv
  refine ⟨t, ht, ?_, ?_⟩
  · have hpos : 0 < r * t := by omega
    exact Nat.pos_of_mul_pos_left hpos
  · apply Nat.lt_of_mul_lt_mul_left (a := r)
    omega

/--
If distinct primes `p>q` divide the product of two positive numbers, `p`
divides the first, and both numbers are below `p*q`, then `q` divides the
opposite number.  The corresponding cofactors are automatically below the
opposite primes.
-/
theorem opposite_factorization_of_bound {x y p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hx : 0 < x) (hy : 0 < y)
    (hxbound : x < p * q) (hybound : y < p * q)
    (hpx : p ∣ x) (hqxy : q ∣ x * y) :
    ∃ a b, 0 < a ∧ a < q ∧ ¬ q ∣ a ∧ 0 < b ∧ b < p ∧
      x = p * a ∧ y = q * b := by
  obtain ⟨a, hxa, ha, haq⟩ := divisor_cofactor_lt hx hxbound hpx
  have hqnp : ¬ q ∣ p := by
    intro hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    omega
  have hqna : ¬ q ∣ a := Nat.not_dvd_of_pos_of_lt ha haq
  have hqnx : ¬ q ∣ x := by rw [hxa]; exact hq.not_dvd_mul hqnp hqna
  have hqy : q ∣ y := (hq.dvd_mul.mp hqxy).resolve_left hqnx
  have hybound' : y < q * p := by simpa [Nat.mul_comm] using hybound
  obtain ⟨b, hyb, hb, hbp⟩ := divisor_cofactor_lt hy hybound' hqy
  exact ⟨a, b, ha, haq, hqna, hb, hbp, hxa, hyb⟩

/--
Derive the required prime and cofactor hypotheses from the maximum-prime
choice and the product bound.  The extra divisibility states only that `q`
is a prime divisor of the original pair; it cannot follow from the size bound
alone.  The bound forces it onto the side opposite `p`.
-/
theorem factors_from_maximal_prime {n p q : ℕ}
    (hp : p = max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)))
    (hq : q.Prime) (hqp : q < p) (hqpair : q ∣ n * (n + 1))
    (hbound : n + 1 < p * q) :
    ∃ a b, p.Prime ∧ 0 < a ∧ a < q ∧ ¬ q ∣ a ∧ 0 < b ∧ b < p ∧
      ((n = p * a ∧ n + 1 = q * b) ∨ (n = q * b ∧ n + 1 = p * a)) := by
  have hp_le : p ≤ n + 1 := by
    rw [hp]
    apply max_le
    · have hn : Nat.maxPrimeFac n ≤ n := Nat.maxPrimeFac_le
      omega
    · exact Nat.maxPrimeFac_le
  have hn2 : 2 ≤ n := by have := hq.two_le; omega
  have hpnprime : (Nat.maxPrimeFac n).Prime :=
    Nat.prime_maxPrimeFac_of_one_lt n (by omega)
  have hsprime : (Nat.maxPrimeFac (n + 1)).Prime :=
    Nat.prime_maxPrimeFac_of_one_lt (n + 1) (by omega)
  have hpdata : (p.Prime ∧ p ∣ n) ∨ (p.Prime ∧ p ∣ n + 1) := by
    by_cases h : Nat.maxPrimeFac (n + 1) ≤ Nat.maxPrimeFac n
    · have hp' : p = Nat.maxPrimeFac n := by simpa [max_eq_left h] using hp
      left
      rw [hp']
      exact ⟨hpnprime, Nat.maxPrimeFac_dvd⟩
    · have hle : Nat.maxPrimeFac n ≤ Nat.maxPrimeFac (n + 1) := by omega
      have hp' : p = Nat.maxPrimeFac (n + 1) := by simpa [max_eq_right hle] using hp
      right
      rw [hp']
      exact ⟨hsprime, Nat.maxPrimeFac_dvd⟩
  have hnbound : n < p * q := by omega
  rcases hpdata with ⟨hpp, hpn⟩ | ⟨hpp, hps⟩
  · obtain ⟨a, b, ha, haq, hqna, hb, hbp, hna, hsb⟩ :=
      opposite_factorization_of_bound hpp hq hqp (by omega) (by omega)
        hnbound hbound hpn hqpair
    exact ⟨a, b, hpp, ha, haq, hqna, hb, hbp, Or.inl ⟨hna, hsb⟩⟩
  · have hqpair' : q ∣ (n + 1) * n := by simpa [Nat.mul_comm] using hqpair
    obtain ⟨a, b, ha, haq, hqna, hb, hbp, hsa, hnb⟩ :=
      opposite_factorization_of_bound hpp hq hqp (by omega) (by omega)
        hbound hnbound hps hqpair'
    exact ⟨a, b, hpp, ha, haq, hqna, hb, hbp, Or.inr ⟨hnb, hsa⟩⟩

/--
The full exact descent follows from the maximal-prime and product hypotheses,
for any smaller prime `q` dividing the pair.  No additional cofactor,
orientation, residual, or primality assumptions are made.
-/
theorem maximal_prime_descent {n p q : ℕ}
    (hp : p = max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)))
    (hq : q.Prime) (hqp : q < p) (hqpair : q ∣ n * (n + 1))
    (hbound : n + 1 < p * q) :
    ∃ a b, EuclideanStep n p q a b (p / q) (p % q)
      (b - (p / q) * a) (n - (p / q) * q * a) := by
  obtain ⟨a, b, hpp, ha, haq, _, _, _, hpair⟩ :=
    factors_from_maximal_prime hp hq hqp hqpair hbound
  exact ⟨a, b, euclidean_step hpp hq hqp ha haq hpair⟩

/-- The sign-reversing conclusion for any admissible smaller prime factor `q`. -/
theorem maximal_prime_sign_reversing_descent {n p q : ℕ}
    (hp : p = max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)))
    (hq : q.Prime) (hqp : q < p) (hqpair : q ∣ n * (n + 1))
    (hbound : n + 1 < p * q) (hsucc : ¬ (n + 1).Prime) :
    ∃ a b m, EuclideanStep n p q a b (p / q) (p % q)
      (b - (p / q) * a) m ∧
      m = n - (p / q) * q * a ∧ 0 < m ∧
      ((p / q) + 1) * m < n ∧ 2 * m < n ∧
      comparisonSign n = -comparisonSign m := by
  obtain ⟨a, b, h⟩ := maximal_prime_descent hp hq hqp hqpair hbound
  have hc : 0 < b - (p / q) * a := by
    have hcne : b - (p / q) * a ≠ 0 := by
      intro hc0
      exact hsucc (h.zero_residual_iff_successor_prime.mp hc0)
    omega
  exact ⟨a, b, n - (p / q) * q * a, h, rfl, h.index_pos hc,
    h.contraction, h.twice_index_lt, h.sign_flip hc⟩

/--
Take `p` and `q` to be respectively the maximum and minimum of the two
consecutive largest prime factors.  The single strict product bound derives
all the other hypotheses, including primality, `q < p`, and divisibility.
-/
theorem canonical_maximal_prime_descent {n : ℕ}
    (hbound : n + 1 <
      max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)) *
      min (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))) :
    let p := max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
    let q := min (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
    ∃ a b, EuclideanStep n p q a b (p / q) (p % q)
      (b - (p / q) * a) (n - (p / q) * q * a) := by
  let p := max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
  let q := min (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
  change ∃ a b, EuclideanStep n p q a b (p / q) (p % q)
    (b - (p / q) * a) (n - (p / q) * q * a)
  have hprod : n + 1 < p * q := hbound
  have hp_le : p ≤ n + 1 := by
    dsimp [p]
    apply max_le
    · have hn : Nat.maxPrimeFac n ≤ n := Nat.maxPrimeFac_le
      omega
    · exact Nat.maxPrimeFac_le
  have hqgt : 1 < q := by
    by_contra hqnot
    have hqle : q ≤ 1 := by omega
    have hprod_le : p * q ≤ p := by
      simpa using Nat.mul_le_mul_left p hqle
    omega
  have hqleft : q ≤ Nat.maxPrimeFac n := min_le_left _ _
  have hqright : q ≤ Nat.maxPrimeFac (n + 1) := min_le_right _ _
  have hn2 : 1 < n := (Nat.one_lt_maxPrimeFac_iff n).mp (by omega)
  have hp0 : (Nat.maxPrimeFac n).Prime := Nat.prime_maxPrimeFac_of_one_lt n hn2
  have hp1 : (Nat.maxPrimeFac (n + 1)).Prime :=
    Nat.prime_maxPrimeFac_of_one_lt (n + 1) (by omega)
  have hne := Erdos371Aux.maxPrimeFac_succ_ne n
  have hqdata : q.Prime ∧ q < p ∧ q ∣ n * (n + 1) := by
    by_cases h : Nat.maxPrimeFac n ≤ Nat.maxPrimeFac (n + 1)
    · have hlt : Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) := by omega
      have hqeq : q = Nat.maxPrimeFac n := min_eq_left h
      have hpeq : p = Nat.maxPrimeFac (n + 1) := max_eq_right h
      refine ⟨?_, ?_, ?_⟩
      · simpa [hqeq] using hp0
      · omega
      · rw [hqeq]
        exact dvd_mul_of_dvd_left (Nat.maxPrimeFac_dvd : Nat.maxPrimeFac n ∣ n) (n + 1)
    · have hlt : Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n := by omega
      have hqeq : q = Nat.maxPrimeFac (n + 1) := min_eq_right hlt.le
      have hpeq : p = Nat.maxPrimeFac n := max_eq_left hlt.le
      refine ⟨?_, ?_, ?_⟩
      · simpa [hqeq] using hp1
      · omega
      · rw [hqeq]
        exact dvd_mul_of_dvd_right
          (Nat.maxPrimeFac_dvd : Nat.maxPrimeFac (n + 1) ∣ n + 1) n
  exact maximal_prime_descent rfl hqdata.1 hqdata.2.1 hqdata.2.2 hprod

/--
An expanded form of the canonical descent, without an opaque auxiliary
predicate and with the strict-residual boundary stated as an equivalence.
The product bound is its only hypothesis; the sign-reversal conclusion is
conditional precisely on the residual being positive.
-/
theorem canonical_explicit_descent {n : ℕ}
    (hbound : n + 1 <
      max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)) *
      min (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))) :
    let p := max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
    let q := min (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
    ∃ a b c m, p.Prime ∧ q.Prime ∧ q < p ∧
      0 < a ∧ a < q ∧ ¬ q ∣ a ∧ 0 < b ∧ b < p ∧
      0 < p / q ∧ 0 < p % q ∧ p % q < q ∧ p = (p / q) * q + p % q ∧
      c = b - (p / q) * a ∧ b = (p / q) * a + c ∧ c ≤ a ∧ c < q ∧
      (c = 0 ↔ n + 1 = p) ∧ (c = 0 ↔ (n + 1).Prime) ∧ (c = a ↔ n = p) ∧
      ((0 < c ∧ c < a) ↔ n ≠ p ∧ ¬ (n + 1).Prime) ∧
      m = n - (p / q) * q * a ∧ n = (p / q) * q * a + m ∧
      ((p / q) + 1) * m < n ∧ 2 * m < n ∧
      ((p * a = q * b + 1 ∧ (p % q) * a = q * c + 1) ∨
        (q * b = p * a + 1 ∧ q * c = (p % q) * a + 1)) ∧
      ((n = p * a ∧ n + 1 = q * b ∧ m = (p % q) * a ∧ m + 1 = q * c) ∨
        (n = q * b ∧ n + 1 = p * a ∧ m = q * c ∧ m + 1 = (p % q) * a)) ∧
      Nat.maxPrimeFac (p * a) = p ∧ Nat.maxPrimeFac (q * b) = q ∧
      Nat.maxPrimeFac (q * b) < p ∧ Nat.maxPrimeFac ((p % q) * a) < q ∧
      (0 < c → 0 < m ∧ Nat.maxPrimeFac (q * c) = q ∧
        (Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ↔
          Nat.maxPrimeFac (m + 1) < Nat.maxPrimeFac m) ∧
        (Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n ↔
          Nat.maxPrimeFac m < Nat.maxPrimeFac (m + 1)) ∧
        comparisonSign n = -comparisonSign m) := by
  let p := max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
  let q := min (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
  obtain ⟨a, b, h⟩ := canonical_maximal_prime_descent hbound
  let c := b - (p / q) * a
  let m := n - (p / q) * q * a
  have hcq : c < q := lt_of_le_of_lt h.c_le_a h.a_lt_q
  refine ⟨a, b, c, m, h.p_prime, h.q_prime, h.q_lt_p,
    h.a_pos, h.a_lt_q, h.q_not_dvd_a, h.b_pos, h.b_lt_p,
    h.quotient_pos, h.remainder_pos, h.remainder_lt, h.p_eq,
    rfl, h.b_eq, h.c_le_a, hcq,
    h.zero_residual_iff, h.zero_residual_iff_successor_prime, h.full_residual_iff,
    h.strict_residual_iff_prime_exclusions, rfl, h.index_decomp,
    h.contraction, h.twice_index_lt, h.corresponding_consecutive, h.orientations,
    h.original_p, h.original_other_eq_min, h.original_other_lt, h.reduced_other_lt, ?_⟩
  intro hc
  exact ⟨h.index_pos hc, h.reduced_q hc, h.rise_iff_fall hc,
    h.fall_iff_rise hc, h.sign_flip hc⟩

/--
The requested strict residual bounds follow once the two exactly identified
prime-side endpoints are excluded.  The corresponding `EuclideanStep` also
contains all the original and reduced factor and sign conclusions.
-/
theorem canonical_strict_residual_descent {n : ℕ}
    (hbound : n + 1 <
      max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)) *
      min (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)))
    (hleft : n ≠ max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)))
    (hsucc : ¬ (n + 1).Prime) :
    let p := max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
    let q := min (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
    ∃ a b, 0 < b - (p / q) * a ∧ b - (p / q) * a < a ∧
      EuclideanStep n p q a b (p / q) (p % q)
        (b - (p / q) * a) (n - (p / q) * q * a) := by
  obtain ⟨a, b, h⟩ := canonical_maximal_prime_descent hbound
  have hc := h.strict_residual_iff_prime_exclusions.mpr ⟨hleft, hsucc⟩
  exact ⟨a, b, hc.1, hc.2, h⟩

/--
A nonprime successor is exactly the nonzero-residual case.  It yields a
positive sign-reversing index `m`, with the exact subtraction and the strong
contraction `2*m<n`, from the single canonical product bound.
-/
theorem canonical_sign_reversing_descent {n : ℕ}
    (hbound : n + 1 <
      max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)) *
      min (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)))
    (hsucc : ¬ (n + 1).Prime) :
    let p := max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
    let q := min (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
    ∃ a b m, EuclideanStep n p q a b (p / q) (p % q)
      (b - (p / q) * a) m ∧
      m = n - (p / q) * q * a ∧ 0 < m ∧
      ((p / q) + 1) * m < n ∧ 2 * m < n ∧
      comparisonSign n = -comparisonSign m := by
  let p := max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
  let q := min (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1))
  change ∃ a b m, EuclideanStep n p q a b (p / q) (p % q)
    (b - (p / q) * a) m ∧
    m = n - (p / q) * q * a ∧ 0 < m ∧
    ((p / q) + 1) * m < n ∧ 2 * m < n ∧
    comparisonSign n = -comparisonSign m
  obtain ⟨a, b, h⟩ := canonical_maximal_prime_descent hbound
  have hc : 0 < b - (p / q) * a := by
    have hcne : b - (p / q) * a ≠ 0 := by
      intro hc0
      exact hsucc (h.zero_residual_iff_successor_prime.mp hc0)
    omega
  exact ⟨a, b, n - (p / q) * q * a, h, rfl,
    h.index_pos hc, h.contraction, h.twice_index_lt, h.sign_flip hc⟩

/-- If `c=a`, then `a=c=1` and the `p`-side is the prime left endpoint.
Unlike the zero-residual case, the sign still reverses. -/
theorem EuclideanStep.full_residual_boundary {n p q a b k d c m : ℕ}
    (h : EuclideanStep n p q a b k d c m) (hc : c = a) :
    a = 1 ∧ c = 1 ∧ n = p ∧ d + 1 = q ∧
      comparisonSign n = -comparisonSign m := by
  have hn : n = p := h.full_residual_iff.mp hc
  have ha : a = 1 := h.unit_cofactor_iff.mpr (Or.inl hn)
  have hc1 : c = 1 := by omega
  have hd : d + 1 = q := by
    rcases h.orientations with ⟨hn', hs', hm, hm1⟩ | ⟨hn', hs', hm, hm1⟩
    · simp only [ha, hc1, Nat.mul_one] at hm hm1
      omega
    · simp only [ha, Nat.mul_one] at hs'
      omega
  exact ⟨ha, hc1, hn, hd, h.sign_flip (by omega)⟩

/-- `q` must divide the pair; the product bound and the maximality of `p` alone do not imply it. -/
theorem arbitrary_smaller_prime_counterexample :
    5 = max (Nat.maxPrimeFac 4) (Nat.maxPrimeFac 5) ∧
    Nat.Prime 5 ∧ Nat.Prime 3 ∧ 3 < 5 ∧ 4 + 1 < 5 * 3 ∧
    ¬ 3 ∣ 4 * (4 + 1) := by
  have h4 : Nat.maxPrimeFac 4 = 2 := by
    have h := Nat.maxPrimeFac_mul (by decide : 2 ≠ 0) (by decide : 2 ≠ 0)
    norm_num [Nat.prime_two.maxPrimeFac_eq_self] at h ⊢
    exact h
  have h5 : Nat.maxPrimeFac 5 = 5 := by norm_num
  norm_num [h4, h5]

/-- The admissible prime `q` need not itself be the greatest factor of the other side. -/
theorem nonmaximal_other_prime_example :
    EuclideanStep 77 13 7 6 11 1 6 5 35 ∧
    Nat.maxPrimeFac 77 = 11 ∧ 7 < Nat.maxPrimeFac 77 := by
  have hp7 : Nat.maxPrimeFac 7 = 7 := by norm_num
  have hp11 : Nat.maxPrimeFac 11 = 11 := by norm_num
  have hp77 : Nat.maxPrimeFac 77 = 11 := by
    have h := Nat.maxPrimeFac_mul (by decide : 7 ≠ 0) (by decide : 11 ≠ 0)
    norm_num [hp7, hp11] at h ⊢
    exact h
  refine ⟨?_, hp77, by norm_num [hp77]⟩
  simpa using (euclidean_step (n := 77) (p := 13) (q := 7) (a := 6) (b := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num⟩))

/-- `c=a` really occurs under the canonical product bound: `(n,n+1)=(5,6)`. -/
theorem full_residual_example :
    EuclideanStep 5 5 3 1 2 1 2 1 2 ∧
    5 = max (Nat.maxPrimeFac 5) (Nat.maxPrimeFac 6) ∧
    3 = min (Nat.maxPrimeFac 5) (Nat.maxPrimeFac 6) ∧ 6 < 5 * 3 := by
  have h6 : Nat.maxPrimeFac 6 = 3 := by
    have h := Nat.maxPrimeFac_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0)
    norm_num [Nat.prime_two.maxPrimeFac_eq_self, Nat.prime_three.maxPrimeFac_eq_self] at h ⊢
    exact h
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · simpa using (euclidean_step (n := 5) (p := 5) (q := 3) (a := 1) (b := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩))
  · norm_num [h6]
  · norm_num [h6]

/-- `c=0` really occurs under the canonical product bound: `(n,n+1)=(6,7)`. -/
theorem zero_residual_example :
    EuclideanStep 6 7 3 1 2 2 1 0 0 ∧
    7 = max (Nat.maxPrimeFac 6) (Nat.maxPrimeFac 7) ∧
    3 = min (Nat.maxPrimeFac 6) (Nat.maxPrimeFac 7) ∧ 7 < 7 * 3 := by
  have h6 : Nat.maxPrimeFac 6 = 3 := by
    have h := Nat.maxPrimeFac_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0)
    norm_num [Nat.prime_two.maxPrimeFac_eq_self, Nat.prime_three.maxPrimeFac_eq_self] at h ⊢
    exact h
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · simpa using (euclidean_step (n := 6) (p := 7) (q := 3) (a := 1) (b := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩))
  · norm_num [h6]
  · norm_num [h6]

/--
The descent is not injective, even for the canonical `p,q` and strict
`0<c<a`: both indices `9` and `81` descend to `3`.  Thus the pointwise
sign reversal alone does not give cancellation of counts.
-/
theorem strict_canonical_descent_collision :
    EuclideanStep 9 5 3 2 3 1 2 1 3 ∧
    EuclideanStep 81 41 3 2 27 13 2 1 3 ∧
    5 = max (Nat.maxPrimeFac 9) (Nat.maxPrimeFac 10) ∧
    3 = min (Nat.maxPrimeFac 9) (Nat.maxPrimeFac 10) ∧
    41 = max (Nat.maxPrimeFac 81) (Nat.maxPrimeFac 82) ∧
    3 = min (Nat.maxPrimeFac 81) (Nat.maxPrimeFac 82) := by
  have h9 : EuclideanStep 9 5 3 2 3 1 2 1 3 := by
    simpa using (euclidean_step (n := 9) (p := 5) (q := 3) (a := 2) (b := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩))
  have h81 : EuclideanStep 81 41 3 2 27 13 2 1 3 := by
    simpa using (euclidean_step (n := 81) (p := 41) (q := 3) (a := 2) (b := 27)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inr ⟨by norm_num, by norm_num⟩))
  have hp9 : Nat.maxPrimeFac 9 = 3 := by
    have h := Nat.maxPrimeFac_pow (n := 3) (k := 2) (by omega)
    norm_num [Nat.prime_three.maxPrimeFac_eq_self] at h ⊢
    exact h
  have hp81 : Nat.maxPrimeFac 81 = 3 := by
    have h := Nat.maxPrimeFac_pow (n := 3) (k := 4) (by omega)
    norm_num [Nat.prime_three.maxPrimeFac_eq_self] at h ⊢
    exact h
  have hp10 : Nat.maxPrimeFac 10 = 5 := by simpa using h9.original_p
  have hp82 : Nat.maxPrimeFac 82 = 41 := by simpa using h81.original_p
  refine ⟨h9, h81, ?_, ?_, ?_, ?_⟩ <;> norm_num [hp9, hp10, hp81, hp82]

end Erdos371Euclidean
