import Submission.Base

/-!
# Primitive sums and deep stars

The primitive sum is the sum after removing the gcd of the two entries.
`excess` removes its unavoidable first factor of two.  We prove that its
logarithm controls half of the logarithmic height, and that two deep excess
edges at a prime force a positive valuation defect between their endpoints.
-/

open scoped BigOperators

namespace Erdos126Proof

/-! ## Normalization and height -/

lemma height_comm (a b : ℕ) : height a b = height b a := by
  simp only [height, max_comm, Nat.gcd_comm]

lemma height_self {a : ℕ} (ha : 0 < a) : height a a = 1 := by
  simp [height, ha.ne']

lemma normSum_comm (a b : ℕ) : normSum a b = normSum b a := by
  simp only [normSum, Nat.add_comm, Nat.gcd_comm]

lemma excess_comm (a b : ℕ) : excess a b = excess b a := by
  simp only [excess, normSum_comm a b]

lemma gcd_dvd_sum (a b : ℕ) : Nat.gcd a b ∣ a + b :=
  dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

lemma normSum_dvd_sum (a b : ℕ) : normSum a b ∣ a + b :=
  Nat.div_dvd_of_dvd (gcd_dvd_sum a b)

lemma normSum_pos {a b : ℕ} (ha : 0 < a) : 0 < normSum a b := by
  have hs : 0 < a + b := by omega
  exact Nat.div_pos (Nat.le_of_dvd hs (gcd_dvd_sum a b))
    (Nat.gcd_pos_of_pos_left b ha)

lemma excess_dvd_normSum (a b : ℕ) : excess a b ∣ normSum a b :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (normSum a b) 2)

lemma excess_dvd_sum (a b : ℕ) : excess a b ∣ a + b :=
  (excess_dvd_normSum a b).trans (normSum_dvd_sum a b)

lemma excess_pos {a b : ℕ} (ha : 0 < a) : 0 < excess a b := by
  have hs := normSum_pos (b := b) ha
  exact Nat.div_pos (Nat.gcd_le_left 2 hs)
    (Nat.gcd_pos_of_pos_left 2 hs)

lemma excess_primeFactors_subset_sum (a b : ℕ) (hs : a + b ≠ 0) :
    (excess a b).primeFactors ⊆ (a + b).primeFactors :=
  Nat.primeFactors_mono (excess_dvd_sum a b) hs

lemma excess_primeFactors_subset_sumPrimes (A : Finset ℕ) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (excess a b).primeFactors ⊆ sumPrimes A := by
  have hs : a + b ≠ 0 := by omega
  exact (excess_primeFactors_subset_sum a b hs).trans
    (pair_sum_primeFactors_subset A ha hb hab)

lemma normSum_eq_add_div_gcd (a b : ℕ) :
    normSum a b = a / Nat.gcd a b + b / Nat.gcd a b := by
  exact Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)

/-- The height is the largest entry in the gcd-reduced pair. -/
lemma height_eq_max_div_gcd {a b : ℕ} (ha : 0 < a) :
    height a b = (max (a / Nat.gcd a b) (b / Nat.gcd a b) : ℕ) := by
  have hg : (Nat.gcd a b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left b ha).ne'
  rcases le_total a b with h | h
  · rw [height, max_eq_right h, max_eq_right (Nat.div_le_div_right h),
      Nat.cast_div (Nat.gcd_dvd_right a b) hg]
  · rw [height, max_eq_left h, max_eq_left (Nat.div_le_div_right h),
      Nat.cast_div (Nat.gcd_dvd_left a b) hg]

lemma one_le_height {a b : ℕ} (ha : 0 < a) : 1 ≤ height a b := by
  rw [height_eq_max_div_gcd ha]
  have hu : 0 < a / Nat.gcd a b :=
    Nat.div_pos (Nat.gcd_le_left b ha) (Nat.gcd_pos_of_pos_left b ha)
  exact_mod_cast (show 1 ≤ max (a / Nat.gcd a b) (b / Nat.gcd a b) by omega)

lemma two_le_height {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    2 ≤ height a b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < a / Nat.gcd a b := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hv : 0 < b / Nat.gcd a b := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have huv : a / Nat.gcd a b ≠ b / Nat.gcd a b := by
    intro h
    have hm := congrArg (fun n => n * Nat.gcd a b) h
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
      Nat.div_mul_cancel (Nat.gcd_dvd_right a b)] at hm
    exact hab hm
  rw [height_eq_max_div_gcd ha]
  exact_mod_cast (show 2 ≤ max (a / Nat.gcd a b) (b / Nat.gcd a b) by omega)

lemma height_eq_one_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    height a b = 1 ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    have := two_le_height ha hb hab
    linarith
  · rintro rfl
    exact height_self ha

/-- The gcd removed from a primitive sum is at most two. -/
lemma normSum_le_two_mul_excess (a b : ℕ) :
    normSum a b ≤ 2 * excess a b := by
  have he : Nat.gcd (normSum a b) 2 ≤ 2 := Nat.gcd_le_right _ (by norm_num)
  have hmul : excess a b * Nat.gcd (normSum a b) 2 = normSum a b :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left (normSum a b) 2)
  calc
    normSum a b = excess a b * Nat.gcd (normSum a b) 2 := hmul.symm
    _ ≤ excess a b * 2 := Nat.mul_le_mul_left _ he
    _ = 2 * excess a b := Nat.mul_comm _ _

/-- A positive reduced pair has sum at least one more than its maximum. -/
lemma height_add_one_le_normSum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    height a b + 1 ≤ (normSum a b : ℝ) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < a / Nat.gcd a b := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hv : 0 < b / Nat.gcd a b := Nat.div_pos (Nat.gcd_le_right a hb) hg
  rw [height_eq_max_div_gcd ha, normSum_eq_add_div_gcd]
  exact_mod_cast (show max (a / Nat.gcd a b) (b / Nat.gcd a b) + 1 ≤
      a / Nat.gcd a b + b / Nat.gcd a b by omega)

lemma height_le_excess_sq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    height a b ≤ (excess a b : ℝ) ^ 2 := by
  apply half_sum_square_bound
  exact (height_add_one_le_normSum ha hb).trans
    (by exact_mod_cast normSum_le_two_mul_excess a b)

/-- The primitive excess pays for at least half of logarithmic height. -/
lemma log_height_half_le_log_excess {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (height a b) / 2 ≤ Real.log (excess a b) := by
  exact half_log_le_log_of_square_bound (height_pos ha)
    (by exact_mod_cast excess_pos (b := b) ha) (height_le_excess_sq ha hb)

/-! ## Valuation arithmetic -/

/-- Adding the second entry does not change its gcd with the first entry.
This is the elementary source of the usual unequal-valuation rule. -/
private lemma prim_factorization_add_min {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (p : ℕ) :
    min (a.factorization p) ((a + b).factorization p) =
      min (a.factorization p) (b.factorization p) := by
  have hs : a + b ≠ 0 := by omega
  have h := congrArg (fun n : ℕ => n.factorization p) (Nat.gcd_self_add_right a b)
  simpa only [Nat.factorization_gcd ha.ne' hs,
    Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply] using h

private lemma prim_factorization_eq_of_lt_sum {a b p : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (h : a.factorization p < (a + b).factorization p) :
    b.factorization p = a.factorization p := by
  have hl := prim_factorization_add_min ha hb p
  have hr := prim_factorization_add_min hb ha p
  rw [Nat.add_comm b a] at hr
  omega

lemma normSum_factorization {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (normSum a b).factorization p =
      (a + b).factorization p - min (a.factorization p) (b.factorization p) := by
  rw [normSum, Nat.factorization_div (gcd_dvd_sum a b), Finsupp.tsub_apply,
    Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]

lemma excess_factorization {a b : ℕ} (ha : 0 < a) (p : ℕ) :
    (excess a b).factorization p = (normSum a b).factorization p -
      min ((normSum a b).factorization p) ((2 : ℕ).factorization p) := by
  rw [excess, Nat.factorization_div (Nat.gcd_dvd_left (normSum a b) 2),
    Finsupp.tsub_apply,
    Nat.factorization_gcd (normSum_pos ha).ne' (by norm_num : (2 : ℕ) ≠ 0),
    Finsupp.inf_apply]

/-- A prime occurring in the excess sees equal valuations of the original
entries.  The sum valuation includes both the excess valuation and the
unavoidable valuation of two.  No primality hypothesis is needed, since a
positive factorization value already forces primality. -/
lemma excess_factorization_structure {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < (excess a b).factorization p) :
    a.factorization p = b.factorization p ∧
      (a + b).factorization p = a.factorization p + (2 : ℕ).factorization p +
        (excess a b).factorization p := by
  have hns := normSum_factorization ha hb p
  have hex := excess_factorization (b := b) ha p
  have htwo : (2 : ℕ).factorization p ≤ 1 := by
    rw [Nat.prime_two.factorization, Finsupp.single_apply]
    split_ifs <;> omega
  have hl := prim_factorization_add_min ha hb p
  have hr := prim_factorization_add_min hb ha p
  rw [Nat.add_comm b a] at hr
  constructor <;> omega

/-- Depth in an excess edge is depth above the common valuation and the
unavoidable factor of two in the original sum. -/
lemma excess_depth_sum_factorization {a b p t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ht : 1 ≤ t) (hdepth : t ≤ (excess a b).factorization p) :
    a.factorization p + t + (2 : ℕ).factorization p ≤ (a + b).factorization p := by
  have hpos : 0 < (excess a b).factorization p := by omega
  obtain ⟨_, hs⟩ := excess_factorization_structure ha hb hpos
  omega

private lemma prim_dvd_dist {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ Nat.dist a b :=
  dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)

/-! ## Two deep edges give a positive endpoint defect -/

/-- If both edges from `a` have excess depth at least `t ≥ 1`, then the
valuation of the distance of their endpoints exceeds their sum valuation by
at least `t`.  The distinctness of `a` from the other entries is automatic
from positive excess depth; only `b ≠ c` is needed explicitly. -/
theorem deep_star_nat_bound {a b c p t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : p.Prime)
    (ht : 1 ≤ t) (hbc : b ≠ c)
    (hab : t ≤ (excess a b).factorization p)
    (hac : t ≤ (excess a c).factorization p) :
    (b + c).factorization p + t ≤ (Nat.dist b c).factorization p := by
  let K : ℕ := a.factorization p + t + (2 : ℕ).factorization p
  have hsab : a + b ≠ 0 := by omega
  have hsac : a + c ≠ 0 := by omega
  have hdab : p ^ K ∣ a + b :=
    (hp.pow_dvd_iff_le_factorization hsab).mpr
      (excess_depth_sum_factorization ha hb ht hab)
  have hdac : p ^ K ∣ a + c :=
    (hp.pow_dvd_iff_le_factorization hsac).mpr
      (excess_depth_sum_factorization ha hc ht hac)
  have hdist : p ^ K ∣ Nat.dist b c := by
    simpa only [Nat.dist_add_add_left] using prim_dvd_dist hdab hdac
  have hdistval : K ≤ (Nat.dist b c).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hbc).ne').mp hdist
  have hsum : p ^ K ∣ 2 * a + (b + c) := by
    have heq : (a + b) + (a + c) = 2 * a + (b + c) := by omega
    rw [← heq]
    exact dvd_add hdab hdac
  have hsumval : K ≤ (2 * a + (b + c)).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hsum
  have htwoa : (2 * a).factorization p = (2 : ℕ).factorization p + a.factorization p := by
    rw [Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) ha.ne', Finsupp.add_apply]
  have hstrict : (2 * a).factorization p < (2 * a + (b + c)).factorization p := by
    dsimp only [K] at hsumval
    omega
  have hbcval := prim_factorization_eq_of_lt_sum
    (show 0 < 2 * a by omega) (show 0 < b + c by omega) hstrict
  dsimp only [K] at hdistval
  omega

/-- Real-valued form of `deep_star_nat_bound`, matching the summand of
`defect`. -/
theorem deep_star_pair_defect {a b c p t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : p.Prime)
    (ht : 1 ≤ t) (hbc : b ≠ c)
    (hab : t ≤ (excess a b).factorization p)
    (hac : t ≤ (excess a c).factorization p) :
    (t : ℝ) ≤ ((Nat.dist b c).factorization p : ℝ) - ((b + c).factorization p : ℝ) := by
  have hnat := deep_star_nat_bound ha hb hc hp ht hbc hab hac
  have hreal : ((b + c).factorization p : ℝ) + t ≤ (Nat.dist b c).factorization p := by
    exact_mod_cast hnat
  linarith

/-- Sum the positive endpoint defects of a deep star over all ordered,
distinct endpoint pairs. -/
theorem deep_star_defect_lower (B : Finset ℕ) {a p t : ℕ}
    (ha : 0 < a) (hpos : ∀ b ∈ B, 0 < b) (hp : p.Prime) (ht : 1 ≤ t)
    (hdepth : ∀ b ∈ B, t ≤ (excess a b).factorization p) :
    (B.card : ℝ) * ((B.card : ℝ) - 1) * (t : ℝ) ≤ defect p B := by
  have hcard : (B.offDiag.card : ℝ) = (B.card : ℝ) * ((B.card : ℝ) - 1) := by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  calc
    (B.card : ℝ) * ((B.card : ℝ) - 1) * (t : ℝ) =
        ∑ z ∈ B.offDiag, (t : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ defect p B := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hb, hc, hbc⟩ := Finset.mem_offDiag.mp hz
      exact deep_star_pair_defect ha (hpos z.1 hb) (hpos z.2 hc) hp ht hbc
        (hdepth z.1 hb) (hdepth z.2 hc)

/-! ## An attained finite height diameter -/

/-- A positive finite set with at least two elements has an attained height
diameter `R ≥ 2`.  The bound includes diagonal pairs as well as distinct
pairs, so it can be used directly in uniform defect estimates. -/
theorem exists_height_diameter (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hcard : 2 ≤ A.card) :
    ∃ R : ℝ, 2 ≤ R ∧
      (∀ a ∈ A, ∀ b ∈ A, height a b ≤ R) ∧
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ height a b = R := by
  have hnonempty : A.offDiag.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.offDiag_card]
    have hmul : A.card * 2 ≤ A.card * A.card := Nat.mul_le_mul_left A.card hcard
    omega
  obtain ⟨z, hz, hmax⟩ :=
    A.offDiag.exists_max_image (fun z => height z.1 z.2) hnonempty
  obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hz
  have hR : 2 ≤ height z.1 z.2 := two_le_height (hpos z.1 ha) (hpos z.2 hb) hab
  refine ⟨height z.1 z.2, hR, ?_, z.1, ha, z.2, hb, hab, rfl⟩
  intro a ha b hb
  by_cases hab : a = b
  · subst b
    rw [height_self (hpos a ha)]
    linarith
  · exact hmax (a, b) (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)

end Erdos126Proof
