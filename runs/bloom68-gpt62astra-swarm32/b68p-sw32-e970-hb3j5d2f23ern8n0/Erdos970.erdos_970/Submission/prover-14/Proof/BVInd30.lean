import Submission.Proof.BVMeanWrapper30

/-!
# From primitive character prefixes to a pointwise progression estimate

We use the full character group at the progression modulus, but count each
primitive character at a divisor of that modulus exactly once. Replacing an
induced twist by its primitive twist costs at most `ω(n) * log Y` **after**
totient normalization, including the replacement of the principal twist.

* `APpsi_bound_omega` and `APpsi_bound` give the natural-endpoint estimates;
  `APpsi_int_bound` also covers negative endpoints with the signed center.
* `primitiveMass_div_totient` rewrites the conductor term in the normalization
  of `BVHyper30.high_mean`, without assuming a bound for low conductors.
* `APpsiIoc_bound` and `APthetaIoc_bound_of_APpsiIoc_bound` handle intervals
  and prime-only sums.
-/

namespace BVInd30

open Finset BVVaughan30 BVMeanWrapper30 DirichletCharacter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_sum vonMangoldt_ne_zero_iff)
open scoped BigOperators Classical

noncomputable section

/-- The real von Mangoldt mass of `(0,t]` in a reduced residue class mod `n`. -/
def APpsi (n : ℕ) (a : (ZMod n)ˣ) (t : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 t with ((m : ℕ) : ZMod n) = a, vonMangoldt m

/-- Ordinary (unrestricted) positive-integer Mangoldt prefix. -/
def psiOne (t : ℕ) : ℝ := ∑ m ∈ Ioc 0 t, vonMangoldt m

theorem psiOne_eq_chebyshev (t : ℕ) : psiOne t = Chebyshev.psi t := by
  simp [psiOne, Chebyshev.psi]

theorem psi_level_one (η : DirichletCharacter ℂ 1) (t : ℕ) : psi η t = (psiOne t : ℂ) := by
  simp only [psi, twistSum, psiOne, Complex.ofReal_sum]
  apply sum_congr rfl; intro m _
  rw [Subsingleton.elim (m : ZMod 1) 1, map_one, mul_one]

/-- Exact orthogonality, before division by the totient. This includes the
nonunit values of the summation variable (where every character vanishes). -/
theorem totient_mul_APpsi {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (t : ℕ) :
    (n.totient : ℂ) * (APpsi n a t : ℂ) =
      ∑ χ : DirichletCharacter ℂ n, χ (a : ZMod n)⁻¹ * psi χ t := by
  classical
  simp only [APpsi, Complex.ofReal_sum, sum_filter, psi, twistSum, mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl; intro m _
  calc
    _ = (if (a : ZMod n) = (m : ZMod n) then (n.totient : ℂ) else 0) * (vonMangoldt m : ℂ) := by
      by_cases h : (m : ZMod n) = a <;> simp [h, eq_comm (a := (a : ZMod n))]
    _ = (∑ χ : DirichletCharacter ℂ n, χ (a : ZMod n)⁻¹ * χ (m : ZMod n)) * (vonMangoldt m : ℂ) := by
      rw [sum_char_inv_mul_char_eq ℂ a.isUnit]
    _ = _ := by rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring

/-- The primitive-character index type used by `BVHyper30.high_mean`. -/
abbrev Primitive (q : ℕ) := {η : DirichletCharacter ℂ q // η.IsPrimitive}

/-- A primitive row above a divisor of `n`; no multiplicity weight. -/
abbrev DivisorRow (n : ℕ) := Σ q : ↥n.divisors, Primitive q.val

/-- Inflate a divisor row to the original modulus. -/
def liftRow {n : ℕ} (r : DivisorRow n) : DirichletCharacter ℂ n :=
  changeLevel (Nat.mem_divisors.mp r.1.property).1 r.2.val

@[simp] theorem conductor_liftRow {n : ℕ} [NeZero n] (r : DivisorRow n) :
    (liftRow r).conductor = r.1.val :=
  (conductor_changeLevel _ _).trans r.2.property

/-- Exact conductor bookkeeping: lifting identifies the disjoint union of the
primitive rows over `q ∣ n` with the entire character group mod `n`. -/
def liftEquiv (n : ℕ) [NeZero n] : DivisorRow n ≃ DirichletCharacter ℂ n :=
  Equiv.ofBijective liftRow <| by
    constructor
    · rintro ⟨q, η⟩ ⟨r, ν⟩ h
      have hc := congrArg DirichletCharacter.conductor h
      simp only [conductor_liftRow] at hc
      have eq : q = r := Subtype.ext hc
      subst r
      have ee : η = ν := Subtype.ext (changeLevel_injective _ h)
      rw [ee]
    · intro χ
      exact ⟨⟨⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne n⟩⟩,
        ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩⟩, χ.changeLevel_primitiveCharacter⟩

/-- The exact conductor sum can be used with arbitrary additive weights. -/
theorem sum_liftRow {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (f : DirichletCharacter ℂ n → M) : (∑ r : DivisorRow n, f (liftRow r)) = ∑ χ, f χ :=
  (liftEquiv n).sum_comp f

theorem card_divisorRow (n : ℕ) [NeZero n] : Fintype.card (DivisorRow n) = n.totient := by
  rw [Fintype.card_congr (liftEquiv n), ← Nat.card_eq_fintype_card,
    card_eq_totient_of_hasEnoughRootsOfUnity]

theorem norm_psi_le_psiMax {q t Y : ℕ} (η : DirichletCharacter ℂ q) (ht : t ≤ Y) :
    ‖psi η t‖ ≤ psiMax η Y :=
  le_sup' (fun s ↦ ‖psi η s‖) (mem_range_succ_iff.mpr ht)

theorem psiMax_nonneg {q : ℕ} (η : DirichletCharacter ℂ q) (Y : ℕ) : 0 ≤ psiMax η Y :=
  (norm_nonneg _).trans (norm_psi_le_psiMax η (Nat.zero_le Y))

/-- Nonprincipal raw conductor mass at a fixed modulus. There is no `1/q` here:
the progression estimate is divided by `φ(n)`, not by individual conductors. -/
def primitiveMass (n Y : ℕ) : ℝ :=
  ∑ q ∈ n.divisors with 1 < q, ∑ η : Primitive q, psiMax η.val Y

theorem primitiveMass_nonneg (n Y : ℕ) : 0 ≤ primitiveMass n Y :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun η _ ↦ psiMax_nonneg η.val Y

/-- The Mangoldt mass on nonunits. Its nonzero terms are precisely the powers
of primes dividing `n` in the indicated prefix. -/
def nonunitMass (n t : ℕ) : ℝ := ∑ m ∈ Ioc 0 t with ¬m.Coprime n, vonMangoldt m

/-- Each `p ∣ n` contributes at most `log Y`, since all its powers up to `Y`
are divisors of `p^(Nat.log p Y)` and the divisor sum of `Λ` equals `log`. -/
theorem nonunitMass_le {n t Y : ℕ} (hn : 0 < n) (ht : t ≤ Y) :
    nonunitMass n t ≤ (n.primeFactors.card : ℝ) * Real.log Y := by
  classical
  rcases eq_or_ne Y 0 with rfl | hY
  · have : t = 0 := by omega
    simp [nonunitMass, this]
  let s := (Ioc 0 t).filter fun m ↦ ¬m.Coprime n
  let d (p : ℕ) := p ^ (p.log Y)
  have cover (m : ℕ) (hm : m ∈ s) (hΛ : vonMangoldt m ≠ 0) :
      ∃ p ∈ n.primeFactors, m ∈ (d p).divisors := by
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    obtain ⟨hI, hc⟩ := mem_filter.mp hm
    have hd : p ∣ n := by
      by_contra h
      exact hc ((hp.coprime_iff_not_dvd.mpr h).pow_left k)
    have hk' := Nat.le_log_of_pow_le hp.one_lt ((mem_Ioc.mp hI).2.trans ht)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨pow_dvd_pow p hk', pow_ne_zero _ hp.ne_zero⟩⟩
  calc
    (∑ m ∈ s, vonMangoldt m) ≤
        ∑ m ∈ s, ∑ p ∈ n.primeFactors, if m ∈ (d p).divisors then vonMangoldt m else 0 := by
      apply sum_le_sum; intro m hm
      by_cases hz : vonMangoldt m = 0
      · simp [hz]
      obtain ⟨p, hp, hmd⟩ := cover m hm hz
      calc
        _ = (if m ∈ (d p).divisors then vonMangoldt m else 0) := (if_pos hmd).symm
        _ ≤ _ := single_le_sum (f := fun q ↦ if m ∈ (d q).divisors then vonMangoldt m else 0)
          (fun q _ ↦ by split_ifs <;> simp) hp
    _ = ∑ p ∈ n.primeFactors, ∑ m ∈ s with m ∈ (d p).divisors, vonMangoldt m := by
      rw [sum_comm]; simp only [sum_filter]
    _ ≤ ∑ p ∈ n.primeFactors, ∑ m ∈ (d p).divisors, vonMangoldt m := by
      apply sum_le_sum; intro p _
      exact sum_le_sum_of_subset_of_nonneg (fun m hm ↦ (mem_filter.mp hm).2)
        (fun _ _ _ ↦ vonMangoldt_nonneg)
    _ ≤ ∑ _p ∈ n.primeFactors, Real.log Y := by
      apply sum_le_sum; intro p hp
      rw [vonMangoldt_sum]
      exact Real.log_le_log (Nat.cast_pos.mpr (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _))
        (Nat.cast_le.mpr (Nat.pow_log_le_self p hY))
    _ = _ := by simp

/-- Induction changes the twisted prefix only on nonunits of the larger modulus. -/
theorem psi_changeLevel_error {q n : ℕ} (h : q ∣ n) (η : DirichletCharacter ℂ q) (t : ℕ) :
    ‖psi (changeLevel h η) t - psi η t‖ ≤ nonunitMass n t := by
  classical
  simp only [psi, twistSum, ← sum_sub_distrib, nonunitMass, sum_filter]
  refine (norm_sum_le ..).trans (sum_le_sum fun m _ ↦ ?_)
  by_cases hm : m.Coprime n
  · have e : changeLevel h η (m : ZMod n) = η (m : ZMod q) := by
      simpa only [Int.cast_natCast] using η.changeLevel_eq_cast_of_dvd' h (a := (m : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hm)
    simp [e, hm]
  · rw [(changeLevel h η).map_nonunit ((ZMod.isUnit_iff_coprime ..).not.mpr hm)]
    simp only [hm, not_false_eq_true, if_true, mul_zero, zero_sub, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (η.norm_le_one _)

/-- The primitive-character replacement, uniform over all characters and prefixes. -/
theorem psi_primitive_error {n t Y : ℕ} (hn : 0 < n) (χ : DirichletCharacter ℂ n) (ht : t ≤ Y) :
    ‖psi χ t - psi χ.primitiveCharacter t‖ ≤ (n.primeFactors.card : ℝ) * Real.log Y := by
  have h := psi_changeLevel_error χ.conductor_dvd_level χ.primitiveCharacter t
  rw [changeLevel_primitiveCharacter] at h
  exact h.trans (nonunitMass_le hn ht)

/-- Elementary `ω(n) ≤ 2 log n`, also sharp enough at `n = 1`. -/
theorem card_primeFactors_le {n : ℕ} (hn : 0 < n) : (n.primeFactors.card : ℝ) ≤ 2 * Real.log n := by
  have hpow : 2 ^ n.primeFactors.card ≤ n := calc
    _ = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod' fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hlog := Real.le_log_of_pow_le (x := 2) (y := (n : ℝ)) (by norm_num)
    (show (2 : ℝ) ^ n.primeFactors.card ≤ n by exact_mod_cast hpow)
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  linarith only [hlog, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) n.primeFactors.card)]

private def rowBudget {n : ℕ} (Y : ℕ) (B : ℝ) (r : DivisorRow n) : ℝ :=
  if r.1.val = 1 then B else psiMax r.2.val Y

private theorem sum_rowBudget (n : ℕ) [NeZero n] (Y : ℕ) (B : ℝ) :
    ∑ r : DivisorRow n, rowBudget Y B r = B + primitiveMass n Y := by
  classical
  let : Unique (Primitive 1) := ⟨⟨⟨1, isPrimitive_one_level_one⟩⟩, fun _ ↦ Subsingleton.elim ..⟩
  rw [Fintype.sum_sigma]
  simp only [rowBudget]
  rw [sum_coe_sort n.divisors (fun q ↦ ∑ η : Primitive q, if q = 1 then B else psiMax η.val Y)]
  have hb (q : ℕ) (hq : q ∈ n.divisors) :
      (∑ η : Primitive q, if q = 1 then B else psiMax η.val Y) =
        (if q = 1 then B else 0) + (if 1 < q then ∑ η : Primitive q, psiMax η.val Y else 0) := by
    by_cases h : q = 1
    · subst q; simp
    · have hpos := Nat.pos_of_mem_divisors hq
      have hlt : 1 < q := by omega
      simp [h, hlt]
  rw [sum_congr rfl hb, sum_add_distrib, sum_ite_eq']
  simp [primitiveMass, sum_filter, Nat.one_mem_divisors.mpr (NeZero.ne n)]

/-- One principal center in the full orthogonality expansion. -/
private theorem centered_identity {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (t : ℕ) (x : ℝ) :
    (n.totient : ℂ) * (APpsi n a t : ℂ) - x = ∑ χ : DirichletCharacter ℂ n,
      χ (a : ZMod n)⁻¹ * (psi χ t - if χ = 1 then (x : ℂ) else 0) := by
  classical
  rw [totient_mul_APpsi]
  simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true,
    ZMod.inv_coe_unit, MulChar.one_apply_coe, one_mul]

private theorem row_center_le {n t Y : ℕ} [NeZero n] (r : DivisorRow n) (x : ℝ) (ht : t ≤ Y) :
    ‖psi (liftRow r) t - if liftRow r = 1 then (x : ℂ) else 0‖ ≤
      rowBudget Y |psiOne t - x| r + nonunitMass n t := by
  classical
  apply (norm_sub_le_norm_sub_add_norm_sub _ (psi r.2.val t) _).trans
  rw [add_comm (rowBudget ..)]
  refine add_le_add (psi_changeLevel_error (Nat.mem_divisors.mp r.1.property).1 r.2.val t) ?_
  have hχ : liftRow r = 1 ↔ r.1.val = 1 := by rw [eq_one_iff_conductor_eq_one, conductor_liftRow]
  by_cases h : r.1.val = 1
  · simp only [if_pos (hχ.mpr h), rowBudget, if_pos h]
    obtain ⟨⟨q, hq⟩, η⟩ := r
    change q = 1 at h
    subst q
    rw [psi_level_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  · simp only [if_neg (mt hχ.mp h), sub_zero, rowBudget, if_neg h]
    exact norm_psi_le_psiMax _ ht

/-- The raw (undivided) character budget; the uniform allowance for the induction
error is counted `φ(n)` times, not once for every character at every divisor. -/
private theorem scaled_bound {n t Y : ℕ} [NeZero n] (a : (ZMod n)ˣ) (x : ℝ) (ht : t ≤ Y) :
    |(n.totient : ℝ) * APpsi n a t - x| ≤
      (|psiOne t - x| + primitiveMass n Y) + (n.totient : ℝ) * nonunitMass n t := by
  classical
  let f (χ : DirichletCharacter ℂ n) := psi χ t - if χ = 1 then (x : ℂ) else 0
  calc
    _ = ‖(n.totient : ℂ) * (APpsi n a t : ℂ) - x‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
    _ = ‖∑ χ : DirichletCharacter ℂ n, χ (a : ZMod n)⁻¹ * f χ‖ := congrArg norm (centered_identity a t x)
    _ ≤ ∑ χ : DirichletCharacter ℂ n, ‖f χ‖ := by
      refine (norm_sum_le ..).trans (sum_le_sum fun χ _ ↦ ?_)
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ = ∑ r : DivisorRow n, ‖f (liftRow r)‖ := (sum_liftRow n (fun χ ↦ ‖f χ‖)).symm
    _ ≤ ∑ r : DivisorRow n, (rowBudget Y |psiOne t - x| r + nonunitMass n t) :=
      sum_le_sum fun r _ ↦ row_center_le r x ht
    _ = _ := by simp only [sum_add_distrib, sum_rowBudget, sum_const, card_univ, nsmul_eq_mul,
        card_divisorRow]

/-- Sharp finite comparison, with an arbitrary real center `x`. The only
analytic term not expressed by primitive prefixes is the mass of nonunits. -/
theorem APpsi_bound_nonunitMass {n t Y : ℕ} (hn : 0 < n) (a : (ZMod n)ˣ) (ht : t ≤ Y) (x : ℝ) :
    |APpsi n a t - x / n.totient| ≤
      (|psiOne t - x| + primitiveMass n Y) / n.totient + nonunitMass n t := by
  let : NeZero n := .of_pos hn
  have hφ : (0 : ℝ) < n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have e : (n.totient : ℝ) * (APpsi n a t - x / n.totient) = n.totient * APpsi n a t - x := by
    field_simp
  calc
    _ = |(n.totient : ℝ) * APpsi n a t - x| / n.totient := by
      rw [← e, abs_mul, abs_of_pos hφ, mul_div_cancel_left₀ _ hφ.ne']
    _ ≤ ((|psiOne t - x| + primitiveMass n Y) + n.totient * nonunitMass n t) / n.totient :=
      div_le_div_of_nonneg_right (scaled_bound a x ht) hφ.le
    _ = _ := by rw [add_div, mul_div_cancel_left₀ _ hφ.ne']

/-- Pointwise reduction with the `ω(n) log Y` prime-power loss, uniformly in
`a` and the prefix. `primitiveMass` unfolds to the raw inner sum of `high_mean`
at divisors `q > 1`; the entire numerator is divided by `φ(n)`. -/
theorem APpsi_bound_omega {n t Y : ℕ} (hn : 0 < n) (a : (ZMod n)ˣ) (ht : t ≤ Y) :
    |APpsi n a t - (t : ℝ) / n.totient| ≤
      (|psiOne t - t| + primitiveMass n Y) / n.totient + (n.primeFactors.card : ℝ) * Real.log Y :=
  (APpsi_bound_nonunitMass hn a ht t).trans (add_le_add_right (nonunitMass_le hn ht) _)

/-- Pointwise progression bound with a polylogarithmic error (absolute constant `2`). -/
theorem APpsi_bound {n t Y : ℕ} (hn : 0 < n) (a : (ZMod n)ˣ) (ht : t ≤ Y) :
    |APpsi n a t - (t : ℝ) / n.totient| ≤
      (|psiOne t - t| + primitiveMass n Y) / n.totient + 2 * Real.log n * Real.log Y :=
  (APpsi_bound_omega hn a ht).trans <| add_le_add_right
    (mul_le_mul_of_nonneg_right (card_primeFactors_le hn) (Real.log_natCast_nonneg Y)) _

/-- Literally signed endpoints are allowed too: the prefix is empty if `t < 0`,
while the center on both sides is the signed `t`, not its truncation. -/
theorem APpsi_int_bound {n Y : ℕ} (hn : 0 < n) (a : (ZMod n)ˣ) {t : ℤ} (ht : t ≤ (Y : ℤ)) :
    |APpsi n a t.toNat - (t : ℝ) / n.totient| ≤
      (|psiOne t.toNat - t| + primitiveMass n Y) / n.totient + 2 * Real.log n * Real.log Y := by
  have ht' : t.toNat ≤ Y := by omega
  exact (APpsi_bound_nonunitMass hn a ht' t).trans <| add_le_add_right
    ((nonunitMass_le hn ht').trans <| mul_le_mul_of_nonneg_right (card_primeFactors_le hn)
      (Real.log_natCast_nonneg Y)) _

/-- Exact conversion to `high_mean`'s inner mass divided by the conductor.
When a conductor sum is reordered, the remaining arithmetic factor is `q / φ(n)`. -/
theorem primitiveMass_div_totient (n Y : ℕ) :
    primitiveMass n Y / n.totient = ∑ q ∈ n.divisors with 1 < q,
      ((q : ℝ) / n.totient) * ((∑ η : Primitive q, psiMax η.val Y) / q) := by
  rw [primitiveMass, sum_div]
  apply sum_congr rfl; intro q hq
  have hqpos : 0 < q := Nat.zero_lt_of_lt (mem_filter.mp hq).2
  have hq' : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqpos).ne'
  generalize (∑ η : Primitive q, psiMax η.val Y) = b
  calc
    _ = ((q : ℝ) / q) * (b / n.totient) := by rw [div_self hq', one_mul]
    _ = _ := by ring

/-- Total replacement cost over all `n ≤ D`, allowing a different endpoint
at every modulus. In particular one can take `D = ⌊Y^(1/20)⌋`. -/
theorem sum_nonunitMass_le (D Y : ℕ) (t : ℕ → ℕ) (ht : ∀ n ∈ Ioc 0 D, t n ≤ Y) :
    (∑ n ∈ Ioc 0 D, nonunitMass n (t n)) ≤ D * (2 * Real.log D * Real.log Y) := by
  calc
    _ ≤ ∑ _n ∈ Ioc 0 D, 2 * Real.log D * Real.log Y := by
      apply sum_le_sum; intro n hn
      obtain ⟨hn₀, hnD⟩ := mem_Ioc.mp hn
      refine (nonunitMass_le hn₀ (ht n hn)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg Y)
      exact (card_primeFactors_le hn₀).trans <| mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr hn₀) (Nat.cast_le.mpr hnD)) (by norm_num)
    _ = _ := by simp

/-- The real Mangoldt mass on `(u,v]` in a reduced residue class. -/
def APpsiIoc (n : ℕ) (a : (ZMod n)ˣ) (u v : ℕ) : ℝ :=
  ∑ m ∈ Ioc u v with ((m : ℕ) : ZMod n) = a, vonMangoldt m

theorem APpsiIoc_eq_sub {n u v : ℕ} (a : (ZMod n)ˣ) (huv : u ≤ v) :
    APpsiIoc n a u v = APpsi n a v - APpsi n a u := by
  simp only [APpsiIoc, APpsi, sum_filter]
  have e := sum_Ioc_consecutive (fun m : ℕ ↦ if (m : ZMod n) = a then vonMangoldt m else 0)
    (Nat.zero_le u) huv
  linarith only [e]

/-- Two endpoint estimates give the corresponding progression interval bound. -/
theorem APpsiIoc_bound {n u v Y : ℕ} (hn : 0 < n) (a : (ZMod n)ˣ) (huv : u ≤ v) (hv : v ≤ Y) :
    |APpsiIoc n a u v - ((v : ℝ) - u) / n.totient| ≤
      (|psiOne v - v| + |psiOne u - u| + 2 * primitiveMass n Y) / n.totient +
        4 * Real.log n * Real.log Y := by
  calc
    _ = |(APpsi n a v - (v : ℝ) / n.totient) - (APpsi n a u - (u : ℝ) / n.totient)| := by
      rw [APpsiIoc_eq_sub a huv, sub_div, sub_sub_sub_comm]
    _ ≤ _ := (abs_sub _ _).trans <| (add_le_add (APpsi_bound hn a hv)
      (APpsi_bound hn a (huv.trans hv))).trans_eq (by ring)

/-- Prime-only log mass on `(u,v]` in the residue class `a`. -/
def APthetaIoc (n : ℕ) (a : (ZMod n)ˣ) (u v : ℕ) : ℝ :=
  ∑ p ∈ (Ioc u v).filter (fun p : ℕ ↦ (p : ZMod n) = a) with p.Prime, Real.log p

/-- Prime-only log prefix in the residue class `a`. -/
abbrev APtheta (n : ℕ) (a : (ZMod n)ˣ) (t : ℕ) : ℝ := APthetaIoc n a 0 t

/-- The correction for deleting higher prime powers, even on an interval,
is bounded by the *global* higher-prime-power mass at its right endpoint. -/
theorem APthetaIoc_correction_le {n : ℕ} (a : (ZMod n)ˣ) (u v : ℕ) :
    |APthetaIoc n a u v - APpsiIoc n a u v| ≤ Chebyshev.psi v - Chebyshev.theta v := by
  classical
  let s := (Ioc u v).filter fun m : ℕ ↦ (m : ZMod n) = a
  have hθ : APthetaIoc n a u v = ∑ p ∈ s with p.Prime, vonMangoldt p := by
    apply sum_congr rfl; intro p hp
    exact (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
  have hψ : APpsiIoc n a u v = ∑ p ∈ s, vonMangoldt p := rfl
  have h := sum_filter_add_sum_filter_not s Nat.Prime vonMangoldt
  rw [abs_sub_comm, hθ, hψ, ← h, add_sub_cancel_left,
    abs_of_nonneg (sum_nonneg fun _ _ ↦ vonMangoldt_nonneg), Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ vonMangoldt_nonneg)
  intro m hm
  obtain ⟨hms, hmp⟩ := mem_filter.mp hm
  obtain ⟨hum, hmv⟩ := mem_Ioc.mp (mem_filter.mp hms).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hum, hmv⟩, hmp⟩

/-- Reuse any ψ-interval estimate as a θ-estimate, paying for higher powers
only at the right endpoint. Also valid for the empty prefix `v = 0`. -/
theorem APthetaIoc_bound_of_APpsiIoc_bound {n u v : ℕ} (a : (ZMod n)ˣ) {x B : ℝ}
    (h : |APpsiIoc n a u v - x| ≤ B) : |APthetaIoc n a u v - x| ≤ B + 2 * Real.sqrt v * Real.log v := by
  have hpp : Chebyshev.psi v - Chebyshev.theta v ≤ 2 * Real.sqrt v * Real.log v := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp [Chebyshev.psi, Chebyshev.theta]
    · exact Chebyshev.psi_sub_theta_le (Nat.one_le_cast.mpr hv)
  exact (abs_sub_le _ (APpsiIoc n a u v) _).trans <|
    (add_le_add ((APthetaIoc_correction_le a u v).trans hpp) h).trans_eq (add_comm ..)

/-- Prefix θ in the same normalization as the ψ pointwise bound. -/
theorem APtheta_bound {n t Y : ℕ} (hn : 0 < n) (a : (ZMod n)ˣ) (ht : t ≤ Y) :
    |APtheta n a t - (t : ℝ) / n.totient| ≤
      (|psiOne t - t| + primitiveMass n Y) / n.totient + 2 * Real.log n * Real.log Y +
        2 * Real.sqrt t * Real.log t :=
  APthetaIoc_bound_of_APpsiIoc_bound a (APpsi_bound hn a ht)

end

end BVInd30

