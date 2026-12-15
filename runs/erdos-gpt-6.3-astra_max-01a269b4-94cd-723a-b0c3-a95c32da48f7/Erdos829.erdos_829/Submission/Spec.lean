import FormalConjecturesUtil

/-!
# Erdős Problem 829

*References:*
- [erdosproblems.com/829](https://www.erdosproblems.com/829)
- [Er83] Erdős, P. and Dudley, U., _Some remarks and problems in number theory related to the
  work of Euler_. Math. Mag. (1983), 292-298.
-/

open AdditiveCombinatorics Asymptotics Filter

namespace Erdos829

/-- The set of perfect cubes in $\mathbb{N}$. -/
def cubes : Set ℕ := {n | ∃ k, k ^ 3 = n}

/-- A candidate for the sum of the two cube roots, with the condition on their difference. -/
noncomputable def sumDivisors (n : ℕ) : Finset ℕ := by
  classical
  exact n.divisors.filter (fun d => ∃ b : ℕ, b ≤ d ∧ b % 2 = d % 2 ∧
    4 * n = d * (d ^ 2 + 3 * b ^ 2))

private lemma cube_identity (x b : ℕ) :
    4 * (x ^ 3 + (x+b) ^ 3) = (x + (x+b)) * ((x + (x+b)) ^ 2 + 3 * b ^ 2) := by
  ring

lemma mem_sumDivisors_iff {n d : ℕ} (hn : 0 < n) :
    d ∈ sumDivisors n ↔ ∃ x y : ℕ, x ≤ y ∧ x ^ 3 + y ^ 3 = n ∧ x + y = d := by
  classical
  rw [sumDivisors, Finset.mem_filter]
  constructor
  · rintro ⟨_, b, hb, he, h⟩
    let x := (d - b) / 2
    have hx : x + (x+b) = d := by dsimp [x]; omega
    refine ⟨x, x+b, by omega, Nat.mul_left_cancel (by decide : 0 < 4) ?_, hx⟩
    rw [cube_identity, hx, h]
  · rintro ⟨x, y, hxy, h, rfl⟩
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hxy
    refine ⟨Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩, b, by omega, by omega, ?_⟩
    · exact ⟨x ^ 2 + x*b + b ^ 2, by rw [← h]; ring⟩
    · rw [← h, cube_identity]

lemma sumDivisors_bounds {n d : ℕ} (hd : d ∈ sumDivisors n) :
    n ≤ d ^ 3 ∧ d ^ 3 ≤ 4*n := by
  classical
  obtain ⟨_, b, hb, _, he⟩ := Finset.mem_filter.mp hd
  constructor
  · have h : d * (d ^ 2 + 3 * b ^ 2) ≤ d * (d ^ 2 + 3 * d ^ 2) := by gcongr
    rw [← he] at h
    nlinarith
  · rw [he]
    nlinarith [Nat.zero_le (d * b ^ 2)]

lemma ordered_roots_unique {x y u v : ℕ} (hxy : x ≤ y) (huv : u ≤ v)
    (hc : x^3 + y^3 = u^3 + v^3) (hd : x+y = u+v) : x = u ∧ y = v := by
  by_cases h : x + y = 0
  · omega
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hxy
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le huv
  have he := congrArg (4 * ·) hc
  rw [cube_identity, cube_identity, ← hd] at he
  have hbc := Nat.mul_left_cancel (Nat.pos_of_ne_zero h) he
  have : b = c := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by omega)
  omega

private def sortedRoots (a : ℕ × ℕ) : ℕ × ℕ :=
  let x := Nat.nthRoot 3 a.1
  let y := Nat.nthRoot 3 a.2
  (min x y, max x y)

private lemma sortedRoots_cubes {n : ℕ} {a : ℕ × ℕ}
    (ha : a.1 + a.2 = n) (hc : a.1 ∈ cubes ∧ a.2 ∈ cubes) :
    (sortedRoots a).1 ≤ (sortedRoots a).2 ∧
    (sortedRoots a).1 ^ 3 + (sortedRoots a).2 ^ 3 = n ∧
    (if a.1 ≤ a.2 then a else a.swap) = ((sortedRoots a).1 ^ 3, (sortedRoots a).2 ^ 3) := by
  rcases a with ⟨a, b⟩
  rcases hc with ⟨⟨x, rfl⟩, y, rfl⟩
  simp only [sortedRoots, Nat.nthRoot_pow (by decide : 3 ≠ 0), Prod.swap_prod_mk]
  rcases le_or_gt x y with h | h
  · rw [min_eq_left h, max_eq_right h, if_pos (Nat.pow_le_pow_left h _)]
    exact ⟨h, ha, rfl⟩
  · rw [min_eq_right h.le, max_eq_left h.le, if_neg (not_le.mpr
        (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)))]
    exact ⟨h.le, (add_comm ..).trans ha, rfl⟩

lemma sumRep_le_twice_sumDivisors {n : ℕ} (hn : 0 < n) :
    sumRep cubes n ≤ 2 * (sumDivisors n).card := by
  classical
  rw [sumRep_def, ← show (Finset.univ : Finset Bool).card = 2 from rfl, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun a =>
    (decide (a.1 ≤ a.2), (sortedRoots a).1 + (sortedRoots a).2)) ?_ ?_
  · intro a ha
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
    obtain ⟨hle, he, _⟩ := sortedRoots_cubes (Finset.HasAntidiagonal.mem_antidiagonal.mp ha) hc
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_sumDivisors_iff hn).mpr
      ⟨_, _, hle, he, rfl⟩⟩
  · intro a ha b hb he
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hb
    obtain ⟨hla, hea, hsa⟩ := sortedRoots_cubes (Finset.HasAntidiagonal.mem_antidiagonal.mp ha) hc
    obtain ⟨hlb, heb, hsb⟩ := sortedRoots_cubes (Finset.HasAntidiagonal.mem_antidiagonal.mp hb) hd
    obtain ⟨hf, hg⟩ := Prod.mk.inj he
    obtain ⟨h₁, h₂⟩ := ordered_roots_unique hla hlb (hea.trans heb.symm) hg
    rw [h₁, h₂, ← hsb] at hsa
    split_ifs at hsa with h i i <;> simp_all only [decide_true, decide_false,
      decide_eq_false_iff_not, Bool.false_eq_true, Prod.swap_inj]

lemma sumDivisors_le_sumRep {n : ℕ} (hn : 0 < n) :
    (sumDivisors n).card ≤ sumRep cubes n := by
  classical
  rw [sumRep_def]
  refine Finset.card_le_card_of_surjOn (fun a => Nat.nthRoot 3 a.1 + Nat.nthRoot 3 a.2) ?_
  intro d hd
  obtain ⟨x, y, _, he, rfl⟩ := (mem_sumDivisors_iff hn).mp hd
  refine ⟨(x^3, y^3), Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr he,
    ⟨x, rfl⟩, ⟨y, rfl⟩⟩, ?_⟩
  simp only [Nat.nthRoot_pow (by decide : 3 ≠ 0)]

lemma sumRep_le_divisors {n : ℕ} (hn : 0 < n) :
    sumRep cubes n ≤ 2 * n.divisors.card := by
  classical
  exact (sumRep_le_twice_sumDivisors hn).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _)))

/-- Reformulation in terms of the divisors passing the square test. -/
lemma sumRep_isBigO_iff_sumDivisors (f : ℕ → ℝ) :
    ((fun n : ℕ => (sumRep cubes n : ℝ)) =O[atTop] f) ↔
      ((fun n : ℕ => ((sumDivisors n).card : ℝ)) =O[atTop] f) := by
  constructor
  · intro h
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) h
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [one_mul, Real.norm_natCast]
    exact Nat.cast_le.mpr (sumDivisors_le_sumRep hn)
  · intro h
    refine IsBigO.trans (IsBigO.of_bound 2 ?_) h
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Real.norm_natCast]
    exact_mod_cast sumRep_le_twice_sumDivisors hn

/-- Primes that may occur in a primitive norm `x² + xb + b²`. -/
def normPrimes (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => p = 3 ∨ p % 3 = 1)

/-- The part of `n` supported at 3 and the primes congruent to 1 modulo 3. -/
def normPart (n : ℕ) : ℕ := ∏ p ∈ normPrimes n, p ^ n.factorization p

private def eisenNorm (x b : ℕ) := x ^ 2 + x * b + b ^ 2

private lemma coprime_eisenNorm {x b : ℕ} (h : x.Coprime b) : b.Coprime (eisenNorm x b) := by
  apply Nat.coprime_of_dvd
  intro p hp hpb hpq
  have h₁ : p ∣ x * b := dvd_mul_of_dvd_right hpb _
  have h₂ : p ∣ b ^ 2 := dvd_pow hpb (by decide)
  have h₃ : p ∣ x ^ 2 := (Nat.dvd_add_iff_left h₁).mpr ((Nat.dvd_add_iff_left h₂).mpr hpq)
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes h (hp.dvd_of_dvd_pow h₃) hpb)

private def normSlope (q x b : ℕ) : ZMod q := (x : ZMod q) * (b : ZMod q)⁻¹

private lemma normSlope_spec {q x b : ℕ} (hc : x.Coprime b) (hd : q ∣ eisenNorm x b) :
    normSlope q x b * (b : ZMod q) = x ∧
      (normSlope q x b)^2 + normSlope q x b + 1 = 0 := by
  have h := (coprime_eisenNorm hc).of_dvd_right hd
  have he : normSlope q x b * (b : ZMod q) = x := by
    rw [normSlope, mul_assoc, mul_comm ((b : ZMod q)⁻¹), ZMod.coe_mul_inv_eq_one _ h, mul_one]
  refine ⟨he, ?_⟩
  apply (((ZMod.isUnit_iff_coprime b q).mpr h).pow 2).mul_right_cancel
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [eisenNorm, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hz
  rw [zero_mul]
  calc
    _ = (normSlope q x b * (b : ZMod q))^2 + (normSlope q x b * (b : ZMod q)) * b + b^2 := by ring
    _ = 0 := by rw [he, hz]

private lemma norm_prime {p x b : ℕ} (hp : p.Prime) (hc : x.Coprime b)
    (hd : p ∣ eisenNorm x b) : p = 3 ∨ p % 3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  set t := normSlope p x b
  have ht : t^2 + t + 1 = 0 := (normSlope_spec hc hd).2
  by_cases he : t = 1
  · rw [he] at ht
    have h₃ : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by norm_num at ht ⊢; exact ht)
    exact Or.inl (((Nat.dvd_prime Nat.prime_three).mp h₃).resolve_left hp.ne_one)
  · have ht3 : t^3 = 1 := by linear_combination (t - 1) * ht
    have hn : t ≠ 0 := by intro h; simp [h] at ht
    have h := ZMod.orderOf_dvd_card_sub_one hn
    rw [orderOf_eq_prime ht3 he] at h
    right
    have := hp.two_le
    omega

private noncomputable def referenceSlope (q : ℕ) : ZMod q := by
  classical
  exact if h : ∃ t : ZMod q, t ^ 2 + t + 1 = 0 then h.choose else 0

private lemma transfer_zero {q : ℕ} [NeZero q] {a b c : ZMod q}
    (ha : a * c = 0) (he : a.val.gcd q = b.val.gcd q) : b * c = 0 := by
  suffices q ∣ b.val * c.val by
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ _).mpr this
  have hq : q ∣ a.val * c.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ha])
  obtain ⟨m, n, hc, hm, hn⟩ := Nat.exists_coprime a.val q
  have hg := Nat.gcd_pos_of_pos_right a.val (NeZero.pos q)
  have hn' : n ∣ c.val := by
    apply hc.symm.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    calc
      _ = q := (mul_comm ..).trans hn.symm
      _ ∣ a.val * c.val := hq
      _ = _ := (congrArg (· * c.val) hm).trans (by ring)
  exact dvd_trans (dvd_of_eq hn) (by
    rw [mul_comm n, he]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) hn')

private noncomputable def slopeKey {q : ℕ} (t : ZMod q) : ℕ := (t - referenceSlope q).val.gcd q

private lemma slopeKey_spec {q : ℕ} [NeZero q] {s t : ZMod q}
    (hs : s^2+s+1=0) (ht : t^2+t+1=0) (hk : slopeKey s = slopeKey t) : 3*s = 3*t := by
  let a := referenceSlope q
  have ha : a^2+a+1=0 := by
    have h : ∃ v : ZMod q, v^2+v+1=0 := ⟨s, hs⟩
    unfold a referenceSlope
    rw [dif_pos h]
    exact h.choose_spec
  have h₁ : (s-a)*(t+a+1)=0 := transfer_zero (a := t-a) (by linear_combination ht - ha) hk.symm
  have h₂ : (t-a)*(s+a+1)=0 := transfer_zero (a := s-a) (by linear_combination hs - ha) hk
  linear_combination 4*(s-t)*ha - (2*a+1)*h₁ + (2*a+1)*h₂

private lemma norm_determ_eq {q x b y c : ℕ} (hq : 0 < q) (hc : x.Coprime b) (hd : y.Coprime c)
    (hx : eisenNorm x b = q) (hy : eisenNorm y c = q)
    (hk : slopeKey (normSlope q x b) = slopeKey (normSlope q y c))
    (hx4 : x % 4 = y % 4) (hb4 : b % 4 = c % 4) : x * c = y * b := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨hx₁, hx₂⟩ := normSlope_spec hc (dvd_of_eq hx.symm)
  obtain ⟨hy₁, hy₂⟩ := normSlope_spec hd (dvd_of_eq hy.symm)
  have hst := slopeKey_spec hx₂ hy₂ hk
  have h₁ : 3*(x*c) ≡ 3*(y*b) [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    linear_combination (b:ZMod q)*c*hst - 3*c*hx₁ + 3*b*hy₁
  have h₂ : 3*(x*c) ≡ 3*(y*b) [MOD 4] :=
    Nat.ModEq.mul_left _ ((show x ≡ y [MOD 4] from hx4).mul (show c ≡ b [MOD 4] from hb4.symm))
  have hodd : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h
    have := norm_prime Nat.prime_two hc (dvd_trans h (dvd_of_eq hx.symm))
    omega)
  have h₄ : Nat.Coprime 4 q := by simpa using hodd.pow_left 2
  have he := (Nat.modEq_and_modEq_iff_modEq_mul h₄).mp ⟨h₂, h₁⟩
  unfold eisenNorm at hx hy
  have hxc : x * c ≤ q := by nlinarith [sq_nonneg ((x:ℤ) - c)]
  have hyb : y * b ≤ q := by nlinarith [sq_nonneg ((y:ℤ) - b)]
  have := he.eq_of_lt_of_lt (by omega) (by omega)
  omega

private lemma norm_pair_inj {q x b y c : ℕ} (hq : 0 < q) (hc : x.Coprime b) (hd : y.Coprime c)
    (hx : eisenNorm x b = q) (hy : eisenNorm y c = q)
    (hk : slopeKey (normSlope q x b) = slopeKey (normSlope q y c))
    (hx4 : x % 4 = y % 4) (hb4 : b % 4 = c % 4) : x = y ∧ b = c := by
  have h := norm_determ_eq hq hc hd hx hy hk hx4 hb4
  refine ⟨Nat.dvd_antisymm (hc.dvd_of_dvd_mul_right ?_) (hd.dvd_of_dvd_mul_right ?_),
    Nat.dvd_antisymm (hc.symm.dvd_of_dvd_mul_right ?_) (hd.symm.dvd_of_dvd_mul_right ?_)⟩
  · rw [← h]; exact dvd_mul_right ..
  · rw [h]; exact dvd_mul_right ..
  · rw [mul_comm, h]; exact dvd_mul_left ..
  · rw [mul_comm, ← h]; exact dvd_mul_left ..

lemma normPart_dvd (n : ℕ) : normPart n ∣ n := by
  by_cases hn : n = 0
  · rw [hn]; exact dvd_zero _
  have h : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := Nat.prod_factorization_pow_eq_self hn
  exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..)) (dvd_of_eq h)

private lemma dvd_normPart {n x b : ℕ} (hn : n ≠ 0) (hc : x.Coprime b) (h : eisenNorm x b ∣ n) :
    eisenNorm x b ∣ normPart n := by
  have hq : eisenNorm x b ≠ 0 := ne_zero_of_dvd_ne_zero hn h
  have hf := (Nat.factorization_le_iff_dvd hq hn).mpr h
  have h₁ : ∏ p ∈ (eisenNorm x b).primeFactors, p ^ (eisenNorm x b).factorization p =
      eisenNorm x b := Nat.prod_factorization_pow_eq_self hq
  refine dvd_trans (dvd_of_eq h₁.symm) (Finset.prod_dvd_prod_of_dvd _
    (fun p => p ^ n.factorization p) (fun p _ => Nat.pow_dvd_pow p (hf p)) |>.trans ?_)
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro p hp
  obtain ⟨h₁, h₂, _⟩ := Nat.mem_primeFactors.mp hp
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h₁, h₂.trans h, hn⟩, norm_prime h₁ hc h₂⟩

lemma primeFactors_normPart (n : ℕ) : (normPart n).primeFactors ⊆ normPrimes n := by
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨t, ht, hpt⟩ := (h₁.prime.dvd_finsetProd_iff _).mp h₂
  have he : p = t := ((Nat.dvd_prime (Nat.mem_primeFactors.mp
    (Finset.mem_filter.mp ht).1).1).mp (h₁.dvd_of_dvd_pow hpt)).resolve_left h₁.ne_one
  exact he.symm ▸ ht

private lemma sum_norm_primitive {n d : ℕ} (hn : 0 < n) (hd : d ∈ sumDivisors n) :
    ∃ x b g : ℕ, x.Coprime b ∧ n = (2*x+b)*eisenNorm x b * g^3 ∧ d = (2*x+b)*g := by
  obtain ⟨u, v, huv, h, rfl⟩ := (mem_sumDivisors_iff hn).mp hd
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le huv
  obtain ⟨x, b, hc, hu, ht⟩ := Nat.exists_coprime u t
  refine ⟨x, b, u.gcd t, hc, ?_, ?_⟩
  · calc
      n = u^3 + (u+t)^3 := h.symm
      _ = (x*(u.gcd t))^3 + (x*(u.gcd t)+ b*(u.gcd t))^3 := by
        exact congrArg₂ (· + ·) (congrArg (· ^ 3) hu) (congrArg (· ^ 3) (congrArg₂ (· + ·) hu ht))
      _ = _ := by unfold eisenNorm; ring
  · calc
      _ = x*(u.gcd t) + (x*(u.gcd t)+ b*(u.gcd t)) := congrArg₂ (·+·) hu (congrArg₂ (·+·) hu ht)
      _ = _ := by ring

/-- Uniform in the valuations *and number* of the prime divisors of `n` congruent to 2 mod 3.
The two divisors record the primitive norm and a key for a root of `T² + T + 1` modulo it. -/
lemma sumRep_le_normPart {n : ℕ} (hn : 0 < n) :
    sumRep cubes n ≤ 32 * (normPart n).divisors.card ^ 2 := by
  classical
  have hnp := ne_zero_of_dvd_ne_zero hn.ne' (normPart_dvd n)
  have hh : ∀ d, ∃ x b g : ℕ, d ∈ sumDivisors n → x.Coprime b ∧
      n = (2*x+b)*eisenNorm x b * g^3 ∧ d = (2*x+b)*g := by
    intro d
    by_cases hd : d ∈ sumDivisors n
    · obtain ⟨x,b,g,h⟩ := sum_norm_primitive hn hd
      exact ⟨x,b,g,fun _ => h⟩
    · exact ⟨0,0,0,fun h => (hd h).elim⟩
  choose x b g h using hh
  have hq : ∀ d ∈ sumDivisors n, eisenNorm (x d) (b d) ∣ n := by
    intro d hd
    exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_of_eq (h d hd).2.1.symm)
  let D := (normPart n).divisors
  suffices (sumDivisors n).card ≤ (D ×ˢ D ×ˢ Finset.range 4 ×ˢ Finset.range 4).card by
    simp only [D, Finset.card_product, Finset.card_range] at this
    apply (sumRep_le_twice_sumDivisors hn).trans
    exact (Nat.mul_le_mul_left 2 this).trans_eq (by ring)
  refine Finset.card_le_card_of_injOn (fun d =>
    (eisenNorm (x d) (b d), slopeKey (normSlope (eisenNorm (x d) (b d)) (x d) (b d)),
      x d % 4, b d % 4)) ?_ ?_
  · intro d hd
    have hdiv := dvd_normPart hn.ne' (h d hd).1 (hq d hd)
    simp only [Finset.mem_coe, D, Finset.mem_product, Nat.mem_divisors, Finset.mem_range]
    exact ⟨⟨hdiv, hnp⟩, ⟨(Nat.gcd_dvd_right ..).trans hdiv, hnp⟩,
      Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  · intro d hd e he hkey
    simp only [Prod.mk.injEq] at hkey
    obtain ⟨heq, hk, hx4, hb4⟩ := hkey
    rw [heq] at hk
    obtain ⟨hxd, hnd, hdd⟩ := h d hd
    obtain ⟨hxe, hne, hee⟩ := h e he
    have hp := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn.ne' (hq e he))
    obtain ⟨hx,hb⟩ := norm_pair_inj hp hxd hxe heq rfl hk hx4 hb4
    rw [hx,hb] at hnd hdd
    have hpos : 0 < (2*x e + b e)*eisenNorm (x e) (b e) :=
      Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right ..) (dvd_of_eq hne.symm)) hn
    have hg := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp
      (Nat.mul_left_cancel hpos (hnd.symm.trans hne))
    exact hdd.trans ((congrArg (_ * ·) hg).trans hee.symm)

private lemma divisors_card_log {n d k : ℕ} (hn : 2 ≤ n) (hd : d ∣ n) (hk : d.primeFactors.card ≤ k) :
    (d.divisors.card : ℝ) ≤ (4 * Real.log n) ^ k := by
  have hn' : 0 < n := by omega
  have hlog : (1 : ℝ) ≤ 2 * Real.log n := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    linarith [Real.log_two_gt_d9]
  calc
    (d.divisors.card : ℝ) ≤ (4 * Real.log n) ^ d.primeFactors.card := by
      rw [Nat.card_divisors (ne_zero_of_dvd_ne_zero hn'.ne' hd), Nat.cast_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod (by intros; positivity) ?_
      intro p hp
      have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
      have hpow : (2 : ℝ) ^ d.factorization p ≤ n := by
        exact_mod_cast (Nat.pow_le_pow_left hp2 _).trans (Nat.le_of_dvd hn' ((Nat.ordProj_dvd d p).trans hd))
      have hplog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hplog
      push_cast
      nlinarith [Real.log_two_gt_d9]
    _ ≤ (4 * Real.log n) ^ k := pow_le_pow_right₀ (by linarith) hk

lemma sumRep_bound_of_card_normPrimes_le {n k : ℕ} (hn : 2 ≤ n) (hk : (normPrimes n).card ≤ k) :
    (sumRep cubes n : ℝ) ≤ 32 * (4 * Real.log n) ^ (k * 2) := by
  rw [pow_mul]
  have h₁ := divisors_card_log hn (normPart_dvd n)
    ((Finset.card_le_card (primeFactors_normPart n)).trans hk)
  have h₂ : (sumRep cubes n : ℝ) ≤ 32 * ((normPart n).divisors.card : ℝ) ^ 2 := by
    exact_mod_cast sumRep_le_normPart (n := n) (by omega)
  exact h₂.trans (by gcongr)

/-- The divisor bound gives a polylogarithmic estimate when the number of distinct
prime factors is bounded. -/
lemma sumRep_bound_of_card_primeFactors_le {n k : ℕ} (hn : 2 ≤ n) (hk : n.primeFactors.card ≤ k) :
    (sumRep cubes n : ℝ) ≤ 2 * (4 * Real.log n) ^ k := by
  have h₁ : (sumRep cubes n : ℝ) ≤ 2 * (n.divisors.card : ℝ) := by
    exact_mod_cast sumRep_le_divisors (n := n) (by omega)
  exact h₁.trans (mul_le_mul_of_nonneg_left (divisors_card_log hn (dvd_refl n) hk) (by norm_num))

namespace Packing
open Polynomial

private lemma root_label_aux (p : ℕ) [Fact p.Prime] :
    ∃ l : ZMod p → Fin 3, ∀ s t, s^3 = 1 → t^3 = 1 → l s = l t → s = t := by
  classical
  let f : Polynomial (ZMod p) := X^3 - C 1
  have hf : f ≠ 0 := X_pow_sub_C_ne_zero (by decide) _
  let R := f.roots.toFinset
  have hcard : R.card ≤ 3 := (Multiset.toFinset_card_le _).trans
    ((card_roots' f).trans_eq natDegree_X_pow_sub_C)
  let g : R ↪ Fin 3 := (Fintype.equivFin R).toEmbedding.trans
    (Fin.castLEEmb (by simpa using hcard))
  have hmem (s : ZMod p) (hs : s^3 = 1) : s ∈ R := by
    rw [show R = f.roots.toFinset from rfl, Multiset.mem_toFinset, mem_roots hf]
    simp [IsRoot, f, hs]
  refine ⟨fun s => if h : s ∈ R then g ⟨s,h⟩ else 0, ?_⟩
  intro s t hs ht he
  simp only [dif_pos (hmem s hs), dif_pos (hmem t ht)] at he
  exact congrArg Subtype.val (g.injective he)

private noncomputable def branch (p x y : ℕ) : Fin 3 := by
  classical
  exact if h : p.Prime then
    (@root_label_aux p ⟨h⟩).choose (-(x:ZMod p) * (y:ZMod p)⁻¹)
  else 0

private lemma cube_unit {x y p : ℕ} (hp : p.Prime) (hc : x.Coprime y)
    (hd : p ∣ x^3+y^3) : ¬p ∣ y := by
  intro hy
  have hx := hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_pow hy (by decide : 3 ≠ 0))).mpr hd)
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hx hy)

private lemma branch_mod {x y u v p : ℕ} (hp : p.Prime)
    (hc : x.Coprime y) (hc' : u.Coprime v)
    (hd : p ∣ x^3+y^3) (hd' : p ∣ u^3+v^3) (he : branch p x y = branch p u v) :
    x*v ≡ u*y [MOD p] := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have h (a b : ℕ) (hc : a.Coprime b) (hd : p ∣ a^3+b^3) :
      let s := -(a:ZMod p) * (b:ZMod p)⁻¹
      s * b = -a ∧ s^3 = 1 := by
    have hb : (b:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (cube_unit hp hc hd)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    have hs : -(a:ZMod p) * (b:ZMod p)⁻¹ * b = -a := by field_simp
    refine ⟨hs, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero 3 hb)
    rw [← mul_pow, hs]
    linear_combination -hz
  obtain ⟨hx,hs⟩ := h x y hc hd
  obtain ⟨hu,ht⟩ := h u v hc' hd'
  simp only [branch, dif_pos hp] at he
  have hm := (root_label_aux p).choose_spec _ _ hs ht he
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [hm] at hx
  linear_combination (v:ZMod p)*hx - (y:ZMod p)*hu

private lemma gcd_of_cube_aux {g a b : ℕ} (ha : g.Coprime a)
    (h : ∀ p : ℕ, p.Prime → p ∣ g → p ∣ b) (hd : g ∣ b^2 + 3 * a) : g ∣ 3 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hp1 : p ∣ g := dvd_trans (dvd_pow_self p hk0) hk
  have hpb := h p hp hp1
  have hpp : p^min k 2 ∣ 3 := by
    have hg : p^min k 2 ∣ g := (pow_dvd_pow p (min_le_left k 2)).trans hk
    exact (ha.of_dvd_left hg).dvd_of_dvd_mul_right
      ((Nat.dvd_add_iff_right ((pow_dvd_pow p (min_le_right k 2)).trans
        (pow_dvd_pow_of_dvd hpb 2))).mpr (hg.trans hd))
  have : min k 2 < 2 := by
    by_contra! he
    have := Nat.le_of_dvd (by decide : 0 < 3) ((pow_dvd_pow p he).trans hpp)
    nlinarith [hp.two_le]
  rwa [min_eq_left (by omega)] at hpp

private lemma cube_cross_dvd {g a b : ℕ} (ha : g.Coprime (a*b))
    (h : ∀ p : ℕ, p.Prime → p ∣ g → a ≡ b [MOD p]) (hd : a^3 ≡ b^3 [MOD g]) :
    3*a ≡ 3*b [MOD g] := by
  suffices hg : g.gcd (a^2+a*b+b^2) ∣ 3 by
    wlog hab : b ≤ a generalizing a b with H
    · apply Nat.ModEq.symm
      apply H (by rwa [mul_comm]) (fun p hp hp' => (h p hp hp').symm) hd.symm
      · rwa [show b^2+b*a+a^2 = a^2+a*b+b^2 by ring]
      · omega
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
    have he : g ∣ c * ((b+c)^2+(b+c)*b+b^2) := by
      rw [← ZMod.natCast_eq_natCast_iff] at hd
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast at *
      linear_combination hd
    have hf : g ∣ c * 3 := dvd_trans (dvd_mul_gcd_of_dvd_mul he) (Nat.mul_dvd_mul_left _ hg)
    rw [← ZMod.natCast_eq_zero_iff] at hf
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast at *
    linear_combination hf
  let d := g.gcd (a^2+a*b+b^2)
  have h₀ : d ∣ g := Nat.gcd_dvd_left ..
  have hg : d ∣ a^2+a*b+b^2 := Nat.gcd_dvd_right ..
  apply gcd_of_cube_aux (b := a-b + (b-a)) (ha.of_dvd_left h₀)
  · intro p hp hpd
    have he := h p hp (hpd.trans h₀)
    rcases le_total b a with hab | hab
    · rw [Nat.sub_eq_zero_of_le hab, add_zero]
      exact (Nat.modEq_iff_dvd' hab).mp he.symm
    · rw [Nat.sub_eq_zero_of_le hab, zero_add]
      exact (Nat.modEq_iff_dvd' hab).mp he
  · suffices (a-b+(b-a))^2 + 3*(a*b) = a^2+a*b+b^2 by rwa [this]
    rcases le_total b a with hab | hab
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [Nat.sub_eq_zero_of_le (by omega : b ≤ b+c), Nat.add_sub_cancel_left]
      ring
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [Nat.sub_eq_zero_of_le (by omega : a ≤ a+c), Nat.add_sub_cancel_left]
      ring

private lemma cross_mod {n g x y u v : ℕ} (hn : 0 < n) (hg : g ∣ n)
    (h₁ : g ∣ x^3+y^3) (h₂ : g ∣ u^3+v^3)
    (hc : x.Coprime y) (hc' : u.Coprime v)
    (he : ∀ p ∈ n.primeFactors, branch p x y = branch p u v) :
    3*(x*v) ≡ 3*(u*y) [MOD g] := by
  apply cube_cross_dvd
  · apply Nat.coprime_of_dvd
    intro p hp hpg h
    have hy := cube_unit hp hc (hpg.trans h₁)
    have hv := cube_unit hp hc' (hpg.trans h₂)
    have hnx := cube_unit hp hc.symm ((hpg.trans h₁).trans (dvd_of_eq (add_comm ..)))
    have hnu := cube_unit hp hc'.symm ((hpg.trans h₂).trans (dvd_of_eq (add_comm ..)))
    simp only [hp.dvd_mul, hnx, hy, hv, hnu, or_self] at h
  · intro p hp hpg
    exact branch_mod hp hc hc' (hpg.trans h₁) (hpg.trans h₂)
      (he p (Nat.mem_primeFactors.mpr ⟨hp, hpg.trans hg, hn.ne'⟩))
  · rw [← ZMod.natCast_eq_natCast_iff]
    rw [← ZMod.natCast_eq_zero_iff] at h₁ h₂
    push_cast at *
    linear_combination (v:ZMod g)^3*h₁ - (y:ZMod g)^3*h₂

private lemma primitive_same_cross {x y u v : ℕ} (hc : x.Coprime y) (hc' : u.Coprime v)
    (he : x*v = u*y) : x = u ∧ y = v := by
  refine ⟨Nat.dvd_antisymm (hc.dvd_of_dvd_mul_right ?_) (hc'.dvd_of_dvd_mul_right ?_),
    Nat.dvd_antisymm (hc.symm.dvd_of_dvd_mul_right ?_) (hc'.symm.dvd_of_dvd_mul_right ?_)⟩
  · rw [← he]; exact dvd_mul_right ..
  · rw [he]; exact dvd_mul_right ..
  · rw [mul_comm, he]; exact dvd_mul_left ..
  · rw [mul_comm, ← he]; exact dvd_mul_left ..

private def multisetOf {ι : Type} [Fintype ι] (f : ι → ℕ) (s : Finset ι) :=
  ∑ i ∈ s, Multiset.replicate (f i) (some i)

private lemma multisetOf_count {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℕ)
    (s : Finset ι) (i : ι) : (multisetOf f s).count (some i) = if i ∈ s then f i else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [multisetOf]
  | @insert j s hj ih =>
    unfold multisetOf at *
    rw [Finset.sum_insert hj, Multiset.count_add, ih]
    by_cases h : j = i
    · subst j; simp [hj]
    · simp [Multiset.count_replicate, h, Ne.symm h]

private def pack {ι : Type} [Fintype ι] (A : ℕ) (f : ι → ℕ) (hf : ∑ i, f i ≤ A) :
    Sym (Option ι) A :=
  ⟨multisetOf f Finset.univ + Multiset.replicate (A - ∑ i, f i) none, by
    simp only [multisetOf, Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]
    exact Nat.add_sub_of_le hf⟩

private lemma pack_inj {ι : Type} [Fintype ι] {A : ℕ} {f g : ι → ℕ} {hf hg}
    (h : pack A f hf = pack A g hg) : f = g := by
  classical
  funext i
  have he := congrArg (fun s : Sym (Option ι) A => s.val.count (some i)) h
  simpa [pack, multisetOf_count, Multiset.count_replicate] using he

private noncomputable def mass (z p : ℕ) : ℝ := z.factorization p * Real.log p

private lemma mass_nonneg (z p : ℕ) : 0 ≤ mass z p := by
  unfold mass
  cases p with
  | zero => simp
  | succ n => exact mul_nonneg (by positivity) (Real.log_nonneg (by simp))

private lemma mass_sum {n z : ℕ} (hn : 0 < n) (hz : z ∣ n) :
    ∑ p : n.primeFactors, mass z p.val = Real.log z := by
  rw [← Finset.sum_subtype n.primeFactors (fun _ => Iff.rfl) (mass z),
    Real.log_nat_eq_sum_factorization]
  unfold Finsupp.sum
  symm
  apply Finset.sum_subset (Nat.primeFactors_mono hz hn.ne')
  intro p _ hp
  have hz : z.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [hz]

private noncomputable def scale (z : ℕ) : ℕ := ⌊Real.log z⌋₊

private noncomputable def bin (n z : ℕ) (p : n.primeFactors) : ℕ :=
  ⌊((8 * (n.primeFactors.card+1) : ℕ) : ℝ) * mass z p.val / (scale z + 1 : ℝ)⌋₊

private lemma bin_sum {n z : ℕ} (hn : 0 < n) (hz : z ∣ n) :
    ∑ p, bin n z p ≤ 8 * (n.primeFactors.card+1) := by
  let R : ℝ := ((8 * (n.primeFactors.card+1) : ℕ) : ℝ)
  let D : ℝ := scale z + 1
  have hD : 0 < D := by unfold D; positivity
  have h : Real.log z < D := Nat.lt_floor_add_one _
  suffices (∑ p, (bin n z p : ℝ)) ≤ R by
    unfold R at this
    exact_mod_cast this
  calc
    _ ≤ ∑ p : n.primeFactors, R * mass z p / D := by
      apply Finset.sum_le_sum
      intro p _
      exact Nat.floor_le (div_nonneg (mul_nonneg (by positivity) (mass_nonneg _ _)) hD.le)
    _ = R * Real.log z / D := by rw [← Finset.sum_div, ← Finset.mul_sum, mass_sum hn hz]
    _ ≤ R := (div_le_iff₀ hD).mpr (mul_le_mul_of_nonneg_left h.le (by unfold R; positivity))

private lemma bin_gcd {n z w : ℕ} (hn : 0 < n) (hz : z ∣ n) (hw : w ∣ n)
    (hs : scale z = scale w) (hb : bin n z = bin n w) :
    8 * Real.log z ≤ 8 * Real.log (z.gcd w) + (scale z + 1 : ℝ) := by
  let R : ℝ := ((8 * (n.primeFactors.card+1) : ℕ) : ℝ)
  let D : ℝ := scale z + 1
  have hD : 0 < D := by unfold D; positivity
  have hR : 0 < R := by unfold R; positivity
  have h₁ : ∀ p : n.primeFactors, R * mass z p.val ≤ R * mass (z.gcd w) p.val + D := by
    intro p
    have hzm := Nat.factorization_gcd (ne_zero_of_dvd_ne_zero hn.ne' hz)
      (ne_zero_of_dvd_ne_zero hn.ne' hw)
    have hm : mass (z.gcd w) p.val = mass z p.val ∨ mass (z.gcd w) p.val = mass w p.val := by
      simp only [mass, hzm, Finsupp.inf_apply]
      rcases le_total (z.factorization p.val) (w.factorization p.val) with h | h
      · left; rw [inf_eq_left.mpr h]
      · right; rw [inf_eq_right.mpr h]
    rcases hm with h | h
    · rw [h]; linarith
    rw [h]
    have h₂ : (bin n w p : ℝ) ≤ R * mass w p.val / D := by
      dsimp only [D]
      rw [hs]
      apply Nat.floor_le
      exact div_nonneg (mul_nonneg hR.le (mass_nonneg ..)) (by positivity)
    have h₃ : R * mass z p.val / D < (bin n z p : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hb] at h₃
    have h₄ : R * mass z p.val / D ≤ R * mass w p.val / D + 1 := by linarith
    have h₅ := (div_le_iff₀ hD).mp h₄
    rw [add_mul, div_mul_cancel₀ _ hD.ne', one_mul] at h₅
    exact h₅
  have h := Finset.sum_le_sum (s := Finset.univ) (fun p _ => h₁ p)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mass_sum hn hz,
    mass_sum hn ((Nat.gcd_dvd_left ..).trans hz), Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _
    (show (0:ℝ) < n.primeFactors.card+1 by positivity)
  dsimp only [D,R] at *
  push_cast at *
  nlinarith

private lemma small_or_gap {n z w : ℕ} (hn : 0 < n) (hz : z ∣ n) (hw : w ∣ n)
    (hs : scale z = scale w) (hb : bin n z = bin n w) :
    z < 100^3 ∧ w < 100^3 ∨ 27*z*w < (z.gcd w)^3 := by
  have hnz := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn.ne' hz)
  have hnw := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn.ne' hw)
  have h₁ : (scale z:ℝ) ≤ Real.log z := Nat.floor_le (Real.log_nonneg (by exact_mod_cast hnz))
  have h₂ : Real.log w < (scale z : ℝ) + 1 := by rw [hs]; exact Nat.lt_floor_add_one _
  by_cases h : Real.log z < 10
  · left
    have he : ∀ a : ℕ, 0 < a → Real.log a < 11 → a < 100^3 := by
      intro a ha hu
      have ht : Real.log a < Real.log ((2:ℝ)^16) := by
        rw [Real.log_pow]
        push_cast
        linarith [Real.log_two_gt_d9]
      have ha' : (a:ℝ) < 2^16 := (Real.log_lt_log_iff (by positivity) (by positivity)).mp ht
      have : a < 2^16 := by exact_mod_cast ha'
      omega
    exact ⟨he z hnz (by linarith),he w hnw (by linarith)⟩
  · right
    have hg := Nat.gcd_pos_of_pos_left w hnz
    suffices ((3:ℝ)^3 * z * w < ((z.gcd w:ℕ):ℝ)^3) by exact_mod_cast this
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    linarith [bin_gcd hn hz hw hs hb,Real.log_three_lt_d9]

private lemma packing_inj {n x y u v : ℕ} (hn : 0 < n)
    (hx : x^3+y^3 ∣ n) (hu : u^3+v^3 ∣ n) (hc : x.Coprime y) (hc' : u.Coprime v)
    (he : ∀ p ∈ n.primeFactors, branch p x y = branch p u v)
    (hs : scale (x^3+y^3) = scale (u^3+v^3)) (hb : bin n (x^3+y^3) = bin n (u^3+v^3))
    (hx' : x%100 = u%100) (hy' : y%100 = v%100) : x = u ∧ y = v := by
  rcases small_or_gap hn hx hu hs hb with ⟨hz,hw⟩ | h
  · have hxy (a b : ℕ) (h : a^3+b^3 < 100^3) : a < 100 ∧ b < 100 := by
      constructor <;> by_contra! he
      · have := Nat.pow_le_pow_left he 3; omega
      · have := Nat.pow_le_pow_left he 3; omega
    obtain ⟨hx,hy⟩ := hxy _ _ hz
    obtain ⟨hu,hv⟩ := hxy _ _ hw
    omega
  · have hm := cross_mod hn ((Nat.gcd_dvd_left ..).trans hx)
      (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) hc hc' he
    apply primitive_same_cross hc hc'
    have h₁ : 3*(x*v) < (x^3+y^3).gcd (u^3+v^3) := by
      by_contra! hn
      have hh : (3*(x*v))^3 ≤ 27*(x^3+y^3)*(u^3+v^3) := by
        calc
          _ = 27*(x^3+0)*(0+v^3) := by ring
          _ ≤ _ := by gcongr <;> omega
      exact h.not_ge ((Nat.pow_le_pow_left hn 3).trans hh)
    have h₂ : 3*(u*y) < (x^3+y^3).gcd (u^3+v^3) := by
      by_contra! hn
      have hh : (3*(u*y))^3 ≤ 27*(x^3+y^3)*(u^3+v^3) := by
        calc
          _ = 27*(0+y^3)*(u^3+0) := by ring
          _ ≤ _ := by gcongr <;> omega
      exact h.not_ge ((Nat.pow_le_pow_left hn 3).trans hh)
    exact Nat.mul_left_cancel (by decide : 0 < 3) (hm.eq_of_lt_of_lt h₁ h₂)

private noncomputable def profile {n z : ℕ} (hn : 0 < n) (hz : z ∣ n) :
    Sym (Option n.primeFactors) (8 * (n.primeFactors.card+1)) :=
  pack _ (bin n z) (bin_sum hn hz)

private lemma card_pack (n : ℕ) :
    Fintype.card (Sym (Option n.primeFactors) (8 * (n.primeFactors.card+1))) ≤
      256 * (2^9)^n.primeFactors.card := by
  rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_coe]
  refine (Nat.choose_le_two_pow _ _).trans_eq ?_
  rw [← pow_mul, ← show 2^8 = 256 from rfl, ← pow_add]
  congr 1
  omega

private lemma sumDivisors_pack {n : ℕ} (hn : 0 < n) :
    (sumDivisors n).card ≤ (scale n + 1) * (256 * (2^9)^n.primeFactors.card *
        (3^n.primeFactors.card * (100 * 100))) := by
  classical
  let s := sumDivisors n
  have hh (d : s) : ∃ x y g : ℕ, x.Coprime y ∧ (x^3+y^3)*g^3 = n ∧ d.val = (x+y)*g := by
    obtain ⟨u,v,_,he,h⟩ := (mem_sumDivisors_iff hn).mp d.property
    obtain ⟨x,y,hc,hx,hy⟩ := Nat.exists_coprime u v
    refine ⟨x,y,u.gcd v,hc,?_,?_⟩
    · calc
        _ = (x*(u.gcd v))^3 + (y*(u.gcd v))^3 := by ring
        _ = n := (congrArg₂ (fun a b : ℕ => a^3+b^3) hx.symm hy.symm).trans he
    · calc
        _ = x*(u.gcd v)+y*(u.gcd v) := h.symm.trans (congrArg₂ (·+·) hx hy)
        _ = _ := by ring
  choose x y g h using hh
  let N (d : s) := (x d)^3 + (y d)^3
  have hd (d : s) : N d ∣ n := ⟨(g d)^3, (h d).2.1.symm⟩
  have hp (d : s) : 0 < N d := Nat.pos_of_dvd_of_pos (hd d) hn
  have hle (d : s) : scale (N d) < scale n + 1 := Nat.lt_succ_of_le (Nat.floor_mono
    (Real.log_le_log (by exact_mod_cast hp d) (by exact_mod_cast Nat.le_of_dvd hn (hd d))))
  let C := Fin (scale n + 1) × Sym (Option n.primeFactors) (8 * (n.primeFactors.card+1)) ×
    (n.primeFactors → Fin 3) × Fin 100 × Fin 100
  let f (d : s) : C :=
    (⟨scale (N d), hle d⟩, profile hn (hd d), (fun p => branch p (x d) (y d)),
      ⟨x d % 100,Nat.mod_lt _ (by decide)⟩,⟨y d % 100,Nat.mod_lt _ (by decide)⟩)
  have hf : Function.Injective f := by
    intro d e he
    obtain ⟨hs,he⟩ := Prod.mk.inj he
    obtain ⟨hb,he⟩ := Prod.mk.inj he
    obtain ⟨hl,he⟩ := Prod.mk.inj he
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    have hbin : bin n (N d) = bin n (N e) := pack_inj hb
    obtain ⟨h₁,h₂⟩ := packing_inj hn (hd d) (hd e) (h d).1 (h e).1
      (fun p hp => congrFun hl ⟨p,hp⟩) (Fin.mk.inj hs) hbin (Fin.mk.inj hx) (Fin.mk.inj hy)
    have h₃ := (h d).2.1
    rw [h₁,h₂] at h₃
    have h₄ := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp
      (Nat.mul_left_cancel (hp e) (h₃.trans (h e).2.1.symm))
    exact Subtype.ext (by rw [(h d).2.2,(h e).2.2,h₁,h₂,h₄])
  have hcard := Fintype.card_le_of_injective f hf
  simp only [C, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard.trans (by gcongr; exact card_pack n)

end Packing

/-- Bounding each prime's logarithmic contribution, rather than its valuation, makes the
exponential factor here independent of all prime multiplicities, even for nonprimitive pairs. -/
lemma sumRep_le_pack {n : ℕ} (hn : 0 < n) :
    sumRep cubes n ≤ 5120000 * (⌊Real.log n⌋₊ + 1) * 1536 ^ n.primeFactors.card := by
  have h := Packing.sumDivisors_pack hn
  unfold Packing.scale at h
  refine (sumRep_le_twice_sumDivisors hn).trans ((Nat.mul_le_mul_left _ h).trans_eq ?_)
  rw [show 1536 = 2^9*3 from rfl, mul_pow]
  ring

/-- A polylogarithmic bound valid for any `n ≥ 4` with `ω(n) ≤ k log log n`. -/
lemma sumRep_bound_of_loglog {n k : ℕ} (hn : 4 ≤ n)
    (hk : (n.primeFactors.card:ℝ) ≤ k * Real.log (Real.log n)) :
    (sumRep cubes n : ℝ) ≤ 10240000 * (Real.log n)^(8*k+1) := by
  have hlog : (1:ℝ) ≤ Real.log n := by
    have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)^2)
      (show (2:ℝ)^2 ≤ n by exact_mod_cast hn)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  have h8 : Real.log 1536 ≤ 8 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 1536)
      (show (1536:ℝ) ≤ 2^11 by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9]
  have hpow : (1536:ℝ)^n.primeFactors.card ≤ (Real.log n)^(8*k) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    push_cast
    exact (mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg _)).trans
      (by linarith)
  have hfloor : ((⌊Real.log n⌋₊:ℕ):ℝ) ≤ Real.log n := Nat.floor_le (by positivity)
  calc
    _ ≤ 5120000 * (((⌊Real.log n⌋₊:ℕ):ℝ)+1) * 1536^n.primeFactors.card := by
      exact_mod_cast sumRep_le_pack (n := n) (by omega)
    _ ≤ 5120000 * (2*Real.log n) * (Real.log n)^(8*k) := by
      gcongr; linarith
    _ = _ := by rw [pow_succ]; ring


/-- A few prime powers can suffice even if there is no bound on the remaining primes.
The hypothesis on `d` says that it remains a divisor after stripping *any* cube from `n`. -/
lemma sumRep_le_of_large_core {n d : ℕ} (hn : 0 < n) (hd : 27*n*n < d^3)
    (hcore : ∀ a b : ℕ, a * b^3 = n → d ∣ a) :
    sumRep cubes n ≤ 3 ^ d.primeFactors.card := by
  classical
  have hd₀ : d ∣ n := hcore n 1 (by simp)
  have hd₁ := Nat.pos_of_dvd_of_pos hd₀ hn
  let s := (Finset.HasAntidiagonal.antidiagonal n).filter (fun a : ℕ × ℕ => a.1 ∈ cubes ∧ a.2 ∈ cubes)
  have hh (i : s) : ∃ x y b : ℕ, x.Coprime y ∧ (x^3 + y^3)*b^3 = n ∧
      i.val = ((x*b)^3,(y*b)^3) := by
    obtain ⟨hi,⟨u,hu⟩,⟨v,hv⟩⟩ := Finset.mem_filter.mp i.property
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
    obtain ⟨x,y,hc,hx,hy⟩ := Nat.exists_coprime u v
    refine ⟨x,y,u.gcd v,hc,?_,?_⟩
    · rw [add_mul, ← mul_pow, ← mul_pow, ← hx, ← hy, hu, hv]
      exact he
    · rw [← hx, ← hy, hu, hv]
  choose x y b h using hh
  have hdiv (i : s) : d ∣ (x i)^3 + (y i)^3 := hcore _ _ (h i).2.1
  have hle (i : s) : (x i)^3 + (y i)^3 ≤ n := Nat.le_of_dvd hn ⟨_,(h i).2.1.symm⟩
  have hlt (i j : s) : 3*(x i * y j) < d := by
    by_contra! he
    have hi : (x i)^3 ≤ n := by have := hle i; omega
    have hj : (y j)^3 ≤ n := by have := hle j; omega
    apply hd.not_ge
    calc
      _ ≤ (3*(x i * y j))^3 := Nat.pow_le_pow_left he _
      _ = 27 * (x i)^3 * (y j)^3 := by ring
      _ ≤ _ := by gcongr
  let key (i : s) (p : d.primeFactors) := Packing.branch p (x i) (y i)
  have hkey : Function.Injective key := by
    intro i j hij
    have hm := Packing.cross_mod hd₁ (dvd_refl d) (hdiv i) (hdiv j) (h i).1 (h j).1
      (fun p hp => congrFun hij ⟨p,hp⟩)
    obtain ⟨hx,hy⟩ := Packing.primitive_same_cross (h i).1 (h j).1
      (Nat.mul_left_cancel (by decide : 0 < 3) (hm.eq_of_lt_of_lt (hlt i j) (hlt j i)))
    have hi := (h i).2.1
    rw [hx,hy] at hi
    have hp : 0 < (x j)^3 + (y j)^3 := Nat.pos_of_dvd_of_pos ⟨_,(h j).2.1.symm⟩ hn
    have hb := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp
      (Nat.mul_left_cancel hp (hi.trans (h j).2.1.symm))
    exact Subtype.ext (by rw [(h i).2.2,(h j).2.2,hx,hy,hb])
  rw [sumRep_def]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective key hkey

/-- It suffices to control a divisor made up of primes which do not occur cubically in `n`.
There is no restriction on the number or multiplicities of primes outside `d`. -/
lemma sumRep_le_of_large_divisor {n d : ℕ} (hn : 0 < n) (hdn : d ∣ n)
    (hd : 27*n*n < d^3) (hc : ∀ p ∈ d.primeFactors, ¬ p^3 ∣ n) :
    sumRep cubes n ≤ 3 ^ d.primeFactors.card := by
  apply sumRep_le_of_large_core hn hd
  intro a b he
  have hb : d.Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpb
    have hd₀ := ne_zero_of_dvd_ne_zero hn.ne' hdn
    exact hc p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd₀⟩)
      ((pow_dvd_pow_of_dvd hpb 3).trans ((dvd_mul_left ..).trans (dvd_of_eq he)))
  exact (hb.pow_right 3).dvd_of_dvd_mul_right (hdn.trans (dvd_of_eq he.symm))

/-- Polylogarithmic estimate where the prime-count restriction is only imposed on a
large divisor, rather than on `n` itself. -/
lemma sumRep_bound_of_large_divisor {n d k : ℕ} (hn : 4 ≤ n) (hdn : d ∣ n)
    (hd : 27*n*n < d^3) (hc : ∀ p ∈ d.primeFactors, ¬ p^3 ∣ n)
    (hk : (d.primeFactors.card:ℝ) ≤ k * Real.log (Real.log n)) :
    (sumRep cubes n : ℝ) ≤ (Real.log n)^(2*k) := by
  have hlog : (1:ℝ) ≤ Real.log n := by
    have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)^2)
      (show (2:ℝ)^2 ≤ n by exact_mod_cast hn)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  calc
    _ ≤ (3:ℝ)^d.primeFactors.card := by
      exact_mod_cast sumRep_le_of_large_divisor (n := n) (by omega) hdn hd hc
    _ ≤ _ := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow]
      push_cast
      exact (mul_le_mul_of_nonneg_left (show Real.log 3 ≤ 2 by linarith [Real.log_three_lt_d9])
        (Nat.cast_nonneg _)).trans (by linarith)

/--
**Erdős Problem 829 (open).**  Let $A \subseteq \mathbb{N}$ be the set of perfect cubes.  Is
it true that $(1_A \ast 1_A)(n) \ll (\log n)^{O(1)}$?  That is, does there exist a natural
number $C$ such that the number of representations of $n$ as a sum of two cubes is
$O((\log n)^C)$ as $n \to \infty$?
-/
theorem erdos_829 :
    
      ∃ C : ℕ, (fun n : ℕ => (sumRep cubes n : ℝ)) =O[atTop]
        (fun n : ℕ => (Real.log n) ^ C) := by
  sorry

namespace variants

end variants

end Erdos829

theorem Erdos829.erdos_829.disproof : ¬ (type_of% @Erdos829.erdos_829) := sorry
