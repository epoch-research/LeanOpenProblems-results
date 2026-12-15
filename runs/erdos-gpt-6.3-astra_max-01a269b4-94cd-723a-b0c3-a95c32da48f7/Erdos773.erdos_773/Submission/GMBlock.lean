import Submission.GMData
import Submission.PairCountSoft

/-! # Absolute mass of squarefree Gaussian sieve blocks -/
noncomputable section
open Filter Finset
namespace E773.GM

/-- Once the first coordinate is fixed, the exceptional second coordinates
are contained in a pair of opposite residues. -/
private theorem bad_fiber {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (univ.filter (fun b : ZMod p => ¬ GU.IsU (a,b))).card ≤ 2 := by
  let s := univ.filter (fun b : ZMod p => ¬ GU.IsU (a,b))
  change s.card ≤ 2
  rcases s.eq_empty_or_nonempty with h | ⟨b,hb⟩
  · simp [h]
  have hz (t : ZMod p) (ht : t ∈ s) : a^2 + t^2 = 0 := by
    have hu := (mem_filter.mp ht).2
    rw [GU.isU_prime_iff Fact.out, not_ne_iff] at hu
    exact hu
  have hsub : s ⊆ {b,-b} := by
    intro t ht
    have he : t^2 = b^2 := add_left_cancel ((hz t ht).trans (hz b hb).symm)
    simpa only [mem_insert, mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp he
  exact (card_le_card hsub).trans card_le_two

private theorem unit_count (p : ℕ) [Fact p.Prime] :
    (GU.units p).card ≤ p^2 ∧ p^2 ≤ (GU.units p).card + 2*p := by
  let B := univ.filter (fun z : GU.Pair p => ¬ GU.IsU z)
  have he : (GU.units p).card + B.card = p^2 := by
    rw [← GU.card_pair, ← card_univ]
    exact card_filter_add_card_filter_not GU.IsU
  have hb : B.card ≤ 2*p := by
    unfold B
    rw [card_filter, Fintype.sum_prod_type]
    refine le_trans (b := ∑ _ : ZMod p, 2) (sum_le_sum fun a _ => ?_) ?_
    · simpa only [card_filter] using bad_fiber a
    · simp [ZMod.card, mul_comm]
  omega

/-- The local density correction on units; for `p = 2` use nonemptiness. -/
private theorem unit_error (p : ℕ) [Fact p.Prime] :
    |(p:ℝ)^2 / (GU.units p).card - 1| ≤ 6 / (p:ℝ) := by
  let u : ℝ := (GU.units p).card
  have hu : 1 ≤ u := by unfold u; exact_mod_cast GU.card_units_pos p
  have h₁ : u ≤ (p:ℝ)^2 := by unfold u; exact_mod_cast (unit_count p).1
  have h₂ : (p:ℝ)^2 ≤ u + 2*p := by unfold u; exact_mod_cast (unit_count p).2
  have hp : p.Prime := Fact.out
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hu' : 0 < u := zero_lt_one.trans_le hu
  rw [div_sub_one hu'.ne', abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₁) hu'.le),
    div_le_div_iff₀ hu' hp']
  rcases hp.two_le.eq_or_lt with he | he
  · have he' : (p:ℝ) = 2 := by exact_mod_cast he.symm
    rw [he']
    linarith
  · have hh : (3:ℝ) ≤ p := by exact_mod_cast he
    refine le_trans (b := 2*(p:ℝ)*p) (mul_le_mul_of_nonneg_right (by linarith) hp'.le) ?_
    nlinarith [mul_nonneg hp'.le (sub_nonneg.mpr hh)]

private theorem factor_bound {p : ℕ} (hp : p.Prime) (x : ZZ) :
    |factor p x| ≤ 6 * ((if p ∣ (pyU x).natAbs then p else 1 : ℕ) : ℝ) / p := by
  have : Fact p.Prime := ⟨hp⟩
  have hu : GU.IsU (GU.ofInt p x) ↔ ¬ p ∣ (pyU x).natAbs := by
    rw [GU.isU_prime_iff hp, GU.normSq_ofInt, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  rw [factor, dif_pos hp.ne_zero]
  by_cases hd : p ∣ (pyU x).natAbs
  · rw [if_neg (fun h => hu.mp h hd), if_pos hd, mul_div_cancel_right₀ _
      (Nat.cast_ne_zero.mpr hp.ne_zero)]
    norm_num
  · rw [if_pos (hu.mpr hd), if_neg hd, Nat.cast_one, mul_one]
    exact unit_error p

/-- For squarefree `q`, multiplying the exceptional primes gives the gcd. -/
private theorem exceptional_prod {q n : ℕ} (hq : Squarefree q) (hn : n ≠ 0) :
    (∏ p ∈ q.primeFactors, if p ∣ n then p else 1) = q.gcd n := by
  have he : q.primeFactors.filter (fun p => p ∣ n) = (q.gcd n).primeFactors := by
    rw [Nat.primeFactors_gcd hq.ne_zero hn]
    ext p
    rw [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.1, Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h.1,h.2,hn⟩⟩,
      fun h => ⟨h.1, Nat.dvd_of_mem_primeFactors h.2⟩⟩
  rw [← prod_filter (fun p => p ∣ n) (fun p => p), he,
    Nat.prod_primeFactors_of_squarefree (hq.squarefree_of_dvd (Nat.gcd_dvd_left q n))]

private theorem pow_six_le {q : ℕ} (hq : q ≠ 0) :
    (6:ℝ)^q.primeFactors.card ≤ (q.divisors.card:ℝ)^3 := by
  have h : 2^q.primeFactors.card ≤ q.divisors.card := by
    rw [Nat.card_divisors hq, ← prod_const]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.succ_le_succ (hpr.factorization_pos_of_dvd hq hd)
  calc
    _ ≤ ((2:ℝ)^3)^q.primeFactors.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((2:ℝ)^q.primeFactors.card)^3 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _

private theorem block_bound {q : ℕ} {x : ZZ} (hq : Squarefree q) (hn : (pyU x).natAbs ≠ 0) :
    |block q x| ≤ (q.divisors.card:ℝ)^3 * ((q / q.gcd (pyU x).natAbs : ℕ):ℝ)⁻¹ := by
  let n := (pyU x).natAbs
  have hg : 0 < q.gcd n := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq.ne_zero)
  rw [block, abs_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, 6 * ((if p ∣ n then p else 1 : ℕ):ℝ) / p :=
      prod_le_prod (fun _ _ => abs_nonneg _) fun _ hp => factor_bound (Nat.prime_of_mem_primeFactors hp) x
    _ = (6:ℝ)^q.primeFactors.card * (q.gcd n:ℝ) / q := by
      rw [prod_div_distrib, prod_mul_distrib, prod_const, ← Nat.cast_prod, ← Nat.cast_prod,
        exceptional_prod hq hn, Nat.prod_primeFactors_of_squarefree hq]
    _ ≤ _ := by
      rw [Nat.cast_div (Nat.gcd_dvd_left q n) (Nat.cast_ne_zero.mpr hg.ne'), inv_div,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (pow_six_le hq.ne_zero) (by positivity)

/-- Inject `q` into the pairs `(d,b)` with `d ∣ n` and `1 ≤ b ≤ r` by
`d = gcd(q,n)`, `b = q/d`. The second sum is harmonic. -/
private theorem sum_inv_bound (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (∑ q ∈ squarefrees r, ((q / q.gcd n : ℕ):ℝ)⁻¹) ≤
      (n.divisors.card:ℝ) * (1 + Real.log r) := by
  let f (q : ℕ) := (q.gcd n,q / q.gcd n)
  have hi : Function.Injective f := by
    have h : Function.LeftInverse (fun z : ℕ × ℕ => z.1*z.2) f :=
      fun q => Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
    exact h.injective
  have hs : (squarefrees r).image f ⊆ n.divisors ×ˢ Icc 1 r := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q n,hn⟩,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ (Nat.gcd_dvd_left q n))
        (Nat.gcd_pos_of_pos_left n h₁), (Nat.div_le_self _ _).trans h₂⟩⟩
  calc
    _ = ∑ z ∈ (squarefrees r).image f, (z.2:ℝ)⁻¹ := by rw [sum_image hi.injOn]
    _ ≤ ∑ z ∈ n.divisors ×ˢ Icc 1 r, (z.2:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ = (n.divisors.card:ℝ) * (harmonic r:ℝ) := by
      simp only [sum_product, sum_const, nsmul_eq_mul, harmonic_eq_sum_Icc, Rat.cast_sum,
        Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log r) (by positivity)

private theorem norm_bounds {r : ℕ} (hr : 8 ≤ r) {x : ZZ} (hx : x ∈ shell r) :
    (pyU x).natAbs ≠ 0 ∧ (pyU x).natAbs ≤ r^3 := by
  obtain ⟨hl,hh⟩ := mem_shell.mp hx
  obtain ⟨ha,hb⟩ := max_le_iff.mp hh.le
  rw [pyU, Int.natAbs_add_of_nonneg (sq_nonneg _) (sq_nonneg _), Int.natAbs_pow, Int.natAbs_pow]
  constructor
  · rcases le_max_iff.mp hl with h | h
    · have : 0 < x.1.natAbs := by omega
      positivity
    · have : 0 < x.2.natAbs := by omega
      positivity
  · calc
      _ ≤ (2*r)^2 + (2*r)^2 := Nat.add_le_add (Nat.pow_le_pow_left ha 2) (Nat.pow_le_pow_left hb 2)
      _ = 8*r^2 := by ring
      _ ≤ r*r^2 := Nat.mul_le_mul_right _ hr
      _ = r^3 := by ring

private theorem mild_log_R [Scale] : Mild (val fun i => Real.log (R i)) := by
  apply mild_of_rpow
  intro s hs
  have ht : Tendsto (fun i => (R i:ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp R_grows
  to_ev
  filter_upwards [ht.eventually (isLittleO_log_rpow_atTop hs).eventuallyLE] with i hi
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (R i)) s)] using hi

/-- Absolute convergence bound uniform in the shell point, with a mild loss. -/
theorem blockSize [Scale] : BlockSize := by
  obtain ⟨k,hk,hd⟩ := divisors_mild 3
  refine ⟨fun i => k i ^ 3 * (k i * (1 + Real.log (R i))),
    (hk.pow 3).mul (hk.mul (mild_one.add mild_log_R)), ?_⟩
  filter_upwards [hd, R_atTop 8] with i hi hr
  intro x hx
  obtain ⟨hn,hb⟩ := norm_bounds hr hx
  have hk₀ : 0 ≤ k i := zero_le_one.trans hi.1
  have hr₁ : 1 ≤ R i := by omega
  have hlog : 0 ≤ Real.log (R i) := Real.log_nonneg (by exact_mod_cast hr₁)
  calc
    _ ≤ ∑ q ∈ squarefrees (R i), k i ^ 3 * ((q / q.gcd (pyU x).natAbs : ℕ):ℝ)⁻¹ := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hm,hs⟩ := mem_filter.mp hq
      have hq' : q ≤ R i ^ 3 := (mem_Icc.mp hm).2.trans (Nat.le_self_pow (by decide) _)
      refine (block_bound hs hn).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact pow_le_pow_left₀ (by positivity) (hi.2 q hq') _
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((sum_inv_bound (R i) hn).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (hi.2 _ hb) (by positivity)

end E773.GM
