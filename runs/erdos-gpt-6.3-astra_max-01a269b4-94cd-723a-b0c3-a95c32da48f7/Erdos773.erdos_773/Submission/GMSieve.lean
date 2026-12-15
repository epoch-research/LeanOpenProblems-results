import Submission.GMData

/-! # Exact action of the signed sieve on periodic tests -/
noncomputable section
namespace E773.GM
open Finset

private theorem ofInt_congr {k n : ℕ} (hk : k ∣ n) {x y : ZZ}
    (h : GU.ofInt n x = GU.ofInt n y) : GU.ofInt k x = GU.ofInt k y := by
  simpa only [GU.red_ofInt] using congrArg (GU.red hk) h

private theorem factor_congr {p : ℕ} [NeZero p] {x y : ZZ}
    (h : GU.ofInt p x = GU.ofInt p y) : factor p x = factor p y := by
  simp only [factor, dif_pos (NeZero.ne p), h]

theorem periodBlock : PeriodBlock := by
  intro q _ x y h
  unfold block
  refine prod_congr rfl fun p hp => ?_
  have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  exact factor_congr (ofInt_congr (Nat.dvd_of_mem_primeFactors hp) h)

theorem sym_weight (r y : ℕ) : SymWeight (weight r y) := by
  intro c d
  apply congrArg (· / baseMass r)
  refine sum_congr rfl fun q _ => prod_congr rfl fun p hp => ?_
  have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  have h : GU.ofInt p (c, -d) = GU.bar (GU.ofInt p (c, d)) := by simp [GU.ofInt, GU.bar]
  simp only [factor, dif_pos (NeZero.ne p), h, GU.isU_bar_iff]

private theorem ofInt_lift {n : ℕ} [NeZero n] (z : GU.Pair n) :
    GU.ofInt n (liftPair n z) = z := by
  simp [GU.ofInt, liftPair]

private theorem ofInt_lift_red {k n : ℕ} [NeZero n] (hk : k ∣ n) (z : GU.Pair n) :
    GU.ofInt k (liftPair n z) = GU.red hk z := by
  rw [← GU.red_ofInt hk, ofInt_lift]

private theorem resAvg_eq (n : ℕ) [NeZero n] (f : ZZ → ℂ) :
    resAvg n f = GU.avgPairs n (fun z => f (liftPair n z)) := by
  rw [resAvg, dif_pos (NeZero.ne n)]

private theorem resAvg_project {k n : ℕ} [NeZero k] [NeZero n] (hk : k ∣ n)
    {f : ZZ → ℂ} (hf : ∀ x y, GU.ofInt k x = GU.ofInt k y → f x = f y) :
    resAvg n f = resAvg k f := by
  rw [resAvg_eq, resAvg_eq, ← GU.avgPairs_red hk]
  apply congrArg (GU.avgPairs n)
  funext z
  exact hf _ _ (by rw [ofInt_lift, ofInt_lift_red hk])

private theorem factor_sum_zero (p : ℕ) [NeZero p] :
    ∑ z : GU.Pair p, (factor p (liftPair p z) : ℂ) = 0 := by
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero]
  simp only [factor, dif_pos (NeZero.ne p), ofInt_lift, sum_sub_distrib]
  rw [← sum_filter]
  change (∑ _ ∈ GU.units p, (p : ℝ)^2 / (GU.units p).card) - _ = 0
  rw [sum_const, sum_const, card_univ, GU.card_pair, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_pow, mul_one, mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr (GU.card_units_pos p).ne'), sub_self]

/-- By CRT the centered local weight is independent of any test of coprime period. -/
private theorem resAvg_factor_zero {p n : ℕ} [NeZero p] [NeZero n] (hc : p.Coprime n)
    {g : ZZ → ℂ} (hg : ∀ x y, GU.ofInt n x = GU.ofInt n y → g x = g y) :
    resAvg (p * n) (fun x => (factor p x : ℂ) * g x) = 0 := by
  have hp := Nat.dvd_mul_right p n
  have hn := Nat.dvd_mul_left n p
  have hb := (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨GU.red_crt_surjective hp hn hc, by
      rw [Fintype.card_prod (α := GU.Pair p), GU.card_pair, GU.card_pair, GU.card_pair, mul_pow]⟩
  rw [resAvg_eq, GU.avgPairs, Fintype.sum_bijective _ hb _
    (fun z => (factor p (liftPair p z.1) : ℂ) * g (liftPair n z.2)) ?_,
    Fintype.sum_prod_type]
  · dsimp only
    rw [← Fintype.sum_mul_sum, factor_sum_zero, zero_mul, zero_div]
  intro z
  exact congrArg₂ (· * ·) (congrArg Complex.ofReal (factor_congr
    (by rw [ofInt_lift, ofInt_lift_red hp]))) (hg _ _ (by rw [ofInt_lift, ofInt_lift_red hn]))

/-- A squarefree block vanishes against a test modulo `m` unless it divides `m`. -/
private theorem vanish_of_not_dvd {m q : ℕ} [NeZero m] (hs : Squarefree q)
    (hq : ¬ q ∣ m) (f : GU.Pair m → ℂ) :
    resAvg (m * q) (fun x => (block q x : ℂ) * f (GU.ofInt m x)) = 0 := by
  have hn : ¬ q.primeFactors ⊆ m.primeFactors := by
    rwa [← Nat.prod_primeFactors_dvd_iff (NeZero.ne m), Nat.prod_primeFactors_of_squarefree hs]
  obtain ⟨p, hpq, hpm⟩ := Finset.not_subset.mp hn
  have hp := Nat.prime_of_mem_primeFactors hpq
  have hco := hp.coprime_iff_not_dvd.mpr fun h =>
    hpm (Nat.mem_primeFactors.mpr ⟨hp, h, NeZero.ne m⟩)
  obtain ⟨u, rfl⟩ := Nat.dvd_of_mem_primeFactors hpq
  have hpu := Nat.coprime_of_squarefree_mul hs
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero u := ⟨hs.of_mul_right.ne_zero⟩
  have hnpu : p ∉ u.primeFactors := fun h =>
    hp.coprime_iff_not_dvd.mp hpu (Nat.dvd_of_mem_primeFactors h)
  have hblock (x : ZZ) : block (p * u) x = factor p x * block u x := by
    rw [block, Nat.primeFactors_mul hp.ne_zero (NeZero.ne u), hp.primeFactors,
      singleton_union, prod_insert hnpu, block]
  rw [mul_left_comm m p u]
  simp_rw [hblock, Complex.ofReal_mul, mul_assoc]
  refine resAvg_factor_zero (hco.mul_right hpu) fun x y h => ?_
  rw [periodBlock u x y (ofInt_congr (Nat.dvd_mul_left u m) h),
    ofInt_congr (Nat.dvd_mul_right m u) h]

private theorem sqfree_mem {y q : ℕ} (hq : q ∈ squarefrees y) : Squarefree q :=
  (mem_filter.mp hq).2

/-- Squarefree divisors index precisely the terms in the product expansion. -/
private theorem expand_blocks {y m : ℕ} [NeZero m] (hmy : m ≤ y) (x : ZZ) :
    (∑ q ∈ squarefrees y with q ∣ m, block q x) =
      ∏ p ∈ m.primeFactors, (factor p x + 1) := by
  rw [prod_add_one]
  have hp (s : Finset ℕ) (hs : s ∈ m.primeFactors.powerset) (p : ℕ) (h : p ∈ s) :
      p.Prime := Nat.prime_of_mem_primeFactors (mem_powerset.mp hs h)
  refine sum_bij' (fun q _ => q.primeFactors) (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hq => mem_powerset.mpr (Nat.primeFactors_mono (mem_filter.mp hq).2 (NeZero.ne m))
  · intro s hs
    have hsf : Squarefree (∏ p ∈ s, p) := by
      refine squarefree_prod_of_pairwise_isCoprime ?_ fun p h => (hp s hs p h).prime.squarefree
      intro p h₁ q h₂ hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp s hs p h₁) (hp s hs q h₂)).mpr hne)
    have hd : (∏ p ∈ s, p) ∣ m :=
      (prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd m)
    refine mem_filter.mpr ⟨?_, hd⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hsf.ne_zero,
      (Nat.le_of_dvd (NeZero.pos m) hd).trans hmy⟩, hsf⟩
  · exact fun _ hq => Nat.prod_primeFactors_of_squarefree (sqfree_mem (mem_filter.mp hq).1)
  · exact fun s hs => Nat.primeFactors_prod (hp s hs)
  · exact fun _ _ => rfl

private def unitValue (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (factor p (1, 0) + 1)

private theorem local_product (m : ℕ) [NeZero m] (z : GU.Pair m) :
    (∏ p ∈ m.primeFactors, (factor p (liftPair m z) + 1)) =
      if GU.IsU z then unitValue m else 0 := by
  by_cases hz : GU.IsU z
  · rw [if_pos hz]
    refine prod_congr rfl fun p hp => ?_
    have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    have hu : GU.IsU (GU.ofInt p (liftPair m z)) := by
      rw [ofInt_lift_red (Nat.dvd_of_mem_primeFactors hp)]
      exact hz.red _
    have h1 : GU.IsU (GU.ofInt p (1, 0)) := by simp [GU.ofInt]
    simp only [factor, dif_pos (NeZero.ne p), if_pos hu, if_pos h1]
  · rw [if_neg hz]
    rw [GU.isU_iff_forall_prime] at hz
    push Not at hz
    obtain ⟨p, hp, hpm, hbad⟩ := hz
    refine prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp, hpm, NeZero.ne m⟩) ?_
    simp [factor, hp.ne_zero, ofInt_lift_red hpm, hbad]

/-- Project the surviving terms to `m`; their sum gives a constant on the units. -/
private theorem sieve_action {y m : ℕ} [NeZero m] (hmy : m ≤ y) (f : GU.Pair m → ℂ) :
    (∑ q ∈ squarefrees y, resAvg (m * q) (fun x => (block q x : ℂ) * f (GU.ofInt m x))) =
      (unitValue m : ℂ) * (∑ z ∈ GU.units m, f z) / (m : ℂ)^2 := by
  let S := (squarefrees y).filter (· ∣ m)
  let g := fun q => resAvg (m * q) (fun x => (block q x : ℂ) * f (GU.ofInt m x))
  calc
    _ = ∑ q ∈ S, g q := by
      refine (sum_subset (filter_subset ..) ?_).symm
      exact fun q hq hn => vanish_of_not_dvd (sqfree_mem hq)
        (fun h => hn (mem_filter.mpr ⟨hq, h⟩)) f
    _ = ∑ q ∈ S, GU.avgPairs m (fun z => (block q (liftPair m z) : ℂ) * f z) := by
      refine sum_congr rfl fun q hq => ?_
      have hqm := (mem_filter.mp hq).2
      have : NeZero q := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne m) hqm⟩
      dsimp only [g]
      rw [resAvg_project (Nat.dvd_mul_right m q) ?_, resAvg_eq]
      · simp_rw [ofInt_lift]
      · intro x y h
        rw [periodBlock q x y (ofInt_congr hqm h), h]
    _ = _ := by
      simp only [GU.avgPairs, ← sum_div]
      rw [sum_comm, GU.units, sum_filter, mul_sum]
      apply congrArg (· / (m : ℂ)^2)
      refine sum_congr rfl fun z _ => ?_
      rw [← sum_mul, ← Complex.ofReal_sum, expand_blocks hmy, local_product]
      by_cases hz : GU.IsU z <;> simp [hz]

/-- Test the sieve on `1` to compute the normalization without counting the units. -/
private theorem sieve_const {y : ℕ} (m : ℕ) [NeZero m] (hy : 1 ≤ y) :
    (∑ q ∈ squarefrees y, resAvg (m * q) (fun x => (block q x : ℂ) * 1)) = 1 := by
  have h1 : 1 ∈ squarefrees y := by simp [squarefrees, hy]
  rw [sum_eq_single_of_mem 1 h1]
  · simp [resAvg_eq, block]
  · intro q hq hn
    have hs := sqfree_mem hq
    have : NeZero q := ⟨hs.ne_zero⟩
    rw [resAvg_project (Nat.dvd_mul_left q m) ?_]
    · simpa only [one_mul] using vanish_of_not_dvd hs (fun h => hn (Nat.dvd_one.mp h))
        (fun _ : GU.Pair 1 => (1 : ℂ))
    · intro x y h
      rw [periodBlock q x y h]

theorem sieveIdentity : SieveIdentity := by
  intro y m _ hmy f
  have h := (sieve_action hmy (fun _ => 1)).symm.trans (sieve_const m (NeZero.one_le.trans hmy))
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  rw [sieve_action hmy, GU.avgUnits, eq_div_iff (Nat.cast_ne_zero.mpr (GU.card_units_pos m).ne'),
    div_mul_eq_mul_div, mul_right_comm, mul_div_right_comm, h, one_mul]

end E773.GM
