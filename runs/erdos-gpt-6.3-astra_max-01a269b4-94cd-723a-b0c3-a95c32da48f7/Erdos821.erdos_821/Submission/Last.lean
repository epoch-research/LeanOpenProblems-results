import FormalConjecturesUtil

/-!
# Large fibers of the totient from primes with smooth shifts

For `y` the integer `r`-th root of `x`, take products of `y²` distinct good primes.
The primes in the factorizations of the resulting totients are all at most `y`.
Counting exponent vectors then gives a large fiber by the pigeonhole principle.
-/

namespace E821

open Finset

open scoped Classical in
noncomputable def Good (r x : ℕ) : Finset ℕ :=
  (Finset.range (x+1)).filter fun p => p.Prime ∧ ∀ q ∈ (p-1).primeFactors, q^r ≤ x

def Shift : Prop :=
  ∀ r : ℕ, 10 ≤ r → ∀ N : ℕ, ∃ x : ℕ, N < x ∧ x^(r-1) ≤ (Good r x).card ^ r

/-- If `p` divides `m`, then `p - 1` divides the totient of `m` for `p` prime. -/
private lemma factors_bound (m : ℕ) : m.primeFactors ⊆ range (m.totient + 2) := by
  intro p hp
  obtain ⟨hprime, hdvd, hm⟩ := Nat.mem_primeFactors.mp hp
  have h := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm))
    (Nat.totient_dvd_of_dvd hdvd)
  rw [Nat.totient_prime hprime] at h
  exact mem_range.mpr (by omega)

/-- Euler's product formula now gives a uniform bound for each fiber. -/
private lemma fiber_finite (n : ℕ) : {m : ℕ | m.totient = n}.Finite := by
  apply (Set.finite_Iic (n * (n + 2) ^ (n + 2))).subset
  intro m hm
  change m.totient = n at hm
  subst n
  have h := factors_bound m
  have hc : m.primeFactors.card ≤ m.totient + 2 := by
    simpa only [card_range] using card_le_card h
  change m ≤ m.totient * (m.totient + 2) ^ (m.totient + 2)
  calc
    m ≤ m * ∏ p ∈ m.primeFactors, (p - 1) := by
      apply Nat.le_mul_of_pos_right
      exact prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
    _ = m.totient * ∏ p ∈ m.primeFactors, p := (Nat.totient_mul_prod_primeFactors m).symm
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      exact (prod_le_pow_card _ _ _ fun p hp => (mem_range.mp (h hp)).le).trans
        (Nat.pow_le_pow_right (by omega) hc)

private noncomputable def samples (r x t : ℕ) : Finset ℕ :=
  ((Good r x).powersetCard t).image fun s => ∏ p ∈ s, p

private lemma mem_Good {p r x : ℕ} :
    p ∈ Good r x ↔ p ∈ range (x + 1) ∧ p.Prime ∧ ∀ q ∈ (p - 1).primeFactors, q ^ r ≤ x := by
  simp only [Good, mem_filter]

private lemma primes_of_sample {s : Finset ℕ} {r x : ℕ} (hs : s ⊆ Good r x) :
    ∀ p ∈ s, Nat.Prime p :=
  fun _ hp => (mem_Good.mp (hs hp)).2.1

private lemma card_samples (r x t : ℕ) :
    (samples r x t).card = (Good r x).card.choose t := by
  unfold samples
  rw [card_image_iff.mpr _, card_powersetCard]
  intro s hs u hu he
  have h₁ := Nat.primeFactors_prod (primes_of_sample (mem_powersetCard.mp hs).1)
  have h₂ := Nat.primeFactors_prod (primes_of_sample (mem_powersetCard.mp hu).1)
  exact h₁.symm.trans ((congrArg Nat.primeFactors he).trans h₂)

private lemma sample_bounds {r x t m : ℕ} (hm : m ∈ samples r x t) :
    t ≤ m.totient + 2 ∧ 0 < m.totient ∧ m.totient ≤ x ^ t ∧
      ∀ q ∈ m.totient.primeFactors, q ^ r ≤ x := by
  obtain ⟨s, hs', rfl⟩ := mem_image.mp hm
  obtain ⟨hs, rfl⟩ := mem_powersetCard.mp hs'
  have hpr := primes_of_sample hs
  have hpos : 0 < ∏ p ∈ s, p := prod_pos fun p hp => (hpr p hp).pos
  have hfac := Nat.primeFactors_prod hpr
  refine ⟨?_, Nat.totient_pos.mpr hpos, ?_, ?_⟩
  · have h := card_le_card (factors_bound (∏ p ∈ s, p))
    rwa [hfac, card_range] at h
  · refine (Nat.totient_le _).trans (prod_le_pow_card _ _ _ ?_)
    intro p hp
    exact Nat.le_of_lt_succ (mem_range.mp (mem_Good.mp (hs hp)).1)
  · rw [Nat.totient_eq_div_primeFactors_mul, hfac, Nat.div_self hpos, one_mul]
    intro q hq
    obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
    exact (mem_Good.mp (hs hp)).2.2 q (Nat.mem_primeFactors.mpr
      ⟨hq, hqp, (Nat.sub_pos_of_lt (hpr p hp).one_lt).ne'⟩)

/-- The values obtained by exponent vectors with entries from `0` to `b`
indexed by the integers from `0` to `y`. -/
private def box (y b : ℕ) : Finset ℕ :=
  univ.image fun f : Fin (y + 1) → Fin (b + 1) => ∏ i : Fin (y + 1), (i : ℕ) ^ (f i : ℕ)

private lemma card_box (y b : ℕ) : (box y b).card ≤ (b + 1) ^ (y + 1) := by
  unfold box
  refine le_trans card_image_le ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma mem_box {x y t n : ℕ} (hn : 0 < n) (hu : n ≤ x ^ t)
    (hf : ∀ q ∈ n.primeFactors, q ≤ y) : n ∈ box y (x * t) := by
  have hb : ∀ q, n.factorization q < x * t + 1 := by
    intro q
    apply Nat.lt_succ_of_le
    by_cases hq : q.Prime
    · apply Nat.factorization_le_of_le_pow
      rw [pow_mul]
      exact hu.trans (Nat.pow_le_pow_left (Nat.lt_pow_self hq.one_lt).le t)
    · rw [Nat.factorization_eq_zero_of_not_prime n hq]
      exact Nat.zero_le _
  unfold box
  refine mem_image.mpr ⟨fun i => ⟨n.factorization i, hb i⟩, mem_univ _, ?_⟩
  change (∏ i : Fin (y + 1), (i : ℕ) ^ n.factorization i) = n
  rw [Fin.prod_univ_eq_prod_range (fun q => q ^ n.factorization q)]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  symm
  refine prod_subset (fun q hq => mem_range.mpr (Nat.lt_succ_of_le (hf q hq))) ?_
  intro q _ hq
  have he : n.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
  rw [he, pow_zero]

/-- Count inputs in one fiber and pass from the finite sample to the full fiber. -/
private lemma sample_pigeonhole {r x y t B : ℕ} (hr : r ≠ 0) (hy : y = Nat.nthRoot r x)
    (hB : 0 < B) (h : (x * t + 1) ^ (y + 1) * B ≤ (Good r x).card.choose t) :
    ∃ n : ℕ, t ≤ n + 2 ∧ 0 < n ∧ n ≤ x ^ t ∧ B ≤ {m : ℕ | m.totient = n}.ncard := by
  have maps : ∀ m ∈ samples r x t, m.totient ∈ box y (x * t) := by
    intro m hm
    obtain ⟨_, hn, hu, hf⟩ := sample_bounds hm
    apply mem_box hn hu
    intro q hq
    rw [hy]
    exact (Nat.le_nthRoot_iff hr).mpr (hf q hq)
  have hcard : (box y (x * t)).card * B ≤ (samples r x t).card := by
    rw [card_samples]
    exact (Nat.mul_le_mul_right B (card_box _ _)).trans h
  have hne : (box y (x * t)).Nonempty := by
    unfold box
    exact univ_nonempty.image _
  obtain ⟨n, _, hn⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps hne hcard
  obtain ⟨m, hm'⟩ := card_pos.mp (hB.trans_le hn)
  obtain ⟨hm, rfl⟩ := mem_filter.mp hm'
  obtain ⟨hl, hn', hu, _⟩ := sample_bounds hm
  refine ⟨_, hl, hn', hu, hn.trans ?_⟩
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun a ha => (mem_filter.mp ha).2) (fiber_finite _)

/-- With `r = k + 5`, the supply of primes suffices for at least
`y ^ ((k + 1) * t)` different samples, where `t = y²`. -/
private lemma choose_lower {y k M : ℕ} (hy : 2 ≤ y) (hm : y ^ (k + 4) ≤ M) :
    y ^ ((k + 1) * y ^ 2) ≤ M.choose (y ^ 2) := by
  let t := y ^ 2
  have ht : t ≤ y ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have ha : t * y ^ (k + 1) = y ^ (k + 3) := by
    dsimp [t]
    rw [← pow_add, show 2 + (k + 1) = k + 3 by omega]
  have he : t * y ^ (k + 1) ≤ M + 1 - t := by
    have hb : 2 * y ^ (k + 3) ≤ M := calc
      _ ≤ y * y ^ (k + 3) := Nat.mul_le_mul_right _ hy
      _ = y ^ (k + 4) := (pow_succ' _ _).symm
      _ ≤ M := hm
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
  calc
    t.factorial * y ^ ((k + 1) * t) ≤ t ^ t * (y ^ (k + 1)) ^ t := by
      rw [pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow t)
    _ = (t * y ^ (k + 1)) ^ t := (mul_pow _ _ _).symm
    _ ≤ (M + 1 - t) ^ t := Nat.pow_le_pow_left he _
    _ ≤ M.descFactorial t := Nat.pow_sub_le_descFactorial M t
    _ = t.factorial * M.choose t := Nat.descFactorial_eq_factorial_mul_choose M t

/-- A crude exponent bound of `x * t` costs at most `y ^ t` possibilities in total. -/
private lemma box_bound {x y k : ℕ} (hy : 2 * (k + 8) ≤ y) (hx : x < y ^ (k + 6)) :
    (x * y ^ 2 + 1) ^ (y + 1) ≤ y ^ (y ^ 2) := by
  have hy' : 0 < y := by omega
  have ha : x * y ^ 2 + 1 ≤ y ^ (k + 8) := calc
    _ ≤ y ^ (k + 6) * y ^ 2 := Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ = y ^ (k + 8) := (pow_add _ _ _).symm
  have he : (k + 8) * (y + 1) ≤ y ^ 2 := calc
    _ ≤ (k + 8) * (2 * y) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (k + 8) * y := by ring
    _ ≤ y * y := Nat.mul_le_mul_right y hy
    _ = y ^ 2 := (pow_two y).symm
  calc
    _ ≤ (y ^ (k + 8)) ^ (y + 1) := Nat.pow_le_pow_left ha _
    _ = y ^ ((k + 8) * (y + 1)) := (pow_mul _ _ _).symm
    _ ≤ y ^ (y ^ 2) := Nat.pow_le_pow_right hy' he

private lemma root_bounds {x y r M : ℕ} (hr : r ≠ 0) (hy : y = Nat.nthRoot r x)
    (hy' : 2 ≤ y) (hlarge : 2 ^ r ≤ y) (hm : x ^ (r - 1) ≤ M ^ r) :
    x < y ^ (r + 1) ∧ y ^ (r - 1) ≤ M := by
  have hlo : y ^ r ≤ x := (Nat.le_nthRoot_iff hr).mp hy.le
  have hhi : x < (y + 1) ^ r := by rw [hy]; exact Nat.lt_pow_nthRoot_add_one hr _
  constructor
  · calc
      x < (y + 1) ^ r := hhi
      _ ≤ (y * 2) ^ r := Nat.pow_le_pow_left (by omega) r
      _ = y ^ r * 2 ^ r := mul_pow _ _ _
      _ ≤ y ^ r * y := Nat.mul_le_mul_left _ hlarge
      _ = y ^ (r + 1) := (pow_succ _ _).symm
  · apply (Nat.pow_le_pow_iff_left hr).mp
    calc
      (y ^ (r - 1)) ^ r = (y ^ r) ^ (r - 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ x ^ (r - 1) := Nat.pow_le_pow_left hlo _
      _ ≤ M ^ r := hm

/-- The loss of one power of `y` per chosen prime pays for all possible totients. -/
private lemma large_fiber {k x y : ℕ} (hy : y = Nat.nthRoot (k + 5) x)
    (hy₁ : 2 * (k + 8) ≤ y) (hy₂ : 2 ^ (k + 5) ≤ y)
    (hm : x ^ (k + 5 - 1) ≤ (Good (k + 5) x).card ^ (k + 5)) :
    ∃ n : ℕ, y ^ 2 ≤ n + 2 ∧ 0 < n ∧ n ≤ y ^ ((k + 6) * y ^ 2) ∧
      y ^ (k * y ^ 2) ≤ {m : ℕ | m.totient = n}.ncard := by
  have hr : k + 5 ≠ 0 := by omega
  have hy' : 2 ≤ y := by omega
  obtain ⟨hx, hc⟩ := root_bounds hr hy hy' hy₂ hm
  have hcount : (x * y ^ 2 + 1) ^ (y + 1) * y ^ (k * y ^ 2) ≤
      (Good (k + 5) x).card.choose (y ^ 2) := calc
    _ ≤ y ^ (y ^ 2) * y ^ (k * y ^ 2) := Nat.mul_le_mul_right _ (box_bound hy₁ hx)
    _ = y ^ ((k + 1) * y ^ 2) := by rw [← pow_add, add_mul, one_mul, add_comm]
    _ ≤ _ := choose_lower hy' hc
  obtain ⟨n, hl, hn, hu, hcard⟩ := sample_pigeonhole hr hy (by positivity) hcount
  refine ⟨n, hl, hn, hu.trans ?_, hcard⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx.le _

private lemma real_bound {ε : ℝ} {k y t n c : ℕ} (hε : 0 < ε)
    (hk : 6 < (k : ℝ) * min ε 1) (hy : 2 ≤ y) (ht : 0 < t) (hn : 0 < n)
    (hu : n ≤ y ^ ((k + 6) * t)) (hc : y ^ (k * t) ≤ c) :
    (n : ℝ) ^ (1 - ε) < (c : ℝ) := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  change 6 < (k : ℝ) * δ at hk
  have he : (((k + 6) * t : ℕ) : ℝ) * (1 - δ) < ((k * t : ℕ) : ℝ) := by
    push_cast
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  have hy' : (1 : ℝ) < y := by exact_mod_cast (show 1 < y from hy)
  calc
    (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - δ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n from hn))
      exact sub_le_sub_left (min_le_left ε 1) _
    _ ≤ ((y : ℝ) ^ ((k + 6) * t)) ^ (1 - δ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (sub_nonneg.mpr (min_le_right _ _))
    _ < (y : ℝ) ^ (k * t) := by
      rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ y), ← Real.rpow_natCast _ (k * t)]
      exact Real.rpow_lt_rpow_of_exponent_lt hy' he
    _ ≤ (c : ℝ) := by exact_mod_cast hc

theorem last (H : Shift) : ∀ ε > (0 : ℝ),
    {n : ℕ | (({m : ℕ | Nat.totient m = n}.ncard : ℕ) : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  intro ε hε
  have hpos : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨l, hl⟩ := exists_nat_gt (6 / min ε 1)
  let k := l + 5
  have hk : 6 < (k : ℝ) * min ε 1 :=
    (div_lt_iff₀ hpos).mp (hl.trans_le (Nat.cast_le.mpr (Nat.le_add_right _ _)))
  apply Set.infinite_of_forall_exists_gt
  intro N
  let A := N + 3 + 2 * (k + 8) + 2 ^ (k + 5)
  obtain ⟨x, hx, hm⟩ := H (k + 5) (by dsimp [k]; omega) (A ^ (k + 5))
  let y := Nat.nthRoot (k + 5) x
  have hy : N + 3 + 2 * (k + 8) + 2 ^ (k + 5) ≤ y :=
    (Nat.le_nthRoot_iff (by omega : k + 5 ≠ 0)).mpr hx.le
  have hsize : N + 3 + 2 * (k + 8) ≤ y := (Nat.le_add_right _ _).trans hy
  have hpow : 2 ^ (k + 5) ≤ y := (Nat.le_add_left _ _).trans hy
  have hy' : 2 ≤ y := by omega
  obtain ⟨n, hlow, hn, hu, hc⟩ :=
    large_fiber (y := y) (k := k) rfl (by omega) hpow hm
  refine ⟨n, ?_, ?_⟩
  · exact real_bound hε hk hy' (by positivity) hn hu hc
  · have := Nat.le_self_pow (by decide : 2 ≠ 0) y
    omega

end E821
