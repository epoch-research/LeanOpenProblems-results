import Submission.Scales773

/-!
# Two fixed slots in the double-prime square-collision chart

The free roots on opposite sides satisfy a **nonzero signed difference of squares**.
Encoding `(b,d)` by the signed divisor `b-d` costs at most `2 τ(|S|)`, without a
positivity or box hypothesis. `divisorCap` is a single subpower majorant for all
`|S| ≤ 4 N²`. The elementary prime-factorization proof of its subpower growth is
adapted from `CollDel.divisor_card_pow_le`.

For the native endpoints `α π barτ`, `α barπ τ`, one Gaussian representative is
chosen per rational prime norm. There are at most 64 admissible prime divisors
of an endpoint norm, and fixing the endpoint and both norm indices recovers `α`.
`card_fixedSlots_le` bounds the actual record count with *any* two signed slots
fixed. `norm_kernelEntry_le` gives the corresponding probability-normalized
weighted entry bound, and `subpow_kernelCap` its subpower consequence.
-/

namespace Degree773

open Finset Filter

/- ## Signed difference of squares -/

/-- Signed divisors occur in positive/negative pairs (including the empty convention at zero). -/
theorem card_intDivisors (S : ℤ) : S.divisors.card = 2 * S.natAbs.divisors.card := by
  simp only [Int.divisors, card_disjUnion, card_map, two_mul]

/-- At nonzero difference, the signed divisor `b-d` determines the other factor `b+d`
and hence both signed roots. This applies directly to any further restriction of the pairs. -/
theorem card_sqDiff_le {S : ℤ} (hS : S ≠ 0) (s : Finset (ℤ × ℤ))
    (hs : ∀ t ∈ s, t.1 ^ 2 - t.2 ^ 2 = S) : s.card ≤ 2 * S.natAbs.divisors.card := by
  have fac (t) (ht : t ∈ s) : (t.1 - t.2) * (t.1 + t.2) = S := by
    rw [← hs t ht]; ring
  rw [← card_intDivisors]
  apply card_le_card_of_injOn (fun t : ℤ × ℤ => t.1 - t.2)
  · exact fun t ht => Int.mem_divisors.mpr ⟨⟨t.1 + t.2, (fac t ht).symm⟩, hS⟩
  · intro t ht u hu h
    have hn : t.1 - t.2 ≠ 0 := left_ne_zero_of_mul ((fac t ht).symm ▸ hS)
    have h' := (fac t ht).trans (fac u hu).symm
    change t.1 - t.2 = u.1 - u.2 at h
    rw [← h] at h'
    have hsum := mul_left_cancel₀ hn h'
    exact Prod.ext (by omega) (by omega)

/-- If the free roots are natural numbers, their nonnegative sum is already a natural
divisor, so the extra factor 2 disappears. The subtraction is in `ℤ`, not truncated. -/
theorem card_nat_sqDiff_le {S : ℤ} (hS : S ≠ 0) (s : Finset (ℕ × ℕ))
    (hs : ∀ t ∈ s, (t.1 : ℤ) ^ 2 - (t.2 : ℤ) ^ 2 = S) : s.card ≤ S.natAbs.divisors.card := by
  have fac (t) (ht : t ∈ s) : ((t.1 : ℤ) + t.2) * ((t.1 : ℤ) - t.2) = S := by
    rw [← hs t ht]; ring
  apply card_le_card_of_injOn (fun t : ℕ × ℕ => t.1 + t.2)
  · intro t ht
    refine Nat.mem_divisors.mpr ⟨⟨((t.1 : ℤ) - t.2).natAbs, ?_⟩, Int.natAbs_eq_zero.not.mpr hS⟩
    simpa only [Int.natAbs_mul, ← Nat.cast_add, Int.natAbs_natCast] using congrArg Int.natAbs (fac t ht).symm
  · intro t ht u hu h
    have he := (fac t ht).trans (fac u hu).symm
    have hadd : (t.1 : ℤ) + t.2 = (u.1 : ℤ) + u.2 := by exact_mod_cast h
    rw [← hadd] at he
    have hsub := mul_left_cancel₀ (left_ne_zero_of_mul ((fac t ht).symm ▸ hS)) he
    exact Prod.ext (by omega) (by omega)

/-- Ordered signed root pairs in the specified box, with no tacit sign convention. -/
def diffPairs (N : ℕ) (S : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc (-(N : ℤ)) N) ×ˢ (Icc (-(N : ℤ)) N)).filter (fun t => t.1 ^ 2 - t.2 ^ 2 = S)

@[simp] theorem mem_diffPairs {N : ℕ} {S : ℤ} {t : ℤ × ℤ} : t ∈ diffPairs N S ↔
    ((-(N : ℤ) ≤ t.1 ∧ t.1 ≤ N) ∧ (-(N : ℤ) ≤ t.2 ∧ t.2 ≤ N)) ∧ t.1 ^ 2 - t.2 ^ 2 = S := by
  simp [diffPairs]

theorem card_diffPairs_le (N : ℕ) {S : ℤ} (hS : S ≠ 0) :
    (diffPairs N S).card ≤ 2 * S.natAbs.divisors.card :=
  card_sqDiff_le hS _ fun _ ht => (mem_diffPairs.mp ht).2

/-- Fix `a,c` in `a²+b²=c²+d²`. Swapping coordinate names covers every opposite-side choice. -/
def crossPairs (N : ℕ) (a c : ℤ) := diffPairs N (c ^ 2 - a ^ 2)

@[simp] theorem mem_crossPairs {N : ℕ} {a c : ℤ} {t : ℤ × ℤ} : t ∈ crossPairs N a c ↔
    ((-(N : ℤ) ≤ t.1 ∧ t.1 ≤ N) ∧ (-(N : ℤ) ≤ t.2 ∧ t.2 ≤ N)) ∧ a ^ 2 + t.1 ^ 2 = c ^ 2 + t.2 ^ 2 := by
  rw [crossPairs, mem_diffPairs]; omega

theorem sqDiff_ne_zero {a c : ℤ} (hac : a.natAbs ≠ c.natAbs) : c ^ 2 - a ^ 2 ≠ 0 :=
  sub_ne_zero.mpr (fun h => hac (Int.natAbs_eq_iff_sq_eq.mpr h.symm))

theorem card_crossPairs_le (N : ℕ) {a c : ℤ} (hac : a.natAbs ≠ c.natAbs) :
    (crossPairs N a c).card ≤ 2 * (c ^ 2 - a ^ 2).natAbs.divisors.card :=
  card_diffPairs_le N (sqDiff_ne_zero hac)

/-- In the actual signed box the difference is even bounded by `N²`. -/
theorem sqDiff_natAbs_le {a c : ℤ} {N : ℕ} (ha : a.natAbs ≤ N) (hc : c.natAbs ≤ N) :
    (c ^ 2 - a ^ 2).natAbs ≤ N ^ 2 := by
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_pow]
  exact abs_sub_le_of_nonneg_of_le (sq_nonneg c) (Int.natAbs_le_iff_sq_le.mp hc)
    (sq_nonneg a) (Int.natAbs_le_iff_sq_le.mp ha)

/- ## A uniform subpower bound for the divisor function -/

/-- An entirely discrete estimate, with its dependence on the exponent explicit. -/
theorem divisor_card_pow_le {j : ℕ} (hj : 0 < j) (n : ℕ) :
    n.divisors.card ^ j ≤ (j ^ j) ^ (2 ^ j) * n := by
  let B : ℕ := 2 ^ j
  let c : ℕ := j ^ j
  let cost (p : ℕ) := if p < B then c else 1
  have small (e : ℕ) : (e + 1) ^ j ≤ c * 2 ^ e := by
    have hrem := Nat.mod_lt e hj
    have hdiv := Nat.div_add_mod e j
    have hm : e + 1 ≤ j * (e / j + 1) := by rw [Nat.mul_add_one]; omega
    calc
      _ ≤ (j * 2 ^ (e / j)) ^ j := Nat.pow_le_pow_left (hm.trans (Nat.mul_le_mul_left j Nat.lt_two_pow_self)) _
      _ = c * 2 ^ ((e / j) * j) := by rw [mul_pow, pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left c (pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self ..))
  have big (e p : ℕ) (hp : B ≤ p) : (e + 1) ^ j ≤ p ^ e := calc
    _ ≤ (2 ^ e) ^ j := Nat.pow_le_pow_left Nat.lt_two_pow_self j
    _ = B ^ e := by dsimp [B]; rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hp e
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zero_pow hj.ne']
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1) ^ j ≤ cost p * p ^ n.factorization p := by
    by_cases h : p < B
    · rw [show cost p = c by simp [cost, h]]
      exact (small _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
    · simpa [cost, h] using big (n.factorization p) p (not_lt.mp h)
  have hcount : (n.primeFactors.filter (· < B)).card ≤ B := by
    simpa using card_le_card (show n.primeFactors.filter (· < B) ⊆ range B from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)
  have hc : ∏ p ∈ n.primeFactors, cost p ≤ c ^ B := by
    simp only [cost, ← prod_filter, prod_const]
    exact pow_le_pow_right₀ (Nat.one_le_pow j j hj) hcount
  calc
    _ = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ j := by rw [Nat.card_divisors hn, prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (cost p * p ^ n.factorization p) := prod_le_prod' hfac
    _ = (∏ p ∈ n.primeFactors, cost p) * n := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right n hc

/-- A single integer majorant for every divisor count up to `4 N²`. -/
def divisorCap (N : ℕ) : ℕ := (range (4 * N ^ 2 + 1)).sup (fun m => m.divisors.card)

theorem card_divisors_le_cap {m N : ℕ} (hm : m ≤ 4 * N ^ 2) : m.divisors.card ≤ divisorCap N :=
  le_sup (f := fun m : ℕ => m.divisors.card) (mem_range.mpr (Nat.lt_succ_of_le hm))

/-- Finite-scale, natural-power estimate, including any fixed multiplicity from labels or signs. -/
theorem mul_divisorCap_pow_le (A N : ℕ) {j : ℕ} (hj : 0 < j) :
    (A * divisorCap N) ^ j ≤ (A ^ j * (j ^ j) ^ (2 ^ j) * 4) * N ^ 2 := by
  obtain ⟨m, hm, hmx⟩ := (range (4 * N ^ 2 + 1)).exists_mem_eq_sup
    ⟨0, by simp⟩ (fun m => m.divisors.card)
  rw [mul_pow, divisorCap, hmx]
  calc
    _ ≤ A ^ j * ((j ^ j) ^ (2 ^ j) * (4 * N ^ 2)) := Nat.mul_le_mul_left _
      ((divisor_card_pow_le hj m).trans (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (mem_range.mp hm))))
    _ = _ := by ac_rfl

/-- Uniform `N^o(1)`, including the constant `A`, with coefficient 1 in front of `N^ε`. -/
theorem eventually_mul_divisorCap_le (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((A * divisorCap N : ℕ) : ℝ) ≤ (N : ℝ) ^ ε := by
  obtain ⟨j, hj⟩ := exists_nat_gt (3 / ε)
  have hj₀ : 0 < j := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < 3 / ε).trans hj)
  filter_upwards [eventually_ge_atTop (A ^ j * (j ^ j) ^ (2 ^ j) * 4), eventually_ge_atTop 1] with N hC hN
  have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have h : (A * divisorCap N) ^ j ≤ N ^ 3 := calc
    _ ≤ _ := mul_divisorCap_pow_le A N hj₀
    _ ≤ N * N ^ 2 := Nat.mul_le_mul_right _ hC
    _ = _ := by ring
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _) hj₀.ne').mp
  calc
    _ ≤ (N : ℝ) ^ 3 := by exact_mod_cast h
    _ = (N : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
    _ ≤ (N : ℝ) ^ (ε * j) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith [(div_lt_iff₀ hε).mp hj])
    _ = _ := Real.rpow_mul_natCast (Nat.cast_nonneg N) ε j

/-- Ultrafilter version of the uniform integer majorant for the eigenvector lift. -/
theorem subpow_mul_divisorCap {ι : Type*} {U : Ultrafilter ι} {N : ι → ℕ}
    (hN : Tendsto N U atTop) (A : ℕ) :
    Scales773.Subpow U (fun i => (N i : ℝ)) (fun i => ((A * divisorCap (N i) : ℕ) : ℝ)) := by
  intro ε hε
  filter_upwards [hN.eventually (eventually_mul_divisorCap_le A hε)] with i hi
  rwa [abs_of_nonneg (Nat.cast_nonneg _)]

/-- All differences simultaneously, with the natural quadratic range from the box. -/
theorem eventually_diffPairs_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ S : ℤ, S ≠ 0 → S.natAbs ≤ 4 * N ^ 2 → ((diffPairs N S).card : ℝ) ≤ (N : ℝ) ^ ε := by
  filter_upwards [eventually_mul_divisorCap_le 2 hε] with N hN S hS hSN
  apply le_trans _ hN
  exact_mod_cast (card_diffPairs_le N hS).trans (Nat.mul_le_mul_left 2 (card_divisors_le_cap hSN))

theorem eventually_crossPairs_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ a c : ℤ, a.natAbs ≤ N → c.natAbs ≤ N → a.natAbs ≠ c.natAbs →
      ((crossPairs N a c).card : ℝ) ≤ (N : ℝ) ^ ε := by
  filter_upwards [eventually_diffPairs_le hε] with N hN a c ha hc hne
  exact hN _ (sqDiff_ne_zero hne) ((sqDiff_natAbs_le ha hc).trans (by omega))

/- ## Large-prime labels -/

/-- All distinct prime divisors of `m` of size at least the real `N^(1/32)`.
The integer condition also makes sense at small and zero scales. -/
def largePrimes (N m : ℕ) : Finset ℕ := m.primeFactors.filter (fun p => N ≤ p ^ 32)

@[simp] theorem mem_largePrimes {N m p : ℕ} : p ∈ largePrimes N m ↔
    p.Prime ∧ p ∣ m ∧ m ≠ 0 ∧ N ≤ p ^ 32 := by
  simp [largePrimes, and_assoc]

theorem le_pow32_iff_rpow_le (N p : ℕ) : N ≤ p ^ 32 ↔ (N : ℝ) ^ (1 / (32 : ℝ)) ≤ p := by
  have h : ((N : ℝ) ^ (1 / (32 : ℝ))) ^ (32 : ℕ) = N := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 32) (Nat.cast_nonneg _) (by decide)
  have e := pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (1 / (32 : ℝ)))
    (Nat.cast_nonneg p) (n := 32) (by decide)
  rw [h] at e
  rwa [← Nat.cast_le (α := ℝ), Nat.cast_pow]

/-- The factor `2` in `m ≤ 2N²` does **not** cost a 65th prime, even for small `N`:
if at least 65 distinct primes occurred, remove one `p > 2`. The remaining product
is at least `N²`, by raising it to power 32. -/
theorem card_largePrimes_le {N m : ℕ} (hm : m ≤ 2 * N ^ 2) : (largePrimes N m).card ≤ 64 := by
  let L := largePrimes N m
  change L.card ≤ 64
  by_contra! hcard
  obtain ⟨p, hp, hp₂⟩ := L.exists_mem_ne (by omega) 2
  obtain ⟨hprime, _, hm₀, _⟩ := mem_largePrimes.mp hp
  have hpgt : 2 < p := lt_of_le_of_ne hprime.two_le hp₂.symm
  have hN : 0 < N := by by_contra! h; simp [show N = 0 by omega] at hm; omega
  let T := L.erase p
  have hT : 64 ≤ T.card := by dsimp [T]; rw [card_erase_of_mem hp]; omega
  have hprod : N ^ 2 ≤ ∏ q ∈ T, q := by
    apply (Nat.pow_le_pow_iff_left (n := 32) (by decide)).mp
    calc
      (N ^ 2) ^ 32 = N ^ 64 := by rw [← pow_mul]
      _ ≤ N ^ T.card := Nat.pow_le_pow_right hN hT
      _ = ∏ _q ∈ T, N := by simp
      _ ≤ ∏ q ∈ T, q ^ 32 := prod_le_prod' fun q hq => (mem_largePrimes.mp (mem_of_mem_erase hq)).2.2.2
      _ = _ := prod_pow ..
  have hdvd : ∏ q ∈ L, q ∣ m := Finset.prod_primes_dvd m
    (fun _ hq => (mem_largePrimes.mp hq).1.prime) (fun _ hq => (mem_largePrimes.mp hq).2.1)
  apply (lt_irrefl m)
  calc
    m ≤ 2 * N ^ 2 := hm
    _ < p * N ^ 2 := Nat.mul_lt_mul_of_pos_right hpgt (Nat.pow_pos hN)
    _ ≤ p * ∏ q ∈ T, q := Nat.mul_le_mul_left _ hprod
    _ = ∏ q ∈ L, q := L.mul_prod_erase (fun q => q) hp
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm₀) hdvd

/-- Even allowing repeated norms, there are at most `4096` ordered candidate norm labels. -/
theorem card_labelPairs_le {N m : ℕ} (hm : m ≤ 2 * N ^ 2) :
    ((largePrimes N m) ×ˢ (largePrimes N m)).card ≤ 4096 := by
  rw [card_product]
  exact Nat.mul_le_mul (card_largePrimes_le hm) (card_largePrimes_le hm)

/- ## Actual double-prime native records -/

/-- Ordered norm indices and the Gaussian multiplier. There is one chosen Gaussian
representative `π p` per rational prime norm `p`, not one index per factorization. -/
@[ext] structure Record where
  p : ℕ
  q : ℕ
  α : GaussianInt
  deriving DecidableEq

/-- Lower shell cutoff and the exact rational norm, all that the counting argument needs. -/
def GoodPrime (N : ℕ) (π : ℕ → GaussianInt) (p : ℕ) : Prop :=
  p.Prime ∧ N ≤ p ^ 32 ∧ (π p).norm = (p : ℤ)

theorem goodPrime_of_shell {P p : ℕ} {π : ℕ → GaussianInt} (hp : p.Prime) (hlo : P ≤ p)
    (hnorm : (π p).norm = (p : ℤ)) : GoodPrime (P ^ 32) π p :=
  ⟨hp, Nat.pow_le_pow_left hlo _, hnorm⟩

/-- `false` is the left endpoint, `true` the right endpoint. -/
def multiplier (π : ℕ → GaussianInt) (right : Bool) (p q : ℕ) : GaussianInt :=
  if right then star (π p) * π q else π p * star (π q)

def endpoint (π : ℕ → GaussianInt) (right : Bool) (r : Record) : GaussianInt :=
  r.α * multiplier π right r.p r.q

theorem norm_endpoint (π : ℕ → GaussianInt) (right : Bool) (r : Record) :
    (endpoint π right r).norm = r.α.norm * ((π r.p).norm * (π r.q).norm) := by
  cases right <;> simp [endpoint, multiplier]

theorem natAbs_norm_endpoint {π : ℕ → GaussianInt} {N : ℕ} {r : Record}
    (hp : GoodPrime N π r.p) (hq : GoodPrime N π r.q) (right : Bool) :
    (endpoint π right r).norm.natAbs = r.α.norm.natAbs * (r.p * r.q) := by
  simp [norm_endpoint, hp.2.2, hq.2.2, Int.natAbs_mul]

/-- The ordered label of a native record belongs to the Cartesian square of the large
prime divisors of either nonzero endpoint norm. -/
theorem label_mem_of_endpoint {π : ℕ → GaussianInt} {N : ℕ} {r : Record} {z : GaussianInt}
    {right : Bool} (hz : z ≠ 0) (hfix : endpoint π right r = z)
    (hp : GoodPrime N π r.p) (hq : GoodPrime N π r.q) :
    (r.p, r.q) ∈ (largePrimes N z.norm.natAbs) ×ˢ (largePrimes N z.norm.natAbs) := by
  have hm : z.norm.natAbs ≠ 0 := fun h => hz (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp h))
  have hnorm : z.norm.natAbs = r.α.norm.natAbs * (r.p * r.q) := hfix ▸ natAbs_norm_endpoint hp hq right
  refine mem_product.mpr ⟨mem_largePrimes.mpr ⟨hp.1, ?_, hm, hp.2.1⟩,
    mem_largePrimes.mpr ⟨hq.1, ?_, hm, hq.2.1⟩⟩
  · exact ⟨r.α.norm.natAbs * r.q, by rw [hnorm]; dsimp; ac_rfl⟩
  · exact ⟨r.α.norm.natAbs * r.p, by rw [hnorm]; dsimp; ac_rfl⟩

/-- Fixed endpoint and ordered norm label recover the entire native record: the
representatives are functions of the norms, and multiplication by their nonzero
product is injective. No Gaussian UFD or two-square estimate is needed. -/
theorem record_eq_of_label_endpoint {π : ℕ → GaussianInt} {right : Bool} {r s : Record}
    (hr : endpoint π right r ≠ 0) (he : endpoint π right r = endpoint π right s)
    (hlab : (r.p, r.q) = (s.p, s.q)) : r = s := by
  have hp : r.p = s.p := congrArg Prod.fst hlab
  have hq : r.q = s.q := congrArg Prod.snd hlab
  have hmul : multiplier π right r.p r.q ≠ 0 := right_ne_zero_of_mul hr
  apply Record.ext hp hq
  unfold endpoint at he
  rw [← hp, ← hq] at he
  exact mul_right_cancel₀ hmul he

/-- The same-side bound counts *records*, not just possible outputs or distinct labels.
Either whole side can be fixed; any further gates, including fixing all four roots,
only restrict `s`. Thus this is also a constant full-tuple label multiplicity bound. -/
theorem card_fixedSide_le {π : ℕ → GaussianInt} {N : ℕ} {s : Finset Record} {right : Bool}
    {z : GaussianInt} (hz : z ≠ 0) (hm : z.norm.natAbs ≤ 2 * N ^ 2)
    (hgood : ∀ r ∈ s, GoodPrime N π r.p ∧ GoodPrime N π r.q)
    (hfix : ∀ r ∈ s, endpoint π right r = z) : s.card ≤ 4096 := by
  apply le_trans _ (card_labelPairs_le hm)
  apply card_le_card_of_injOn (fun r => (r.p, r.q))
  · exact fun r hr => label_mem_of_endpoint hz (hfix r hr) (hgood r hr).1 (hgood r hr).2
  · intro r hr t ht h
    exact record_eq_of_label_endpoint ((hfix r hr) ▸ hz) ((hfix r hr).trans (hfix t ht).symm) h

/-- Both scalar coordinates are in the signed integer box, including its endpoints. -/
def InBox (N : ℕ) (z : GaussianInt) : Prop := z.re.natAbs ≤ N ∧ z.im.natAbs ≤ N

theorem norm_natAbs_le_of_inBox {N : ℕ} {z : GaussianInt} (hz : InBox N z) : z.norm.natAbs ≤ 2 * N ^ 2 := by
  rw [GaussianInt.natAbs_norm_eq, two_mul, sq]
  exact add_le_add (Nat.mul_le_mul hz.1 hz.1) (Nat.mul_le_mul hz.2 hz.2)

/-- `swap = false` fixes the real coordinate, `true` the imaginary coordinate;
the second projection is always the remaining, still signed, root. -/
def coords (swap : Bool) (z : GaussianInt) : ℤ × ℤ :=
  if swap then (z.im, z.re) else (z.re, z.im)

theorem coords_injective (swap : Bool) : Function.Injective (coords swap) := by
  intro z w h
  cases swap
  · exact Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · exact Zsqrtd.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

@[simp] theorem coords_zero (swap : Bool) : coords swap 0 = (0, 0) := by cases swap <;> rfl

theorem norm_coords (swap : Bool) (z : GaussianInt) :
    z.norm = (coords swap z).1 ^ 2 + (coords swap z).2 ^ 2 := by
  cases swap <;> simp [coords, Zsqrtd.norm, sq, add_comm]

theorem coords_inBox {N : ℕ} {z : GaussianInt} (h : InBox N z) (swap : Bool) :
    (coords swap z).1.natAbs ≤ N ∧ (coords swap z).2.natAbs ≤ N := by
  cases swap
  · exact h
  · exact h.symm

/-- All four opposite-side choices, counting the full native records (including labels
and parameter). Only the left box and the one opposite distinctness needed for `S ≠ 0`
are required. No restrictions on slopes, orientations, or the sign of `S`. -/
theorem card_crossSide_le {π : ℕ → GaussianInt} {N : ℕ} {s : Finset Record} {a c : ℤ}
    {u v : Bool} (hac : a.natAbs ≠ c.natAbs)
    (hgood : ∀ r ∈ s, GoodPrime N π r.p ∧ GoodPrime N π r.q)
    (hbox : ∀ r ∈ s, InBox N (endpoint π false r))
    (hfix : ∀ r ∈ s, (coords u (endpoint π false r)).1 = a ∧ (coords v (endpoint π true r)).1 = c) :
    s.card ≤ 8192 * (c ^ 2 - a ^ 2).natAbs.divisors.card := by
  let holes (r : Record) : ℤ × ℤ := ((coords u (endpoint π false r)).2, (coords v (endpoint π true r)).2)
  have hn (r : Record) : (endpoint π false r).norm = (endpoint π true r).norm := by simp only [norm_endpoint]
  have him : (s.image holes).card ≤ 2 * (c ^ 2 - a ^ 2).natAbs.divisors.card := by
    apply card_sqDiff_le (sqDiff_ne_zero hac)
    intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    have he := hn r
    rw [norm_coords u (endpoint π false r), norm_coords v (endpoint π true r), (hfix r hr).1, (hfix r hr).2] at he
    dsimp only [holes]; omega
  have hfib (t : ℤ × ℤ) (ht : t ∈ s.image holes) : (s.filter (fun r => holes r = t)).card ≤ 4096 := by
    obtain ⟨r, hr, ht'⟩ := mem_image.mp ht
    have hz : endpoint π false r ≠ 0 := by
      intro hz
      have hz' : endpoint π true r = 0 := GaussianInt.norm_eq_zero.mp (by rw [← hn r, hz, Zsqrtd.norm_zero])
      obtain ⟨ha, hc⟩ := hfix r hr
      simp only [hz, hz', coords_zero] at ha hc
      exact hac (ha ▸ hc ▸ rfl)
    apply card_fixedSide_le hz (norm_natAbs_le_of_inBox (hbox r hr))
      (fun t h => hgood t (mem_filter.mp h).1) (right := false)
    intro t' ht''
    obtain ⟨hts, hth⟩ := mem_filter.mp ht''
    apply (coords_injective u)
    exact Prod.ext ((hfix t' hts).1.trans (hfix r hr).1.symm) (congrArg Prod.fst (hth.trans ht'.symm))
  calc
    s.card ≤ 4096 * (s.image holes).card := card_le_mul_card_image s 4096 hfib
    _ ≤ 4096 * (2 * (c ^ 2 - a ^ 2).natAbs.divisors.card) := Nat.mul_le_mul_left _ him
    _ = _ := by ring

/- ## One interface for all six choices of two fixed slots -/

/-- `(right side?, imaginary coordinate?)`. In particular the order `a,b,c,d` is
`(false,false), (false,true), (true,false), (true,true)`. -/
abbrev Slot := Bool × Bool

def root (π : ℕ → GaussianInt) (i : Slot) (r : Record) : ℤ := (coords i.2 (endpoint π i.1 r)).1

/-- The box and exceptional-root gate on an actual double-prime record. We do not
need to exclude `p=q` by hand and do not require the scale to be sufficiently large. -/
structure Native (N : ℕ) (π : ℕ → GaussianInt) (r : Record) : Prop where
  goodP : GoodPrime N π r.p
  goodQ : GoodPrime N π r.q
  bound : ∀ i : Slot, (root π i r).natAbs ≤ N
  nz : ∀ i : Slot, root π i r ≠ 0
  distinct : Function.Injective (fun i : Slot => (root π i r).natAbs)

theorem Native.inBox {N : ℕ} {π : ℕ → GaussianInt} {r : Record} (h : Native N π r) (b : Bool) :
    InBox N (endpoint π b r) := ⟨h.bound (b, false), h.bound (b, true)⟩

/-- The list-style gate used for distinct absolute collisions. Adding `0` at the head
expresses both nonzero roots and distinct absolute roots. -/
theorem native_of_nodup {N : ℕ} {π : ℕ → GaussianInt} {r : Record}
    (hp : GoodPrime N π r.p) (hq : GoodPrime N π r.q)
    (hbox : ∀ b : Bool, InBox N (endpoint π b r))
    (hd : [0, (endpoint π false r).re.natAbs, (endpoint π false r).im.natAbs,
      (endpoint π true r).re.natAbs, (endpoint π true r).im.natAbs].Nodup) : Native N π r := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    not_or, and_true] at hd
  refine ⟨hp, hq, fun i => (coords_inBox (hbox i.1) i.2).1, ?_, ?_⟩
  · rintro ⟨b, u⟩ he
    have h := congrArg Int.natAbs he
    cases b <;> cases u <;> simp only [root, coords, Bool.false_eq_true, if_false, if_true,
      Int.natAbs_zero] at h <;> tauto
  · rintro ⟨b, u⟩ ⟨c, v⟩ he
    cases b <;> cases u <;> cases c <;> cases v <;> first | rfl | (
      simp only [root, coords, Bool.false_eq_true, if_false, if_true] at he; tauto)

/-- A common cap independent of the locations and values of the two fixed signed slots.
It counts all choices of the free slots **with** the multiplicity of the actual records. -/
theorem card_twoSlots_le {π : ℕ → GaussianInt} {N : ℕ} {s : Finset Record}
    {i j : Slot} {a c : ℤ} (hij : i ≠ j) (hnat : ∀ r ∈ s, Native N π r)
    (hfix : ∀ r ∈ s, root π i r = a ∧ root π j r = c) : s.card ≤ 8192 * divisorCap N := by
  obtain he | ⟨r, hr⟩ := s.eq_empty_or_nonempty
  · simp [he]
  have hgood (t) (ht : t ∈ s) := And.intro (hnat t ht).goodP (hnat t ht).goodQ
  have hba : a.natAbs ≤ N := (hfix r hr).1 ▸ (hnat r hr).bound i
  have hbc : c.natAbs ≤ N := (hfix r hr).2 ▸ (hnat r hr).bound j
  have hac : a.natAbs ≠ c.natAbs := by
    rw [← (hfix r hr).1, ← (hfix r hr).2]
    exact (hnat r hr).distinct.ne hij
  rcases i with ⟨i, u⟩; rcases j with ⟨j, v⟩
  by_cases hside : i = j
  · subst j
    have hsame (t) (ht : t ∈ s) : endpoint π i t = endpoint π i r := by
      have he₁ := (hfix t ht).1.trans (hfix r hr).1.symm
      have he₂ := (hfix t ht).2.trans (hfix r hr).2.symm
      cases u <;> cases v <;> first | exact (hij rfl).elim | exact Zsqrtd.ext he₁ he₂ | exact Zsqrtd.ext he₂ he₁
    have hz : endpoint π i r ≠ 0 := by
      intro hz; apply (hnat r hr).nz (i, u); simp [root, hz]
    have hN : 0 < N := lt_of_lt_of_le (Int.natAbs_pos.mpr ((hnat r hr).nz (i, u))) ((hnat r hr).bound (i, u))
    have hcap : (1 : ℕ).divisors.card ≤ divisorCap N := card_divisors_le_cap (show 0 < 4 * N ^ 2 by positivity)
    have hcap' : 1 ≤ divisorCap N := by simpa using hcap
    exact (card_fixedSide_le hz (norm_natAbs_le_of_inBox ((hnat r hr).inBox i)) hgood hsame).trans (by omega)
  · have cross {x y : ℤ} {u' v' : Bool} (hxy : x.natAbs ≠ y.natAbs) (hx : x.natAbs ≤ N) (hy : y.natAbs ≤ N)
        (hf : ∀ t ∈ s, root π (false, u') t = x ∧ root π (true, v') t = y) : s.card ≤ 8192 * divisorCap N :=
      (card_crossSide_le hxy hgood (fun t ht => (hnat t ht).inBox false) hf).trans
        (Nat.mul_le_mul_left _ (card_divisors_le_cap ((sqDiff_natAbs_le hx hy).trans (by omega))))
    cases i <;> cases j
    · exact (hside rfl).elim
    · exact cross hac hba hbc hfix
    · exact cross hac.symm hbc hba (fun t ht => (hfix t ht).symm)
    · exact (hside rfl).elim

/-- The actual fiber finset for use in a kernel or an iterated sum. -/
def fixedSlots (s : Finset Record) (π : ℕ → GaussianInt) (i j : Slot) (a c : ℤ) : Finset Record :=
  s.filter (fun r => root π i r = a ∧ root π j r = c)

theorem card_fixedSlots_le {π : ℕ → GaussianInt} {N : ℕ} {s : Finset Record} {i j : Slot}
    (hij : i ≠ j) (hnat : ∀ r ∈ s, Native N π r) (a c : ℤ) :
    (fixedSlots s π i j a c).card ≤ 8192 * divisorCap N :=
  card_twoSlots_le hij (fun r hr => hnat r (mem_filter.mp hr).1) (fun _ hr => (mem_filter.mp hr).2)

/-- All signed slot choices, fixed values, chosen representatives and finite record sets
simultaneously at each scale, without an `ε`-dependent choice of the charts. -/
theorem eventually_fixedSlots_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ (π : ℕ → GaussianInt) (s : Finset Record) (i j : Slot), i ≠ j →
    (∀ r ∈ s, Native N π r) → ∀ a c : ℤ, ((fixedSlots s π i j a c).card : ℝ) ≤ (N : ℝ) ^ ε := by
  filter_upwards [eventually_mul_divisorCap_le 8192 hε] with N hN π s i j hij hs a c
  exact le_trans (by exact_mod_cast card_fixedSlots_le hij hs a c) hN

/- ## Normalization for the two-stage scalar lift -/

/-- Native weight `p*q/(M² N²)`, expressed as an entry of a kernel relative to
probability on **each of two fixed** signed slots. Thus the numerator includes
`(2N+1)²`, not `(2N+1)^4`. `F` is any test of the remaining data. -/
noncomputable def kernelEntry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N M : ℕ) (s : Finset Record) (π : ℕ → GaussianInt) (i j : Slot) (a c : ℤ) (F : Record → E) : E :=
  ((2 * (N : ℝ) + 1) ^ 2 / ((N : ℝ) ^ 2 * (M : ℝ) ^ 2)) •
    ∑ r ∈ fixedSlots s π i j a c, ((r.p : ℝ) * r.q) • F r

/-- In the rational norm shell `[P,4P]` the weight contributes at most
`144 (P/M)²` after the two-slot probability normalization. -/
noncomputable def kernelCap (N P M : ℕ) : ℝ :=
  144 * ((P : ℝ) / M) ^ 2 * ((8192 * divisorCap N : ℕ) : ℝ)

/-- Works for real and complex frozen slots, with no positivity or independence of `F`.
For a scalar two-stage kernel with two factors bounded by `b`, take `B=b²`. -/
theorem norm_kernelEntry_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P M : ℕ} (hN : 0 < N) (hM : 0 < M) {s : Finset Record} {π : ℕ → GaussianInt}
    {i j : Slot} (hij : i ≠ j) (hnat : ∀ r ∈ s, Native N π r)
    (hhi : ∀ r ∈ s, r.p ≤ 4 * P ∧ r.q ≤ 4 * P) {B : ℝ} (hB : 0 ≤ B)
    {F : Record → E} (hF : ∀ r ∈ s, ‖F r‖ ≤ B) (a c : ℤ) :
    ‖kernelEntry N M s π i j a c F‖ ≤ kernelCap N P M * B := by
  let T := fixedSlots s π i j a c
  let C := 8192 * divisorCap N
  have hc : (T.card : ℝ) ≤ C := by exact_mod_cast card_fixedSlots_le hij hnat a c
  have hsum : ‖∑ r ∈ T, ((r.p : ℝ) * r.q) • F r‖ ≤ (C : ℝ) * ((4 * (P : ℝ)) ^ 2 * B) := calc
    _ ≤ ∑ r ∈ T, ‖((r.p : ℝ) * r.q) • F r‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ T, (4 * (P : ℝ)) ^ 2 * B := by
      refine sum_le_sum fun r ht => ?_
      have hr := (mem_filter.mp ht).1
      rw [norm_smul, Real.norm_of_nonneg (by positivity), sq]
      exact mul_le_mul (mul_le_mul (by exact_mod_cast (hhi r hr).1) (by exact_mod_cast (hhi r hr).2)
        (Nat.cast_nonneg _) (by positivity)) (hF r hr) (norm_nonneg _) (by positivity)
    _ = (T.card : ℝ) * ((4 * (P : ℝ)) ^ 2 * B) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN₀ : (N : ℝ) ≠ 0 := by positivity
  have hM₀ : (M : ℝ) ≠ 0 := by positivity
  have hfactor : (2 * (N : ℝ) + 1) ^ 2 / ((N : ℝ) ^ 2 * (M : ℝ) ^ 2) ≤ 9 / (M : ℝ) ^ 2 := calc
    _ ≤ (3 * (N : ℝ)) ^ 2 / ((N : ℝ) ^ 2 * (M : ℝ) ^ 2) := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = _ := by field_simp; ring
  rw [kernelEntry, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (9 / (M : ℝ) ^ 2) * ((C : ℝ) * ((4 * (P : ℝ)) ^ 2 * B)) :=
      mul_le_mul hfactor hsum (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [C, kernelCap]; ring

/-- The shell count lower bounds with arbitrarily small losses imply a subpower
`P/M` ratio at every reference scale `N ≥ P`. -/
theorem subpow_shellRatio {ι : Type*} {U : Ultrafilter ι} {N P M : ι → ℕ}
    (hP : ∀ᶠ i in U, 0 < P i ∧ P i ≤ N i)
    (hrich : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in U, (P i : ℝ) ^ (1 - δ) ≤ (M i : ℝ)) :
    Scales773.Subpow U (fun i => (N i : ℝ)) (fun i => (P i : ℝ) / M i) := by
  intro ε hε
  filter_upwards [hP, hrich ε hε] with i hi hm
  have hp : 0 < (P i : ℝ) := by exact_mod_cast hi.1
  rw [abs_of_nonneg (div_nonneg hp.le (Nat.cast_nonneg _))]
  calc
    _ ≤ (P i : ℝ) / (P i : ℝ) ^ (1 - ε) := div_le_div_of_nonneg_left hp.le (Real.rpow_pos_of_pos hp _) hm
    _ = (P i : ℝ) ^ (1 : ℝ) / (P i : ℝ) ^ (1 - ε) := by rw [Real.rpow_one]
    _ = (P i : ℝ) ^ ε := by rw [← Real.rpow_sub hp, sub_sub_cancel]
    _ ≤ _ := Real.rpow_le_rpow hp.le (by exact_mod_cast hi.2) hε.le

/-- The normalized two-slot entry cap is subpower on rich prime shells. -/
theorem subpow_kernelCap {ι : Type*} {U : Ultrafilter ι} {N P M : ι → ℕ}
    (hN : Tendsto N U atTop)
    (hRatio : Scales773.Subpow U (fun i => (N i : ℝ)) (fun i => (P i : ℝ) / M i)) :
    Scales773.Subpow U (fun i => (N i : ℝ)) (fun i => kernelCap (N i) (P i) (M i)) := by
  have hX : Tendsto (fun i => (N i : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hN
  exact ((Scales773.Subpow.const hX 144).mul (hRatio.pow 2 hX) hX).mul (subpow_mul_divisorCap hN 8192) hX

end Degree773
