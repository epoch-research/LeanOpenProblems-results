import Submission.Elementary
import Submission.PrimeIntervalDensity

/-!
# Unbounded inverse Euler-totient multiplicity

For a finite separated set of primes `P`, put `L = ∏ p ∈ P, (p-1)`.
Every subset `S ⊆ P` gives the input
`L * (∏ p ∈ S, p) * (∏ p ∈ P \ S, (p-1))`.
All have totient `φ(L)*L`, and prime divisibility recovers `S`.

To obtain arbitrarily many separated odd primes above any bound, we use
Dirichlet's theorem: a new prime chosen to be `2` modulo the product of the
previous primes is separated from them in both directions. Choosing at least
one prime above `N + 1` also makes `φ(L)*L > N`.

The quantitative results below additionally choose a dense separated set from
a dyadic prime interval using Chebyshev bounds.  They still fall short of the
near-linear multiplicity conjectured in Erdős Problem 821.
-/

namespace Erdos821.Unbounded

open Finset

/-- A prime set whose members never divide the predecessor of a member. -/
def SeparatedPrimeSet (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, p.Prime) ∧ (∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1)

/-- The product of all prime predecessors. -/
def base (P : Finset ℕ) : ℕ := P.prod (fun p => p - 1)

/-- The member of the common fiber indexed by a subset of the prime set. -/
def input (P S : Finset ℕ) : ℕ :=
  base P * S.prod id * (P \ S).prod (fun p => p - 1)

/-- Multiplication by a divisor of the base scales the totient by that divisor. -/
theorem totient_mul_of_dvd {a b : ℕ} (hab : a ∣ b) :
    Nat.totient (b * a) = a * Nat.totient b := by
  by_cases ha : a = 0
  · subst a
    simp
  · have h := Nat.totient_gcd_mul_totient_mul a b
    rw [Nat.gcd_eq_left hab] at h
    have hpos : 0 < Nat.totient a := Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha)
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      Nat.totient a * Nat.totient (b * a) =
          Nat.totient a * Nat.totient (a * b) := by rw [Nat.mul_comm b a]
      _ = Nat.totient a * Nat.totient b * a := h
      _ = Nat.totient a * (a * Nat.totient b) := by ac_rfl

/-- The totient of a product of distinct primes is the product of their
predecessors. -/
theorem totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (S.prod id) = S.prod (fun p => p - 1) := by
  have hpos : 0 < S.prod id := Finset.prod_pos (fun p hp => (hS p hp).pos)
  have hfac : (S.prod id).primeFactors = S := Nat.primeFactors_prod hS
  rw [Nat.totient_eq_div_primeFactors_mul, hfac]
  change (S.prod id / S.prod id) * S.prod (fun p => p - 1) = _
  rw [Nat.div_self hpos, one_mul]

/-- The base is always positive. -/
theorem base_pos {P : Finset ℕ} (hP : SeparatedPrimeSet P) : 0 < base P := by
  apply Finset.prod_pos
  intro p hp
  have h := (hP.1 p hp).two_le
  omega

/-- No chosen prime divides the base. -/
theorem coprime_base {P : Finset ℕ} (hP : SeparatedPrimeSet P)
    {p : ℕ} (hp : p ∈ P) : p.Coprime (base P) := by
  apply Nat.Coprime.prod_right
  intro q hq
  exact ((hP.1 p hp).coprime_iff_not_dvd).mpr (hP.2 p hp q hq)

/-- Every subset produces exactly the same totient. -/
theorem input_totient {P S : Finset ℕ} (hP : SeparatedPrimeSet P) (hS : S ⊆ P) :
    Nat.totient (input P S) = Nat.totient (base P) * base P := by
  have hA : (P \ S).prod (fun p => p - 1) ∣ base P := by
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.sdiff_subset)
  have hB : (base P).Coprime (S.prod id) := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact (coprime_base hP (hS hp)).symm
  have hAB : ((P \ S).prod (fun p => p - 1)).Coprime (S.prod id) :=
    Nat.Coprime.of_dvd_left hA hB
  have hprod : (P \ S).prod (fun p => p - 1) * S.prod (fun p => p - 1) = base P :=
    Finset.prod_sdiff hS
  calc
    Nat.totient (input P S) =
        Nat.totient ((base P * (P \ S).prod (fun p => p - 1)) * S.prod id) := by
      congr 1
      dsimp [input]
      ac_rfl
    _ = Nat.totient (base P * (P \ S).prod (fun p => p - 1)) *
        Nat.totient (S.prod id) := Nat.totient_mul (hB.mul_left hAB)
    _ = ((P \ S).prod (fun p => p - 1) * Nat.totient (base P)) *
        S.prod (fun p => p - 1) := by
      rw [totient_mul_of_dvd hA,
        totient_prod_primes (fun p hp => hP.1 p (hS hp))]
    _ = Nat.totient (base P) *
        ((P \ S).prod (fun p => p - 1) * S.prod (fun p => p - 1)) := by ac_rfl
    _ = Nat.totient (base P) * base P := by rw [hprod]

/-- The divisibility pattern of an input by the chosen primes is its subset. -/
theorem dvd_input_iff {P S : Finset ℕ} (hP : SeparatedPrimeSet P) (hS : S ⊆ P)
    {p : ℕ} (hp : p ∈ P) : p ∣ input P S ↔ p ∈ S := by
  constructor
  · intro hd
    by_contra hnot
    have hB : p.Coprime (S.prod id) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply (Nat.coprime_primes (hP.1 p hp) (hP.1 q (hS hq))).mpr
      intro heq
      subst q
      exact hnot hq
    have hA : (P \ S).prod (fun p => p - 1) ∣ base P :=
      Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
    have hcop := ((coprime_base hP hp).mul_right hB).mul_right
      (Nat.Coprime.of_dvd_right hA (coprime_base hP hp))
    exact ((hP.1 p hp).coprime_iff_not_dvd.mp hcop) hd
  · intro hpS
    have hd : p ∣ S.prod id := by
      simpa only [id_eq] using (Finset.dvd_prod_of_mem id hpS)
    dsimp [input]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _

/-- Subset-indexed inputs are distinct. -/
theorem input_injOn {P : Finset ℕ} (hP : SeparatedPrimeSet P) :
    Set.InjOn (input P) ↑P.powerset := by
  intro S hS T hT heq
  have hSP : S ⊆ P := Finset.mem_powerset.mp hS
  have hTP : T ⊆ P := Finset.mem_powerset.mp hT
  ext p
  by_cases hp : p ∈ P
  · rw [← dvd_input_iff hP hSP hp, ← dvd_input_iff hP hTP hp, heq]
  · have hs : p ∉ S := fun h => hp (hSP h)
    have ht : p ∉ T := fun h => hp (hTP h)
    simp [hs, ht]

/-- A separated set of `k` primes supplies `2^k` distinct totient preimages. -/
theorem fiberCount_lower_bound (P : Finset ℕ) (hP : SeparatedPrimeSet P) :
    2 ^ P.card ≤ Erdos821.fiberCount (Nat.totient (base P) * base P) := by
  classical
  let A := P.powerset.image (input P)
  have hsub : (↑A : Set ℕ) ⊆
      {m : ℕ | Nat.totient m = Nat.totient (base P) * base P} := by
    intro m hm
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hm
    exact input_totient hP (Finset.mem_powerset.mp hS)
  have hbound := Set.ncard_le_ncard hsub
    (Erdos821.totient_fiber_finite (Nat.totient (base P) * base P))
  rw [Set.ncard_coe_finset] at hbound
  change A.card ≤ Erdos821.fiberCount (Nat.totient (base P) * base P) at hbound
  dsimp [A] at hbound
  rw [Finset.card_image_of_injOn (input_injOn hP), Finset.card_powerset] at hbound
  exact hbound

/-- Explicit size and multiplicity bounds from any separated prime set in
`(X,4X]`.  In particular, the lower multiplicity bound is exponential in the
number of selected primes. -/
theorem separated_fiber_bounds (P : Finset ℕ) (X : ℕ) (hP : SeparatedPrimeSet P)
    (hlow : ∀ p ∈ P, X < p) (hhigh : ∀ p ∈ P, p ≤ 4 * X) :
    X ^ P.card ≤ Nat.totient (base P) * base P ∧
      Nat.totient (base P) * base P ≤ (4 * X) ^ (2 * P.card) ∧
      2 ^ P.card ≤ Erdos821.fiberCount (Nat.totient (base P) * base P) := by
  have hLlow : X ^ P.card ≤ base P := by
    apply Finset.pow_card_le_prod
    intro p hp
    have h := hlow p hp
    omega
  have hLhigh : base P ≤ (4 * X) ^ P.card := by
    apply Finset.prod_le_pow_card
    intro p hp
    have h := hhigh p hp
    omega
  have hφpos : 0 < Nat.totient (base P) := Nat.totient_pos.mpr (base_pos hP)
  have hnlow : base P ≤ Nat.totient (base P) * base P :=
    Nat.le_mul_of_pos_left (base P) hφpos
  have hnhigh : Nat.totient (base P) * base P ≤ (4 * X) ^ (2 * P.card) := by
    calc
      Nat.totient (base P) * base P ≤ base P * base P :=
        Nat.mul_le_mul_right _ (Nat.totient_le _)
      _ ≤ (4 * X) ^ P.card * (4 * X) ^ P.card := Nat.mul_self_le_mul_self hLhigh
      _ = (4 * X) ^ (2 * P.card) := by rw [two_mul, pow_add]
  exact ⟨hLlow.trans hnlow, hnhigh, fiberCount_lower_bound P hP⟩

/-- Every sufficiently large `X` admits a separated prime set whose size is at
least `(log 2 / 4) X / log X`, and whose common totient has the explicit
power bounds above. -/
theorem eventually_dense_separated_fiber :
    ∀ᶠ X : ℕ in Filter.atTop, ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ X < p ∧ p ≤ 4 * X) ∧
      SeparatedPrimeSet P ∧
      (Real.log 2 / 4) * (X : ℝ) ≤ (P.card : ℝ) * Real.log X ∧
      X ^ P.card ≤ Nat.totient (base P) * base P ∧
      Nat.totient (base P) * base P ≤ (4 * X) ^ (2 * P.card) ∧
      2 ^ P.card ≤ Erdos821.fiberCount (Nat.totient (base P) * base P) := by
  filter_upwards [PrimeInterval.eventually_exists_dense_separated] with X hX
  obtain ⟨P, hprime, hsep, hdense⟩ := hX
  have hP : SeparatedPrimeSet P := ⟨fun p hp => (hprime p hp).1, hsep⟩
  have hb := separated_fiber_bounds P X hP (fun p hp => (hprime p hp).2.1)
    (fun p hp => (hprime p hp).2.2)
  exact ⟨P, hprime, hP, hdense, hb⟩

/-- Finite separated prime sets, all exceeding a prescribed bound. Dirichlet's
theorem supplies a new prime congruent to 2 modulo the product of the old
primes; it is then separated from them in both directions. -/
theorem exists_separated_prime_set (k B : ℕ) :
    ∃ P : Finset ℕ, P.card = k ∧
      (∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ B < p) ∧
      (∀ p ∈ P, ∀ q ∈ P, ¬p ∣ q - 1) := by
  classical
  induction k with
  | zero =>
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨P, hcard, hprime, hsep⟩ := ih
    let D : ℕ := P.prod id
    have hDpos : 0 < D := by
      apply Finset.prod_pos
      intro p hp
      exact (hprime p hp).1.pos
    have hDodd : Odd D := by
      apply Finset.prod_induction id Odd (fun _ _ ha hb => ha.mul hb) (by norm_num)
      intro p hp
      exact ((hprime p hp).1.odd_iff).mpr (hprime p hp).2.1
    obtain ⟨q, hqbig, hqprime, hqmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (max 2 (max B (P.sup id)))
        (q := D) (a := 2) hDpos.ne' (Nat.coprime_two_left.mpr hDodd)
    have hq3 : 3 ≤ q := by omega
    have hqB : B < q := by omega
    have hqP : ∀ p ∈ P, p < q := by
      intro p hp
      have := Finset.le_sup (f := id) hp
      simp only [id_eq] at this
      omega
    have hqnot : q ∉ P := by
      intro hq
      exact (lt_irrefl q) (hqP q hq)
    have hnewold : ∀ p ∈ P, ¬q ∣ p - 1 := by
      intro p hp
      apply Nat.not_dvd_of_pos_of_lt
      · have := (hprime p hp).1.two_le
        omega
      · have := hqP p hp
        omega
    have holdnew : ∀ p ∈ P, ¬p ∣ q - 1 := by
      intro p hp hpdiv
      have hpD : p ∣ D := by
        change p ∣ P.prod id
        exact Finset.dvd_prod_of_mem id hp
      have hmodp : q ≡ 2 [MOD p] := hqmod.of_dvd hpD
      have hpdiv2 : p ∣ q - 2 := hmodp.symm.dvd'
      have hdiff : (q - 1) - (q - 2) = 1 := by omega
      have hpone : p ∣ 1 := by
        rw [← hdiff]
        exact Nat.dvd_sub hpdiv hpdiv2
      exact (hprime p hp).1.not_dvd_one hpone
    have hself : ¬q ∣ q - 1 := by
      apply Nat.not_dvd_of_pos_of_lt <;> omega
    refine ⟨insert q P, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hqnot, hcard]
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨hqprime, hq3, hqB⟩
      · exact hprime p hp
    · intro p hpNew r hrNew
      rcases Finset.mem_insert.mp hpNew with hpq | hpOld
      · subst p
        rcases Finset.mem_insert.mp hrNew with hrq | hrOld
        · subst r
          exact hself
        · exact hnewold r hrOld
      · rcases Finset.mem_insert.mp hrNew with hrq | hrOld
        · subst r
          exact holdnew p hpOld
        · exact hsep p hpOld r hrOld

/-- A separated prime family gives an output above `N` with at least
`2^(k+1)` inverse totients. The output is exactly `φ(L) * L`. -/
theorem exists_large_separated_fiber (k N : ℕ) :
    ∃ P : Finset ℕ, P.card = k + 1 ∧
      (∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ N + 1 < p) ∧
      SeparatedPrimeSet P ∧
      N < Nat.totient (base P) * base P ∧
      2 ^ (k + 1) ≤ Erdos821.fiberCount (Nat.totient (base P) * base P) := by
  obtain ⟨P, hcard, hprime, hsep⟩ := exists_separated_prime_set (k + 1) (N + 1)
  have hP : SeparatedPrimeSet P := ⟨fun p hp => (hprime p hp).1, hsep⟩
  have hnonempty : P.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨p, hp⟩ := hnonempty
  have hpB := (hprime p hp).2.2
  have hLpos : 0 < base P := base_pos hP
  have hpred_dvd : p - 1 ∣ base P := by
    exact Finset.dvd_prod_of_mem (fun p => p - 1) hp
  have hpred_le : p - 1 ≤ base P := Nat.le_of_dvd hLpos hpred_dvd
  have hphi_pos : 0 < Nat.totient (base P) := Nat.totient_pos.mpr hLpos
  have hL_le : base P ≤ Nat.totient (base P) * base P :=
    Nat.le_mul_of_pos_left (base P) hphi_pos
  refine ⟨P, hcard, hprime, hP, by omega, ?_⟩
  have h := fiberCount_lower_bound P hP
  rwa [hcard] at h

/-- Even the stronger bound `2^(k+1)` occurs arbitrarily far out. -/
theorem exists_large_fiber_pow_succ (k N : ℕ) :
    ∃ n > N, 2 ^ (k + 1) ≤ Erdos821.fiberCount n := by
  obtain ⟨P, _, _, _, hn, hcount⟩ := exists_large_separated_fiber k N
  exact ⟨Nat.totient (base P) * base P, hn, hcount⟩

/-- For every `k` and every `N`, some `n > N` has at least `2^k` totient
preimages. This is unconditional and does not imply the quantitative endpoint
asserted in Erdős Problem 821. -/
theorem exists_large_fiber_pow (k N : ℕ) :
    ∃ n > N, 2 ^ k ≤ Erdos821.fiberCount n := by
  obtain ⟨n, hn, hcount⟩ := exists_large_fiber_pow_succ k N
  refine ⟨n, hn, ?_⟩
  exact (Nat.pow_le_pow_right (by decide) (by omega : k ≤ k + 1)).trans hcount

/-- The inverse-totient multiplicities exceed any prescribed bound arbitrarily
far out. -/
theorem exists_large_fiber (M N : ℕ) :
    ∃ n > N, M < Erdos821.fiberCount n := by
  obtain ⟨n, hn, hcount⟩ := exists_large_fiber_pow M N
  exact ⟨n, hn, lt_of_lt_of_le (M.lt_two_pow_self) hcount⟩

/-- For every threshold the set of outputs with larger fibers is infinite. -/
theorem infinite_large_fibers (M : ℕ) :
    {n : ℕ | M < Erdos821.fiberCount n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hf⟩ := exists_large_fiber M N
  exact ⟨n, hf, hn⟩

/-- A numerical amplification lemma: the dense-prime count and the power
bounds on a constructed fiber imply an explicit `exp(c log n / log log n)`
lower bound.  The only largeness condition not already in the finite bounds is
that `log X` dominate a fixed constant. -/
theorem exponential_bound_of_dense_fiber (X k n : ℕ) (hX : 4 ≤ X)
    (hXlog : -2 * Real.log (Real.log 2 / 4) ≤ Real.log X)
    (hdense : (Real.log 2 / 4) * (X : ℝ) ≤ (k : ℝ) * Real.log X)
    (hlow : X ^ k ≤ n) (hup : n ≤ (4 * X) ^ (2 * k))
    (hcount : 2 ^ k ≤ Erdos821.fiberCount n) :
    X ≤ n ∧ Real.exp ((Real.log 2 / 8) * Real.log n / Real.log (Real.log n)) ≤
      (Erdos821.fiberCount n : ℝ) := by
  let a : ℝ := Real.log 2 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hx : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hxpos : 0 < (X : ℝ) := by linarith
  have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hk : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    have hd : 0 < (Real.log 2 / 4) * (X : ℝ) := mul_pos ha hxpos
    simp [hk0] at hdense
    linarith
  have hnX : X ≤ n := (Nat.le_self_pow (Nat.ne_of_gt hk) X).trans hlow
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hloglo : (k : ℝ) * Real.log X ≤ Real.log n := by
    have hxp : 0 < (X : ℝ) ^ k := pow_pos hxpos _
    have hlo : (X : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hlow
    have h := Real.log_le_log hxp hlo
    rwa [Real.log_pow] at h
  have hloghi : Real.log n ≤ 4 * (k : ℝ) * Real.log X := by
    have hu : (n : ℝ) ≤ ((4 * X : ℕ) : ℝ) ^ (2 * k) := by exact_mod_cast hup
    have h := Real.log_le_log hnpos hu
    rw [Real.log_pow] at h
    have hs : Real.log ((4 * X : ℕ) : ℝ) ≤ 2 * Real.log X := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        PrimeInterval.log_four_mul_le_two_log hx
    calc
      Real.log n ≤ ((2 * k : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := h
      _ ≤ ((2 * k : ℕ) : ℝ) * (2 * Real.log X) :=
        mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
      _ = 4 * (k : ℝ) * Real.log X := by push_cast; ring
  have hlinear : a * (X : ℝ) ≤ Real.log n := hdense.trans hloglo
  have hlogloglo : Real.log X / 2 ≤ Real.log (Real.log n) := by
    have h := Real.log_le_log (mul_pos ha hxpos) hlinear
    rw [Real.log_mul ha.ne' hxpos.ne'] at h
    dsimp [a] at h
    linarith
  have hloglogpos : 0 < Real.log (Real.log n) := by linarith
  have hquot : Real.log n / Real.log (Real.log n) ≤ 8 * (k : ℝ) := by
    apply (div_le_iff₀ hloglogpos).2
    have hm := mul_le_mul_of_nonneg_left hlogloglo (show 0 ≤ 8 * (k : ℝ) by positivity)
    nlinarith [hloghi]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : Real.exp ((Real.log 2 / 8) * Real.log n / Real.log (Real.log n)) ≤
      Real.exp ((k : ℝ) * Real.log 2) := by
    apply Real.exp_le_exp.mpr
    calc
      (Real.log 2 / 8) * Real.log n / Real.log (Real.log n) =
          (Real.log 2 / 8) * (Real.log n / Real.log (Real.log n)) := by ring
      _ ≤ (Real.log 2 / 8) * (8 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = (k : ℝ) * Real.log 2 := by ring
  have heq : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
    rw [← Real.log_pow]
    exact Real.exp_log (by positivity)
  have hcount' : (2 : ℝ) ^ k ≤ (Erdos821.fiberCount n : ℝ) := by exact_mod_cast hcount
  exact ⟨hnX, hexp.trans (heq.le.trans hcount')⟩

/-- For every sufficiently large scale `X`, the construction gives a fiber
at least as large as `X` and satisfying the exponential logarithmic bound. -/
theorem eventually_fiber_exponential :
    ∀ᶠ X : ℕ in Filter.atTop, ∃ n ≥ X,
      Real.exp ((Real.log 2 / 8) * Real.log n / Real.log (Real.log n)) ≤
        (Erdos821.fiberCount n : ℝ) := by
  have hlog : ∀ᶠ X : ℕ in Filter.atTop,
      -2 * Real.log (Real.log 2 / 4) ≤ Real.log X :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_dense_separated_fiber, Filter.eventually_ge_atTop (4 : ℕ), hlog]
    with X hX hx4 hxlog
  obtain ⟨P, _, _, hdense, hlo, hhi, hcount⟩ := hX
  let n := Nat.totient (base P) * base P
  have hb := exponential_bound_of_dense_fiber X P.card n hx4 hxlog hdense hlo hhi hcount
  exact ⟨n, hb.1, hb.2⟩

/-- Infinitely many totient fibers have at least
`exp ((log 2 / 8) log n / log log n)` elements.  This is an unconditional
subpolynomial lower bound, not the near-linear Erdős 821 conjecture. -/
theorem infinite_fibers_exponential :
    {n : ℕ | Real.exp ((Real.log 2 / 8) * Real.log n / Real.log (Real.log n)) ≤
      (Erdos821.fiberCount n : ℝ)}.Infinite := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp eventually_fiber_exponential
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hbound⟩ := hK (max K (N + 1)) (le_max_left _ _)
  exact ⟨n, hbound, by omega⟩

/-- Existential-constant version of the exponential lower bound. -/
theorem exists_positive_exponential_fiber_bound :
    ∃ c : ℝ, 0 < c ∧
      {n : ℕ | Real.exp (c * Real.log n / Real.log (Real.log n)) ≤
        (Erdos821.fiberCount n : ℝ)}.Infinite := by
  refine ⟨Real.log 2 / 8, ?_, infinite_fibers_exponential⟩
  positivity

/-- Every fixed positive real power is eventually strictly smaller than
`exp (c t / log t)` for any positive constant `c`. -/
theorem eventually_rpow_lt_exp_div_log (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ t : ℝ in Filter.atTop, t ^ A < Real.exp (c * t / Real.log t) := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (show 0 < c / (2 * A) by positivity)
  filter_upwards [hsmall, Filter.eventually_gt_atTop (1 : ℝ)] with t ht ht1
  have htpos : 0 < t := by linarith
  have hlogpos : 0 < Real.log t := Real.log_pos ht1
  have hsq : Real.log t ^ 2 ≤ (c / (2 * A)) * t := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log t)), abs_of_pos htpos, id_eq] using ht
  have hsq' : A * Real.log t ^ 2 ≤ (c / 2) * t := by
    calc
      A * Real.log t ^ 2 ≤ A * ((c / (2 * A)) * t) :=
        mul_le_mul_of_nonneg_left hsq hA.le
      _ = (c / 2) * t := by field_simp
  have hlt : Real.log t * A < c * t / Real.log t := by
    apply (lt_div_iff₀ hlogpos).2
    nlinarith [mul_pos hc htpos]
  rw [Real.rpow_def_of_pos htpos A]
  exact Real.exp_lt_exp.mpr hlt

/-- For every `A > 0`, the inverse-totient multiplicity beats `(log n)^A`
for infinitely many `n`.  This is an unconditional partial result, not a
solution to the original near-linear conjecture. -/
theorem infinite_fibers_above_log_rpow (A : ℝ) (hA : 0 < A) :
    {n : ℕ | (Real.log n) ^ A < (Erdos821.fiberCount n : ℝ)}.Infinite := by
  have hc : 0 < Real.log 2 / 8 := by positivity
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log n) ^ A <
        Real.exp ((Real.log 2 / 8) * Real.log n / Real.log (Real.log n)) := by
    have h := eventually_rpow_lt_exp_div_log A (Real.log 2 / 8) hA hc
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hsmall
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hnmax⟩ := infinite_fibers_exponential.exists_gt (max N K)
  have hnK : K ≤ n := by omega
  exact ⟨n, lt_of_lt_of_le (hK n hnK) hn, by omega⟩

/-- Uniform statement of the super-polylogarithmic infinitude result. -/
theorem fiberCount_exceeds_every_log_power :
    ∀ A > (0 : ℝ), {n : ℕ | (Erdos821.fiberCount n : ℝ) > (Real.log n) ^ A}.Infinite := by
  intro A hA
  exact infinite_fibers_above_log_rpow A hA

#print axioms Erdos821.Unbounded.totient_mul_of_dvd
#print axioms Erdos821.Unbounded.input_totient
#print axioms Erdos821.Unbounded.input_injOn
#print axioms Erdos821.Unbounded.fiberCount_lower_bound
#print axioms Erdos821.Unbounded.exists_separated_prime_set
#print axioms Erdos821.Unbounded.exists_large_separated_fiber
#print axioms Erdos821.Unbounded.exists_large_fiber_pow_succ
#print axioms Erdos821.Unbounded.exists_large_fiber_pow
#print axioms Erdos821.Unbounded.exists_large_fiber
#print axioms Erdos821.Unbounded.infinite_large_fibers
#print axioms Erdos821.Unbounded.separated_fiber_bounds
#print axioms Erdos821.Unbounded.eventually_dense_separated_fiber
#print axioms Erdos821.Unbounded.exponential_bound_of_dense_fiber
#print axioms Erdos821.Unbounded.eventually_fiber_exponential
#print axioms Erdos821.Unbounded.infinite_fibers_exponential
#print axioms Erdos821.Unbounded.exists_positive_exponential_fiber_bound
#print axioms Erdos821.Unbounded.eventually_rpow_lt_exp_div_log
#print axioms Erdos821.Unbounded.infinite_fibers_above_log_rpow
#print axioms Erdos821.Unbounded.fiberCount_exceeds_every_log_power

end Erdos821.Unbounded
