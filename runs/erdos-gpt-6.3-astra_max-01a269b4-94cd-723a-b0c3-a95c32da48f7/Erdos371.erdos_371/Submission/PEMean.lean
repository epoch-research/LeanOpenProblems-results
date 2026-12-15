import Submission.PEBase

/-!
# Orthogonality of the divisibility tests

Over the product of a set of distinct primes we can sum the product of local
functions exactly. When inserting `p`, the old product repeats `p` times, and
its values on the multiples of `p` give one copy of its old sum, because
multiplication by `p` preserves divisibility by every other prime.
-/

noncomputable section
namespace ET.PE
open Finset

lemma sum_block_add {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n m : ℕ) :
    ∑ k ∈ Ioc 0 (n + m), f k = (∑ k ∈ Ioc 0 m, f k) + ∑ k ∈ Ioc 0 n, f (k + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, sum_Ioc_succ_top (Nat.zero_le _) f, ih,
      sum_Ioc_succ_top (Nat.zero_le _) (fun k ↦ f (k + m)), add_assoc, Nat.succ_add]

lemma sum_blocks {m : ℕ} {f : ℕ → ℝ} (hper : Function.Periodic f m) (k : ℕ) :
    ∑ i ∈ Ioc 0 (k * m), f i = k * ∑ i ∈ Ioc 0 m, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_block_add]
    have he (i : ℕ) : f (i + m) = f i := hper i
    simp_rw [he, ih, Nat.cast_succ]
    ring

lemma periodic_sum_le {m : ℕ} {f : ℕ → ℝ} (hm : 0 < m) (hper : Function.Periodic f m)
    (hf : ∀ n, |f n| ≤ 1) {a : ℝ} (ha : 0 ≤ a)
    (hs : ∑ i ∈ Ioc 0 m, f i ≤ m * a) (N : ℕ) :
    ∑ i ∈ Ioc 0 N, f i ≤ N * a + m := by
  have hN : N % m + N / m * m = N := by rw [mul_comm (N / m), Nat.mod_add_div]
  calc
    _ = ∑ i ∈ Ioc 0 (N % m + N / m * m), f i := by rw [hN]
    _ = ↑(N / m) * (∑ i ∈ Ioc 0 m, f i) +
        ∑ i ∈ Ioc 0 (N % m), f (i + N / m * m) := by rw [sum_block_add, sum_blocks hper]
    _ ≤ ↑(N / m) * ((m : ℝ) * a) + ∑ _i ∈ Ioc 0 (N % m), (1 : ℝ) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
      exact sum_le_sum fun i _ ↦ (le_abs_self _).trans (hf _)
    _ ≤ _ := by
      rw [← mul_assoc, sum_const, nsmul_eq_mul, Nat.card_Ioc, tsub_zero, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N m) ha)
        (by exact_mod_cast (Nat.mod_lt N hm).le)

private lemma sum_multiples (f : ℕ → ℝ) (m : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ n ∈ Ioc 0 (p * m) with p ∣ n, f n = ∑ k ∈ Ioc 0 m, f (p * k) := by
  symm
  refine sum_bij (fun k _ ↦ p * k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    obtain ⟨hk₀, hkm⟩ := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp hk₀, Nat.mul_le_mul_left _ hkm⟩,
      Nat.dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp h
  · intro n hn
    obtain ⟨hn, ⟨k, rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨hk, hkm⟩ := mem_Ioc.mp hn
    exact ⟨k, mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hk, (Nat.mul_le_mul_left_iff hp).mp hkm⟩, rfl⟩

/-- A complete sum over a product of distinct primes factors into local sums. -/
lemma sum_prod_local {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p m n, (p ∣ m ↔ p ∣ n) → f p m = f p n) :
    (∑ n ∈ Ioc 0 (∏ p ∈ s, p), ∏ p ∈ s, f p n) =
      ∏ p ∈ s, (f p 0 + ((p : ℝ) - 1) * f p 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq ↦ hs q (mem_insert_of_mem hq)
    let m := ∏ q ∈ s, q
    let F := fun n ↦ ∏ q ∈ s, f q n
    have hper : Function.Periodic F m := by
      intro n
      refine prod_congr rfl fun q hq ↦ hf q _ _ ?_
      exact (Nat.dvd_add_iff_left (dvd_prod_of_mem (fun r : ℕ ↦ r) hq)).symm
    have hmul (k : ℕ) : F (p * k) = F k := by
      refine prod_congr rfl fun q hq ↦ hf q _ _ ?_
      have hnd : ¬ q ∣ p := fun h ↦ hps (((hp.dvd_iff_eq (hs' q hq).ne_one).mp h).symm ▸ hq)
      simp only [(hs' q hq).dvd_mul, hnd, false_or]
    have hlocal (n : ℕ) : f p n * F n =
        f p 1 * F n + (f p 0 - f p 1) * (if p ∣ n then F n else 0) := by
      by_cases h : p ∣ n
      · rw [hf p n 0 (iff_of_true h (dvd_zero p)), if_pos h]; ring
      · have hu : ¬ p ∣ 1 := fun h1 ↦ hp.ne_one (Nat.dvd_one.mp h1)
        rw [hf p n 1 (iff_of_false h hu), if_neg h]; ring
    simp only [prod_insert hps]
    rw [← ih hs']
    change (∑ n ∈ Ioc 0 (p * m), f p n * F n) =
      (f p 0 + ((p : ℝ) - 1) * f p 1) * ∑ n ∈ Ioc 0 m, F n
    simp_rw [hlocal]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, sum_multiples _ _ hp.pos,
      sum_blocks hper]
    simp_rw [hmul]
    ring

/-- The pair period is the product of the distinct primes involved. -/
def period (d e : ℕ) := ∏ p ∈ d.primeFactors ∪ e.primeFactors, p

def pair (d e n : ℕ) := piece d n * piece e n

lemma abs_pair_le (d e n : ℕ) : |pair d e n| ≤ 1 := by
  rw [pair, abs_mul]
  exact mul_le_one₀ (abs_piece_le d n) (abs_nonneg _) (abs_piece_le e n)

lemma prime_union (d e : ℕ) : ∀ p ∈ d.primeFactors ∪ e.primeFactors, Nat.Prime p :=
  fun _ hp ↦ (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors

lemma period_pos (d e : ℕ) : 0 < period d e :=
  prod_pos fun p hp ↦ (prime_union d e p hp).pos

lemma period_squarefree (d e : ℕ) : Squarefree (period d e) := by
  refine squarefree_prod_of_pairwise_isCoprime ?_ fun p hp ↦ (prime_union d e p hp).squarefree
  exact fun p hp q hq hne ↦ Nat.coprime_iff_isRelPrime.mp
    ((Nat.coprime_primes (prime_union d e p hp) (prime_union d e q hq)).mpr hne)

lemma period_dvd (d e : ℕ) : period d e ∣ d * e := by
  apply dvd_trans _ (mul_dvd_mul (Nat.prod_primeFactors_dvd d) (Nat.prod_primeFactors_dvd e))
  exact ⟨∏ p ∈ d.primeFactors ∩ e.primeFactors, p, prod_union_inter.symm⟩

lemma period_le {D d e : ℕ} (hd : d ∈ sieve D) (he : e ∈ sieve D) : period d e ≤ D^2 := by
  obtain ⟨hd₀, hdD⟩ := (mem_sieve.mp hd).1
  obtain ⟨he₀, heD⟩ := (mem_sieve.mp he).1
  rw [sq]
  exact (Nat.le_of_dvd (Nat.mul_pos hd₀ he₀) (period_dvd d e)).trans (Nat.mul_le_mul hdD heD)

lemma pair_periodic (d e : ℕ) : Function.Periodic (pair d e) (period d e) := by
  have h (k : ℕ) (hk : k.primeFactors ⊆ d.primeFactors ∪ e.primeFactors) :
      Function.Periodic (piece k) (period d e) := by
    intro n
    refine prod_congr rfl fun p hp ↦ ?_
    have hpd : p ∣ period d e := dvd_prod_of_mem (fun r : ℕ ↦ r) (hk hp)
    simp only [test, ← Nat.dvd_add_iff_left hpd]
  exact (h d subset_union_left).mul (h e subset_union_right)

private def localTerm (d p n : ℕ) := if p ∈ d.primeFactors then test p n else 1

private lemma piece_eq_prod {d : ℕ} {s : Finset ℕ} (h : d.primeFactors ⊆ s) (n : ℕ) :
    piece d n = ∏ p ∈ s, localTerm d p n := by
  refine Eq.trans ?_ (prod_subset h (f := fun p ↦ localTerm d p n) ?_)
  · exact prod_congr rfl fun p hp ↦ by rw [localTerm, if_pos hp]
  · exact fun p _ hp ↦ if_neg hp

/-- The local sum vanishes at any prime dividing just one index. -/
lemma sum_pair_period (d e : ℕ) :
    ∑ n ∈ Ioc 0 (period d e), pair d e n =
      ∏ p ∈ d.primeFactors ∪ e.primeFactors,
        if p ∈ d.primeFactors ∧ p ∈ e.primeFactors then 1 - (p : ℝ)⁻¹ else 0 := by
  let f := fun p n ↦ localTerm d p n * localTerm e p n
  have hf (p m n : ℕ) (h : p ∣ m ↔ p ∣ n) : f p m = f p n := by
    simp only [f, localTerm, test, h]
  have hpair (n : ℕ) : pair d e n = ∏ p ∈ d.primeFactors ∪ e.primeFactors, f p n := by
    simp only [f, prod_mul_distrib]
    exact congrArg₂ (· * ·) (piece_eq_prod subset_union_left n) (piece_eq_prod subset_union_right n)
  simp_rw [hpair]
  rw [period, sum_prod_local (prime_union d e) f hf]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp' := prime_union d e p hp
  have hne : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
  rcases mem_union.mp hp with hd | he
  · by_cases he : p ∈ e.primeFactors <;>
      simp [f, localTerm, test, hd, he, hp'.ne_one, -Nat.mem_primeFactors] <;> field_simp <;> ring
  · by_cases hd : p ∈ d.primeFactors <;>
      simp [f, localTerm, test, hd, he, hp'.ne_one, -Nat.mem_primeFactors] <;> field_simp <;> ring

lemma sum_pair_period_le {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    ∑ n ∈ Ioc 0 (period d e), pair d e n ≤
      (period d e : ℝ) * (if d = e then (e : ℝ)⁻¹ else 0) := by
  rw [sum_pair_period]
  by_cases hde : d = e
  · subst e
    have hne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
    rw [if_pos rfl, period, union_idempotent, Nat.prod_primeFactors_of_squarefree hd,
      mul_inv_cancel₀ hne]
    refine prod_le_one ?_ ?_
    · intro p hp
      rw [if_pos ⟨hp, hp⟩]
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀
        (Nat.one_le_cast.mpr (Nat.pos_of_mem_primeFactors hp)))
    · intro p hp
      rw [if_pos ⟨hp, hp⟩]
      exact sub_le_self _ (by positivity)
  · have hne : d.primeFactors ≠ e.primeFactors := by
      intro h
      apply hde
      calc
        d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd).symm
        _ = e := by rw [h, Nat.prod_primeFactors_of_squarefree he]
    obtain ⟨p, hp⟩ := not_forall.mp (fun h ↦ hne (Finset.ext h))
    have hu : p ∈ d.primeFactors ∪ e.primeFactors := mem_union.mpr (by tauto)
    have hnot : ¬ (p ∈ d.primeFactors ∧ p ∈ e.primeFactors) := by tauto
    rw [if_neg hde, mul_zero]
    exact le_of_eq (prod_eq_zero hu (if_neg hnot))

lemma sum_pair_le {D d e : ℕ} (hd : d ∈ sieve D) (he : e ∈ sieve D) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, pair d e n ≤
      (N : ℝ) * (if d = e then (e : ℝ)⁻¹ else 0) + (D : ℝ)^2 := by
  have h := sum_pair_period_le (mem_sieve.mp hd).2 (mem_sieve.mp he).2
  refine (periodic_sum_le (period_pos d e) (pair_periodic d e) (abs_pair_le d e)
    (by split <;> positivity) h N).trans ?_
  exact add_le_add le_rfl (by exact_mod_cast period_le hd he)

lemma score_sq (s : Finset ℕ) (n : ℕ) :
    (score s n)^2 = ∑ d ∈ s, ∑ e ∈ s, pair d e n := by
  rw [score, sq, sum_mul_sum]
  rfl

/-- Uniform second moment, including for a subfamily of divisors. -/
lemma sum_score_sq_le {D : ℕ} {s : Finset ℕ} (hs : s ⊆ sieve D) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (score s n)^2 ≤ N * normal s + (D : ℝ)^4 := by
  simp_rw [score_sq]
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ s, ∑ e ∈ s, ((N : ℝ) * (if d = e then (e : ℝ)⁻¹ else 0) + (D : ℝ)^2) := by
      refine sum_le_sum fun d hd ↦ ?_
      rw [sum_comm]
      exact sum_le_sum fun e he ↦ sum_pair_le (hs hd) (hs he) N
    _ = ∑ d ∈ s, ((N : ℝ) * (d : ℝ)⁻¹ + (#s : ℝ) * (D : ℝ)^2) := by
      refine sum_congr rfl fun d hd ↦ ?_
      rw [sum_add_distrib, ← mul_sum, sum_ite_eq_of_mem _ _ _ hd, sum_const, nsmul_eq_mul]
    _ = N * normal s + (#s : ℝ)^2 * (D : ℝ)^2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, normal]
      ring
    _ ≤ N * normal s + (D : ℝ)^2 * (D : ℝ)^2 := by
      have hc := (card_le_card hs).trans (card_sieve_le D)
      gcongr
    _ = _ := by ring

end ET.PE
