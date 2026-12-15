import Submission.Prefix

/-! # Prime-factor constraints for distinct odd covers -/

namespace Erdos7.Family

open Finset Prefix

attribute [local instance] finiteIndex

variable (F : Family)

/-- A common period of the system. -/
def period : ℕ := ∏ i, F.m i

lemma period_pos : 0 < F.period :=
  prod_pos (fun i _ ↦ Nat.zero_lt_of_lt (F.large i))

lemma dvd_period (i : F.ι) : F.m i ∣ F.period := dvd_prod_of_mem _ (mem_univ i)

lemma period_odd : Odd F.period := by
  unfold period
  classical
  generalize (univ : Finset F.ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi]; exact Odd.mul (F.odd _) ih

/-- All primes dividing one or more of the moduli. -/
abbrev primes := F.period.primeFactors

lemma prime_ge_three (p : F.primes) : 3 ≤ p.val := by
  have h := Nat.mem_primeFactors.mp p.property
  have ht := h.1.two_le
  have ho := Nat.odd_iff.mp (F.period_odd.of_dvd_nat h.2.1)
  omega

/-- The exponent vector of a modulus, indexed by the primes of the period. -/
def shape (i : F.ι) (p : F.primes) := (F.m i).factorization p.val

lemma modulus_eq (i : F.ι) : F.m i = ∏ p : F.primes, p.val ^ F.shape i p := by
  have hn := (Nat.zero_lt_of_lt (F.large i)).ne'
  unfold shape
  rw [prod_coe_sort F.primes (fun p ↦ p ^ (F.m i).factorization p)]
  calc
    _ = ∏ p ∈ (F.m i).primeFactors, p ^ (F.m i).factorization p := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hn).symm
    _ = _ := prod_subset (Nat.primeFactors_mono (F.dvd_period i) F.period_pos.ne') <| by
      intro p hp hnp
      have h : ¬p ∣ F.m i := fun h ↦ hnp
        (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, h, hn⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd h]

lemma shape_injective : Function.Injective F.shape := by
  intro i j hij
  apply F.inj
  rw [F.modulus_eq i, F.modulus_eq j, hij]

lemma shape_nonzero (i : F.ι) : F.shape i ≠ 0 := by
  intro h
  have hm := F.modulus_eq i
  simp [h] at hm
  exact (F.large i).ne hm.symm

lemma mem_shape (i : F.ι) : F.shape i ∈ shapes F.primes F.period := by
  apply mem_shapes.mpr
  intro p
  apply Nat.factorization_le_of_le_pow
  exact (Nat.le_of_dvd F.period_pos (F.dvd_period i)).trans
    (Nat.lt_pow_self (show 1 < p.val by have := F.prime_ge_three p; omega)).le

/-- The covering implication for the product of residue spaces. Extra shapes
are assigned arbitrary residues; injectivity means the old ones are retained. -/
theorem to_box (h : F.Covers) :
    ∃ a, Covered (fun p : F.primes ↦ p.val) F.period a := by
  classical
  let a := Function.extend F.shape F.a (fun _ ↦ (0 : ℤ))
  refine ⟨a, ?_⟩
  intro x
  let m (p : F.primes) := p.val ^ F.period
  have hn (p : F.primes) (_ : p ∈ univ) : m p ≠ 0 := by
    have hp : p.val ≠ 0 := by have := F.prime_ge_three p; omega
    exact pow_ne_zero _ hp
  have hpair : (↑(univ : Finset F.primes) : Set F.primes).Pairwise
      (Function.onFun Nat.Coprime m) := by
    intro p _ q _ hpq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.mem_primeFactors.mp p.property).1
      (Nat.mem_primeFactors.mp q.property).1).mpr (fun he ↦ hpq (Subtype.ext he)))
  obtain ⟨y, hy⟩ := Nat.chineseRemainderOfFinset x m univ hn hpair
  obtain ⟨i, hi⟩ := h y
  refine ⟨F.shape i, F.mem_shape i, F.shape_nonzero i, ?_⟩
  intro p
  have hdiv : ((p.val ^ F.shape i p : ℕ) : ℤ) ∣ (F.m i : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd _ _)
  have h1 := Int.modEq_iff_dvd.mpr (hdiv.trans hi)
  have h2 := Int.natCast_modEq_iff.mpr <| (hy p (mem_univ p)).of_dvd
    (Nat.pow_dvd_pow p.val (mem_shapes.mp (F.mem_shape i) p))
  have ha : a (F.shape i) = F.a i := F.shape_injective.extend_apply _ _ _
  rw [ha]
  exact Int.modEq_iff_dvd.mp (h1.trans h2)

/-- A necessary condition depending only on the primes in the family, not
on their exponents. -/
theorem cross_bound (h : F.Covers) :
    1 ≤ cross (fun p : F.primes ↦ 1 / (p.val - 2 : ℕ)) := by
  obtain ⟨a, ha⟩ := F.to_box h
  exact cross_ge_one _ _ a F.prime_ge_three ha

private def lower (i : ℕ) := 3 + 2 * i + if i < 3 then 0 else 2

private lemma lower_aux {k : ℕ} (g : Fin k → F.primes) (hg : StrictMono g)
    (i : Fin k) : lower i.val ≤ (g i).val := by
  have prime (j : Fin k) : Nat.Prime (g j).val :=
    (Nat.mem_primeFactors.mp (g j).property).1
  have odd (j : Fin k) : (g j).val % 2 = 1 := by
    have := F.prime_ge_three (g j)
    rcases (prime j).eq_two_or_odd with h|h <;> omega
  have not9 (j : Fin k) : (g j).val ≠ 9 := by
    intro h
    have := prime j
    rw [h] at this
    exact (by decide : ¬Nat.Prime 9) this
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact F.prime_ge_three _
  | succ i ih =>
    have h1 := ih (by omega)
    let j : Fin k := ⟨i, by omega⟩
    let j' : Fin k := ⟨i+1, hi⟩
    have h2 : (g j).val < (g j').val := hg (show j < j' from Nat.lt_succ_self _)
    have hj := odd j
    have hj' := odd j'
    have he := not9 j'
    change lower i ≤ (g j).val at h1
    change lower (i+1) ≤ (g j').val
    unfold lower at h1 ⊢
    split_ifs at h1 ⊢ <;> omega

private lemma small_cross (k : ℕ) (hk : k ≤ 4) :
    cross (fun i : Fin k ↦ 1 / (lower i.val - 2 : ℕ)) < 1 := by
  interval_cases k <;>
    norm_num [cross, lower, Fin.sum_univ_succ, Fin.prod_univ_succ]

/-- Distinct odd moduli greater than one covering the integers must
collectively involve at least five different prime factors. -/
theorem five_primes (h : F.Covers) : 5 ≤ F.primes.card := by
  by_contra! hc
  let g := F.primes.orderIsoOfFin rfl
  let f := fun p : F.primes ↦ (1 : ℚ) / (p.val - 2 : ℕ)
  have he : cross (f ∘ g) = cross f := by
    unfold cross
    rw [Fintype.prod_equiv g.toEquiv _ (fun i ↦ 1 + f i) (by intro i; rfl),
        Fintype.sum_equiv g.toEquiv _ f (by intro i; rfl)]
  have h1 : 1 ≤ cross (f ∘ g) := he.symm ▸ F.cross_bound h
  apply (not_lt_of_ge h1)
  refine lt_of_le_of_lt ?_ (small_cross F.primes.card (by omega))
  apply cross_mono
  · intro i
    unfold Function.comp f
    positivity
  intro i
  have hl := lower_aux F g g.strictMono i
  have hp : 0 < lower i.val - 2 := by unfold lower; omega
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.sub_le_sub_right hl 2

end Erdos7.Family
