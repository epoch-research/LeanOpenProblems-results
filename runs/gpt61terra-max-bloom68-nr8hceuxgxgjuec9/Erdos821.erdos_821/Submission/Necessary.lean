import Mathlib

/-!
# Necessary estimates for inverse-totient multiplicity

The definitions and proofs in this file are self-contained. In particular, no
statement of Erdős 821 is imported or used as a theorem.
-/

namespace Erdos821Necessary

open Finset

/-- Equal totient and equal prime support determine the integer uniquely. -/
theorem same_totient_same_prime_support {a b : ℕ}
    (htot : Nat.totient a = Nat.totient b)
    (hsupp : a.primeFactors = b.primeFactors) : a = b := by
  have hpos : 0 < ∏ p ∈ a.primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact Nat.sub_pos_of_lt hp'.one_lt
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    a * (∏ p ∈ a.primeFactors, (p - 1)) =
        Nat.totient a * (∏ p ∈ a.primeFactors, p) :=
          (Nat.totient_mul_prod_primeFactors a).symm
    _ = Nat.totient b * (∏ p ∈ b.primeFactors, p) := by rw [htot, hsupp]
    _ = b * (∏ p ∈ b.primeFactors, (p - 1)) := Nat.totient_mul_prod_primeFactors b
    _ = b * (∏ p ∈ a.primeFactors, (p - 1)) := by rw [hsupp]

/-- A finite fixed prime palette supplies at most one witness per support. -/
theorem fixed_palette_fibre_bound (M P : Finset ℕ) (n : ℕ)
    (htot : ∀ m ∈ M, Nat.totient m = n)
    (hsupp : ∀ m ∈ M, m.primeFactors ⊆ P) : M.card ≤ 2 ^ P.card := by
  classical
  have hmap : ∀ m ∈ M, m.primeFactors ∈ P.powerset := by
    intro m hm
    exact Finset.mem_powerset.mpr (hsupp m hm)
  have hinj : Set.InjOn (fun m : ℕ => m.primeFactors) ↑M := by
    intro a ha b hb hab
    apply same_totient_same_prime_support _ hab
    exact (htot a ha).trans (htot b hb).symm
  have hcard : M.card ≤ P.powerset.card :=
    Finset.card_le_card_of_injOn (fun m : ℕ => m.primeFactors) hmap hinj
  simpa using hcard

/-- A prime occurring in a positive totient fiber has predecessor dividing the value. -/
theorem prime_predecessor_dvd_fibre {m n p : ℕ} (h : Nat.totient m = n)
    (hp : p.Prime) (hpm : p ∣ m) : p - 1 ∣ n := by
  simpa [Nat.totient_prime hp, h] using Nat.totient_dvd_of_dvd hpm


noncomputable def localg (n : ℕ) : ℕ := {m : ℕ | Nat.totient m = n}.ncard

def primePredecessorCandidates (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 2)).filter (fun p => p.Prime ∧ p - 1 ∣ n)

/-- Global support bound, independent of the finiteness of the original fiber. -/
theorem fibre_le_two_pow_candidates (n : ℕ) (hn : 0 < n) :
    localg n ≤ 2 ^ (primePredecessorCandidates n).card := by
  classical
  let C := primePredecessorCandidates n
  let F : Set ℕ := {m | Nat.totient m = n}
  have hmap : ∀ m ∈ F, m.primeFactors ∈ (↑C.powerset : Set (Finset ℕ)) := by
    intro m hm
    change m.primeFactors ∈ C.powerset
    apply Finset.mem_powerset.mpr
    intro p hp
    have hppr := Nat.prime_of_mem_primeFactors hp
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hdiv : p - 1 ∣ n := prime_predecessor_dvd_fibre hm hppr hpm
    have hle : p - 1 ≤ n := Nat.le_of_dvd hn hdiv
    change p ∈ (Finset.range (n + 2)).filter _
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := hppr.two_le; omega, hppr, hdiv⟩
  have hinj : Set.InjOn (fun m : ℕ => m.primeFactors) F := by
    intro a ha b hb hab
    apply same_totient_same_prime_support _ hab
    exact ha.trans hb.symm
  have hbound := Set.ncard_le_ncard_of_injOn (fun m : ℕ => m.primeFactors)
    hmap hinj C.powerset.finite_toSet
  change localg n ≤ (↑C.powerset : Set (Finset ℕ)).ncard at hbound
  rw [Set.ncard_coe_finset, Finset.card_powerset] at hbound
  exact hbound


/-- A congruence class 1 mod q has at most x/q prime elements up to x. -/
theorem prime_class_card (P : Finset ℕ) (x q : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ x) :
    (P.filter (fun p => q ∣ p - 1)).card ≤ x / q := by
  classical
  let B := P.filter (fun p => q ∣ p - 1)
  let T := (Finset.Ioc 0 x).filter (fun t => q ∣ t)
  have hmap : Set.MapsTo (fun p : ℕ => p - 1) ↑B ↑T := by
    intro p hp
    have hpB := Finset.mem_filter.mp hp
    obtain ⟨hpprime, hpx⟩ := hP p hpB.1
    change p - 1 ∈ (Finset.Ioc 0 x).filter (fun t => q ∣ t)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpB.2⟩ <;> have := hpprime.two_le <;> omega
  have hinj : Set.InjOn (fun p : ℕ => p - 1) ↑B := by
    intro a ha b hb hab
    have ha' := (hP a (Finset.mem_filter.mp ha).1).1.two_le
    have hb' := (hP b (Finset.mem_filter.mp hb).1).1.two_le
    change a - 1 = b - 1 at hab
    omega
  have hc := Finset.card_le_card_of_injOn (fun p : ℕ => p - 1) hmap hinj
  change B.card ≤ T.card at hc
  rw [show T.card = x / q from Nat.Ioc_filter_dvd_card_eq_div x q] at hc
  exact hc

/-- Union bound for shifted-prime predecessors having a factor in a finite large-prime palette. -/
theorem bad_shifted_primes_card (P Q : Finset ℕ) (x y : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ x)
    (hbad : ∀ p ∈ P, ∃ q ∈ Q, y < q ∧ q ∣ p - 1) :
    P.card ≤ Q.card * (x / (y + 1)) := by
  classical
  let R := Q.filter (fun q => y < q)
  let B : ℕ → Finset ℕ := fun q => P.filter (fun p => q ∣ p - 1)
  have hsub : P ⊆ R.biUnion B := by
    intro p hp
    obtain ⟨q, hq, hy, hdiv⟩ := hbad p hp
    apply Finset.mem_biUnion.mpr
    refine ⟨q, Finset.mem_filter.mpr ⟨hq, hy⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hp, hdiv⟩
  calc
    P.card ≤ (R.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ R, (B q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ R, x / (y + 1) := by
      apply Finset.sum_le_sum
      intro q hq
      have hyq : y + 1 ≤ q := by have := (Finset.mem_filter.mp hq).2; omega
      exact (prime_class_card P x q hP).trans (Nat.div_le_div_left hyq (by omega))
    _ = R.card * (x / (y + 1)) := by simp
    _ ≤ Q.card * (x / (y + 1)) := by
      apply Nat.mul_le_mul_right
      exact Finset.card_le_card (Finset.filter_subset _ _)


/-- The product of all prime predecessors is a divisor of the totient. -/
theorem pred_product_dvd_totient (m : ℕ) :
    (∏ p ∈ m.primeFactors, (p - 1)) ∣ Nat.totient m := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_left _ _


/-- A weighted version of support counting, suitable for the Rankin bound. -/
theorem weighted_support_count {α β : Type*} (M : Finset α) (C : Finset β)
    (f : α → Finset β) (w : β → ℝ) (c : ℝ)
    (hf : ∀ a ∈ M, f a ⊆ C) (hi : Set.InjOn f ↑M)
    (hw : ∀ b ∈ C, 0 ≤ w b) (hc : 0 ≤ c)
    (hweight : ∀ a ∈ M, 1 ≤ c * ∏ b ∈ f a, w b) :
    (M.card : ℝ) ≤ c * ∏ b ∈ C, (1 + w b) := by
  classical
  have hsubset : M.image f ⊆ C.powerset := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_powerset.mpr (hf a ha)
  have hnonneg : ∀ s ∈ C.powerset, s ∉ M.image f → 0 ≤ ∏ b ∈ s, w b := by
    intro s hs _
    apply Finset.prod_nonneg
    intro b hb
    exact hw b ((Finset.mem_powerset.mp hs) hb)
  calc
    (M.card : ℝ) = ∑ _a ∈ M, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ M, c * ∏ b ∈ f a, w b := Finset.sum_le_sum hweight
    _ = c * ∑ s ∈ M.image f, ∏ b ∈ s, w b := by
      rw [Finset.mul_sum, Finset.sum_image hi]
    _ ≤ c * ∑ s ∈ C.powerset, ∏ b ∈ s, w b :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg) hc
    _ = c * ∏ b ∈ C, (1 + w b) := by rw [Finset.prod_one_add]


/-- The support of any positive totient fiber lies in the predecessor candidate set. -/
theorem fibre_support_subset_candidates {n m : ℕ} (hn : 0 < n)
    (hm : Nat.totient m = n) : m.primeFactors ⊆ primePredecessorCandidates n := by
  intro p hp
  have hppr := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hdiv : p - 1 ∣ n := prime_predecessor_dvd_fibre hm hppr hpm
  have hle : p - 1 ≤ n := Nat.le_of_dvd hn hdiv
  change p ∈ (Finset.range (n + 2)).filter _
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by have := hppr.two_le; omega, hppr, hdiv⟩

/-- Every totient fiber is finite.  In particular, `localg` is an ordinary
    finite multiplicity, not the zero assigned by `Set.ncard` to an infinite set. -/
theorem fibre_finite (n : ℕ) : {m : ℕ | Nat.totient m = n}.Finite := by
  classical
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.totient_eq_zero, Set.ofPred_eq_eq_singleton] using
      Set.finite_singleton (0 : ℕ)
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let C := primePredecessorCandidates n
    let F : Set ℕ := {m | Nat.totient m = n}
    have hmap : Set.MapsTo (fun m : ℕ => m.primeFactors) F ↑C.powerset := by
      intro m hm
      exact Finset.mem_powerset.mpr (fibre_support_subset_candidates hnpos hm)
    have hinj : Set.InjOn (fun m : ℕ => m.primeFactors) F := by
      intro a ha b hb hab
      exact same_totient_same_prime_support (ha.trans hb.symm) hab
    exact Set.Finite.of_injOn hmap hinj C.powerset.finite_toSet

/-- The general weighted support bound for actual totient fibers. -/
theorem fibre_weighted_bound (n : ℕ) (hn : 0 < n) (w : ℕ → ℝ) (c : ℝ)
    (hw : ∀ p ∈ primePredecessorCandidates n, 0 ≤ w p) (hc : 0 ≤ c)
    (hweight : ∀ m, Nat.totient m = n → 1 ≤ c * ∏ p ∈ m.primeFactors, w p) :
    (localg n : ℝ) ≤ c * ∏ p ∈ primePredecessorCandidates n, (1 + w p) := by
  classical
  let C := primePredecessorCandidates n
  let F : Set ℕ := {m | Nat.totient m = n}
  have hfin : F.Finite := fibre_finite n
  let M := hfin.toFinset
  have hM : ∀ m ∈ M, Nat.totient m = n := by
    intro m hm
    exact (Set.Finite.mem_toFinset hfin).mp hm
  have hMmap : ∀ m ∈ M, m.primeFactors ⊆ C := by
    intro m hm
    exact fibre_support_subset_candidates hn (hM m hm)
  have hMinj : Set.InjOn (fun m : ℕ => m.primeFactors) ↑M := by
    intro a ha b hb hab
    exact same_totient_same_prime_support ((hM a ha).trans (hM b hb).symm) hab
  have hcard : M.card = localg n := by
    change hfin.toFinset.card = F.ncard
    exact (Set.ncard_eq_toFinset_card F hfin).symm
  have h := weighted_support_count M C (fun m : ℕ => m.primeFactors) w c
    hMmap hMinj hw hc (by intro m hm; exact hweight m (hM m hm))
  rwa [hcard] at h


/-- Rankin-type product bound for a totient fiber, with no unproved hypotheses. -/
theorem fibre_rankin_product (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 ≤ t) :
    (localg n : ℝ) ≤ (n : ℝ) ^ t *
      ∏ p ∈ primePredecessorCandidates n, (1 + ((p - 1 : ℕ) : ℝ) ^ (-t)) := by
  classical
  apply fibre_weighted_bound n hn (fun p => ((p - 1 : ℕ) : ℝ) ^ (-t)) ((n : ℝ) ^ t)
  · intro p hp
    exact Real.rpow_nonneg (by positivity) _
  · exact Real.rpow_nonneg (by positivity) _
  · intro m hm
    let D : ℕ := ∏ p ∈ m.primeFactors, (p - 1)
    have hDpos : 0 < D := by
      apply Finset.prod_pos
      intro p hp
      exact Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
    have hDdvd : D ∣ n := by
      simpa [D, hm] using pred_product_dvd_totient m
    have hDle : D ≤ n := Nat.le_of_dvd hn hDdvd
    have hDreal : (0 : ℝ) < D := by exact_mod_cast hDpos
    have hle : (D : ℝ) ^ t ≤ (n : ℝ) ^ t := by
      apply Real.rpow_le_rpow (le_of_lt hDreal) _ ht
      exact_mod_cast hDle
    have hprod : (∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ) ^ (-t)) =
        (D : ℝ) ^ (-t) := by
      rw [Real.finsetProd_rpow _ _ (by intro p hp; positivity)]
      congr 1
      simp [D]
    rw [hprod, Real.rpow_neg (le_of_lt hDreal)]
    apply (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hDreal t)).2
    simpa using hle


/-- Exponential form of the finite Rankin bound. -/
theorem fibre_rankin_exp (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 ≤ t) :
    (localg n : ℝ) ≤ (n : ℝ) ^ t *
      Real.exp (∑ p ∈ primePredecessorCandidates n, ((p - 1 : ℕ) : ℝ) ^ (-t)) := by
  classical
  calc
    (localg n : ℝ) ≤ (n : ℝ) ^ t *
        ∏ p ∈ primePredecessorCandidates n, (1 + ((p - 1 : ℕ) : ℝ) ^ (-t)) :=
          fibre_rankin_product n hn t ht
    _ ≤ (n : ℝ) ^ t *
        ∏ p ∈ primePredecessorCandidates n, Real.exp (((p - 1 : ℕ) : ℝ) ^ (-t)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
      apply Finset.prod_le_prod
      · intro p hp
        have := Real.rpow_nonneg (show (0 : ℝ) ≤ (p - 1 : ℕ) by positivity) (-t)
        positivity
      · intro p hp
        simpa [add_comm] using Real.add_one_le_exp (((p - 1 : ℕ) : ℝ) ^ (-t))
    _ = (n : ℝ) ^ t *
        Real.exp (∑ p ∈ primePredecessorCandidates n, ((p - 1 : ℕ) : ℝ) ^ (-t)) := by
      rw [Real.exp_sum]

/-- A power-sized fiber forces a large weighted supply of predecessor primes. -/
theorem large_fibre_forces_weighted_candidates (n : ℕ) (hn : 0 < n)
    (c t : ℝ) (ht : 0 ≤ t) (hlarge : (n : ℝ) ^ c < localg n) :
    (c - t) * Real.log n <
      ∑ p ∈ primePredecessorCandidates n, ((p - 1 : ℕ) : ℝ) ^ (-t) := by
  let S : ℝ := ∑ p ∈ primePredecessorCandidates n, ((p - 1 : ℕ) : ℝ) ^ (-t)
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) ^ c < (n : ℝ) ^ t * Real.exp S :=
    hlarge.trans_le (fibre_rankin_exp n hn t ht)
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hnreal c) hlt
  rw [Real.log_rpow hnreal, Real.log_mul (Real.rpow_pos_of_pos hnreal t).ne'
    (Real.exp_pos S).ne', Real.log_rpow hnreal, Real.log_exp] at hlog
  change (c - t) * Real.log n < S
  nlinarith



/-- Candidate primes up to `x` whose predecessors divide `n`. -/
def candidatesUpTo (n x : ℕ) : Finset ℕ :=
  (primePredecessorCandidates n).filter (fun p => p ≤ x)

/-- Primes at most `x` for which every prime divisor of `p-1` is at most `y`.
This convention makes `p = 2` smooth, including when `y = 0`. -/
noncomputable def smoothShiftedPrimes (x y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x + 1)).filter
    (fun p => p.Prime ∧ ∀ q ∈ (p - 1).primeFactors, q ≤ y)

/-- A nonuniform union bound, retaining the individual denominators. -/
theorem bad_shifted_primes_sum_bound (P Q : Finset ℕ) (x y : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ x)
    (hbad : ∀ p ∈ P, ∃ q ∈ Q, y < q ∧ q ∣ p - 1) :
    P.card ≤ ∑ q ∈ Q.filter (fun q => y < q), x / q := by
  classical
  let R := Q.filter (fun q => y < q)
  let B : ℕ → Finset ℕ := fun q => P.filter (fun p => q ∣ p - 1)
  have hsub : P ⊆ R.biUnion B := by
    intro p hp
    obtain ⟨q, hq, hy, hdiv⟩ := hbad p hp
    exact Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_filter.mpr ⟨hq, hy⟩, Finset.mem_filter.mpr ⟨hp, hdiv⟩⟩
  calc
    P.card ≤ (R.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ R, (B q).card := Finset.card_biUnion_le
    _ ≤ ∑ q ∈ R, x / q := by
      apply Finset.sum_le_sum
      intro q hq
      exact prime_class_card P x q hP

/-- Finite smooth-palette comparison, with a separate progression bound for
    every prime divisor `q > y` of the target. -/
theorem candidate_count_le_smooth_add_sum (n x y : ℕ) (hn : 0 < n) :
    (candidatesUpTo n x).card ≤ (smoothShiftedPrimes x y).card +
      ∑ q ∈ n.primeFactors.filter (fun q => y < q), x / q := by
  classical
  let C := candidatesUpTo n x
  let good : ℕ → Prop := fun p => ∀ q ∈ (p - 1).primeFactors, q ≤ y
  let G := C.filter good
  let B := C.filter (fun p => ¬ good p)
  have hcand (p : ℕ) (hp : p ∈ C) : p.Prime ∧ p ≤ x ∧ p - 1 ∣ n := by
    have hp' := Finset.mem_filter.mp hp
    have hc := Finset.mem_filter.mp hp'.1
    exact ⟨hc.2.1, hp'.2, hc.2.2⟩
  have hG : G ⊆ smoothShiftedPrimes x y := by
    intro p hp
    obtain ⟨hpC, hpG⟩ := Finset.mem_filter.mp hp
    obtain ⟨hppr, hpx, _⟩ := hcand p hpC
    simp only [smoothShiftedPrimes, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hppr, hpG⟩
  have hB : B.card ≤ ∑ q ∈ n.primeFactors.filter (fun q => y < q), x / q := by
    apply bad_shifted_primes_sum_bound B n.primeFactors x y
    · intro p hp
      obtain ⟨hppr, hpx, _⟩ := hcand p (Finset.mem_filter.mp hp).1
      exact ⟨hppr, hpx⟩
    · intro p hp
      have hpC := (Finset.mem_filter.mp hp).1
      have hnot := (Finset.mem_filter.mp hp).2
      dsimp [good] at hnot
      push Not at hnot
      obtain ⟨q, hqfactor, hyq⟩ := hnot
      have hqpr := Nat.prime_of_mem_primeFactors hqfactor
      have hqdiv : q ∣ n := (Nat.dvd_of_mem_primeFactors hqfactor).trans (hcand p hpC).2.2
      have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqpr, hqdiv, hn.ne'⟩
      exact ⟨q, hqn, hyq, Nat.dvd_of_mem_primeFactors hqfactor⟩
  have hpart : G.card + B.card = C.card := Finset.card_filter_add_card_filter_not good
  exact hpart ▸ Nat.add_le_add (Finset.card_le_card hG) hB

/-- A simpler, uniform error term: at most one progression per prime factor
    of `n`, each containing at most `floor(x/(y+1))` candidates. -/
theorem candidate_count_le_smooth_add (n x y : ℕ) (hn : 0 < n) :
    (candidatesUpTo n x).card ≤ (smoothShiftedPrimes x y).card +
      n.primeFactors.card * (x / (y + 1)) := by
  calc
    (candidatesUpTo n x).card ≤ (smoothShiftedPrimes x y).card +
        ∑ q ∈ n.primeFactors.filter (fun q => y < q), x / q :=
          candidate_count_le_smooth_add_sum n x y hn
    _ ≤ (smoothShiftedPrimes x y).card +
        ∑ _q ∈ n.primeFactors, x / (y + 1) := by
      gcongr
      calc
        _ ≤ ∑ _q ∈ n.primeFactors.filter (fun q => y < q), x / (y + 1) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq' : y + 1 ≤ q := by have := (Finset.mem_filter.mp hq).2; omega
          exact Nat.div_le_div_left hq' (by omega)
        _ ≤ ∑ _q ∈ n.primeFactors, x / (y + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = (smoothShiftedPrimes x y).card + n.primeFactors.card * (x / (y + 1)) := by simp


/-- The elementary logarithmic bound for the number of distinct prime factors. -/
theorem prime_factor_card_log_bound (n : ℕ) (hn : 0 < n) :
    (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
  have hprod : 2 ^ n.primeFactors.card ≤ ∏ q ∈ n.primeFactors, q := by
    calc
      2 ^ n.primeFactors.card = ∏ _q ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ q ∈ n.primeFactors, q := by
        apply Finset.prod_le_prod
        · intro q hq
          omega
        · intro q hq
          exact (Nat.prime_of_mem_primeFactors hq).two_le
  have hdiv : (∏ q ∈ n.primeFactors, q) ≤ n :=
    Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hpow : ((2 : ℝ) ^ n.primeFactors.card) ≤ (n : ℝ) := by
    exact_mod_cast hprod.trans hdiv
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
  simpa [Real.log_pow] using hlog


/-- A soft partial harmonic estimate for arbitrary sets of small primes. -/
theorem small_prime_weight_bound (P : Finset ℕ) (X : ℕ) (hX : 0 < X)
    (s : ℝ) (hs1 : s ≤ 1)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X) :
    (∑ p ∈ P, ((p - 1 : ℕ) : ℝ) ^ (-s)) ≤
      (X : ℝ) ^ (1 - s) * (1 + Real.log X) := by
  classical
  have hinj : Set.InjOn (fun p : ℕ => p - 1) ↑P := by
    intro a ha b hb hab
    have ha2 := (hP a ha).1.two_le
    have hb2 := (hP b hb).1.two_le
    change a - 1 = b - 1 at hab
    omega
  have hsub : P.image (fun p => p - 1) ⊆ Finset.Icc 1 X := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    have ⟨hppr, hpX⟩ := hP p hp
    exact Finset.mem_Icc.mpr ⟨by have := hppr.two_le; omega, by omega⟩
  have hXreal : (0 : ℝ) < X := by exact_mod_cast hX
  calc
    (∑ p ∈ P, ((p - 1 : ℕ) : ℝ) ^ (-s)) =
        ∑ d ∈ P.image (fun p : ℕ => p - 1), (d : ℝ) ^ (-s) := by
      exact (Finset.sum_image (f := fun d : ℕ => (d : ℝ) ^ (-s)) hinj).symm
    _ ≤ ∑ d ∈ Finset.Icc 1 X, (d : ℝ) ^ (-s) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d hd _
      exact Real.rpow_nonneg (by positivity) _
    _ ≤ ∑ d ∈ Finset.Icc 1 X, (X : ℝ) ^ (1 - s) * (d : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdX : d ≤ X := (Finset.mem_Icc.mp hd).2
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hdpow : (d : ℝ) ^ (1 - s) ≤ (X : ℝ) ^ (1 - s) := by
        apply Real.rpow_le_rpow (le_of_lt hdpos) _ (by linarith)
        exact_mod_cast hdX
      have heq : (d : ℝ) ^ (-s) = (d : ℝ) ^ (1 - s) * (d : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hdpos]
        congr 1
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hdpow (le_of_lt (inv_pos.mpr hdpos))
    _ = (X : ℝ) ^ (1 - s) * (harmonic X : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [harmonic_eq_sum_Icc]
      simp
    _ ≤ (X : ℝ) ^ (1 - s) * (1 + Real.log X) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) (Real.rpow_nonneg (le_of_lt hXreal) _)

/-- Rank of `p` in a finite set, counting elements no larger than `p`. -/
def prefixRank (P : Finset ℕ) (p : ℕ) : ℕ := (P.filter fun q => q ≤ p).card

/-- The prefix rank is strictly increasing on the finite set itself. -/
theorem prefixRank_injOn (P : Finset ℕ) : Set.InjOn (prefixRank P) ↑P := by
  intro p hp q hq heq
  by_contra hne
  wlog hpq : p < q generalizing p q
  · have hqp : q < p := lt_of_le_of_ne (Nat.le_of_not_gt hpq) (Ne.symm hne)
    exact this hq hp heq.symm (Ne.symm hne) hqp
  let A := P.filter (fun r => r ≤ p)
  let B := P.filter (fun r => r ≤ q)
  have hsub : A ⊆ B := by
    intro r hr
    obtain ⟨hrP, hrp⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrP, le_trans hrp hpq.le⟩
  have hstrict : A ⊂ B := by
    apply (Finset.ssubset_iff_of_subset hsub).mpr
    refine ⟨q, Finset.mem_filter.mpr ⟨hq, le_rfl⟩, ?_⟩
    simp [A, hpq.not_ge]
  have hlt := Finset.card_lt_card hstrict
  change prefixRank P p < prefixRank P q at hlt
  omega


/-- Replacing a prime predecessor by the prime costs at most `2^s`. -/
theorem predecessor_weight_le_prime (p : ℕ) (hp : p.Prime) (s : ℝ) (hs : 0 ≤ s) :
    ((p - 1 : ℕ) : ℝ) ^ (-s) ≤ (2 : ℝ) ^ s * (p : ℝ) ^ (-s) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < (p : ℝ) / 2 := by linarith
  have hle : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by have := hp.two_le; omega), Nat.cast_one]
    linarith
  have h := Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr hs)
  rw [Real.div_rpow (by positivity) (by norm_num)] at h
  rw [show (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s)⁻¹ from Real.rpow_neg (by norm_num) s,
    div_inv_eq_mul, mul_comm] at h
  exact h

/-- If the prefixes of a finite prime set grow no faster than `x^rho`,
    the tail of its predecessor weights has a universal convergent-series bound.
    No distributional hypothesis is hidden here: the prefix condition is explicit. -/
theorem sparse_prime_weight_bound (P : Finset ℕ) (X : ℕ) (rho s : ℝ)
    (hrho : 0 < rho) (hrs : rho < s)
    (hP : ∀ p ∈ P, p.Prime)
    (hprefix : ∀ p ∈ P, X ≤ p → (prefixRank P p : ℝ) ≤ (p : ℝ) ^ rho) :
    (∑ p ∈ P.filter (fun p => X ≤ p), ((p - 1 : ℕ) : ℝ) ^ (-s)) ≤
      (2 : ℝ) ^ s * ∑' k : ℕ, (k : ℝ) ^ (-s / rho) := by
  classical
  let U := P.filter (fun p => X ≤ p)
  let rank := prefixRank P
  have hs : 0 ≤ s := le_of_lt (lt_trans hrho hrs)
  have hinj : Set.InjOn rank ↑U := by
    intro a ha b hb hab
    exact prefixRank_injOn P (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have hpoint (p : ℕ) (hp : p ∈ U) :
      ((p - 1 : ℕ) : ℝ) ^ (-s) ≤ (2 : ℝ) ^ s * (rank p : ℝ) ^ (-s / rho) := by
    have hpP := (Finset.mem_filter.mp hp).1
    have hpX := (Finset.mem_filter.mp hp).2
    have hpprime := hP p hpP
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
    have hrpos : 0 < rank p := by
      apply Finset.card_pos.mpr
      exact ⟨p, Finset.mem_filter.mpr ⟨hpP, le_rfl⟩⟩
    have hrpos' : (0 : ℝ) < rank p := by exact_mod_cast hrpos
    have hrle : (rank p : ℝ) ≤ (p : ℝ) ^ rho := hprefix p hpP hpX
    have hneg : -s / rho ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hrho.le
    have hpow := Real.rpow_le_rpow_of_nonpos hrpos' hrle hneg
    have heq : ((p : ℝ) ^ rho) ^ (-s / rho) = (p : ℝ) ^ (-s) := by
      rw [← Real.rpow_mul (le_of_lt hppos)]
      congr 1
      field_simp
    have hprime : (p : ℝ) ^ (-s) ≤ (rank p : ℝ) ^ (-s / rho) := by
      simpa only [heq] using hpow
    exact (predecessor_weight_le_prime p hpprime s hs).trans
      (mul_le_mul_of_nonneg_left hprime (Real.rpow_nonneg (by norm_num) _))
  have hconv : Summable (fun k : ℕ => (k : ℝ) ^ (-s / rho)) := by
    apply Real.summable_nat_rpow.mpr
    have hdiv : s / rho > 1 := (one_lt_div hrho).mpr hrs
    rw [neg_div]
    linarith
  calc
    (∑ p ∈ U, ((p - 1 : ℕ) : ℝ) ^ (-s)) ≤
        ∑ p ∈ U, (2 : ℝ) ^ s * (rank p : ℝ) ^ (-s / rho) :=
          Finset.sum_le_sum hpoint
    _ = (2 : ℝ) ^ s * ∑ p ∈ U, (rank p : ℝ) ^ (-s / rho) := by rw [Finset.mul_sum]
    _ = (2 : ℝ) ^ s * ∑ k ∈ U.image rank, (k : ℝ) ^ (-s / rho) := by
      congr 1
      exact (Finset.sum_image (f := fun k : ℕ => (k : ℝ) ^ (-s / rho)) hinj).symm
    _ ≤ (2 : ℝ) ^ s * ∑' k : ℕ, (k : ℝ) ^ (-s / rho) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      exact hconv.sum_le_tsum _ (fun k _ => Real.rpow_nonneg (by positivity) _)


/-- Finite scale extraction from a large fiber.  The only side condition is
    a numerical inequality in `n`, the lower scale `X`, and the exponents.
    The `tsum` is finite because `rho < s`. -/
theorem large_fibre_forces_candidate_scale (n X : ℕ) (hn : 0 < n) (hX : 0 < X)
    (c rho s : ℝ) (hrho : 0 < rho) (hrs : rho < s) (hs1 : s ≤ 1)
    (hbudget : (X : ℝ) ^ (1 - s) * (1 + Real.log X) +
        (2 : ℝ) ^ s * (∑' k : ℕ, (k : ℝ) ^ (-s / rho)) ≤
      (c - s) * Real.log n)
    (hlarge : (n : ℝ) ^ c < localg n) :
    ∃ x : ℕ, X ≤ x ∧ (x : ℝ) ^ rho < (candidatesUpTo n x).card := by
  classical
  by_contra! hno
  let C := primePredecessorCandidates n
  let lo := C.filter (fun p => p < X)
  have hprime (p : ℕ) (hp : p ∈ C) : p.Prime := by
    exact (Finset.mem_filter.mp hp).2.1
  have hlo : (∑ p ∈ lo, ((p - 1 : ℕ) : ℝ) ^ (-s)) ≤
      (X : ℝ) ^ (1 - s) * (1 + Real.log X) := by
    apply small_prime_weight_bound lo X hX s hs1
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact ⟨hprime p hp'.1, hp'.2.le⟩
  have hpref : ∀ p ∈ C, X ≤ p → (prefixRank C p : ℝ) ≤ (p : ℝ) ^ rho := by
    intro p hp hpX
    simpa [C, prefixRank, candidatesUpTo] using hno p hpX
  have hhi := sparse_prime_weight_bound C X rho s hrho hrs hprime hpref
  have hsum :
      (∑ p ∈ C, ((p - 1 : ℕ) : ℝ) ^ (-s)) ≤
      (X : ℝ) ^ (1 - s) * (1 + Real.log X) +
        (2 : ℝ) ^ s * ∑' k : ℕ, (k : ℝ) ^ (-s / rho) := by
    have hpart := Finset.sum_filter_add_sum_filter_not C (fun p => p < X)
      (fun p => ((p - 1 : ℕ) : ℝ) ^ (-s))
    have heq : (C.filter (fun p => ¬p < X)) = C.filter (fun p => X ≤ p) := by
      congr 1
      funext p
      exact propext (not_lt)
    rw [heq] at hpart
    rw [← hpart]
    exact add_le_add hlo hhi
  have hforced := large_fibre_forces_weighted_candidates n hn c s
    (le_of_lt (lt_trans hrho hrs)) hlarge
  exact (not_lt_of_ge (hsum.trans hbudget)) hforced

/-- The candidate scale can be turned into an explicit smooth-prime lower
    bound with *any* chosen threshold function. -/
theorem large_fibre_forces_smooth_scale (n X : ℕ) (hn : 0 < n) (hX : 0 < X)
    (c rho s : ℝ) (hrho : 0 < rho) (hrs : rho < s) (hs1 : s ≤ 1)
    (hbudget : (X : ℝ) ^ (1 - s) * (1 + Real.log X) +
        (2 : ℝ) ^ s * (∑' k : ℕ, (k : ℝ) ^ (-s / rho)) ≤
      (c - s) * Real.log n)
    (hlarge : (n : ℝ) ^ c < localg n) (y : ℕ → ℕ) :
    ∃ x : ℕ, X ≤ x ∧
      (x : ℝ) ^ rho < (smoothShiftedPrimes x (y x)).card +
        (n.primeFactors.card : ℝ) * (x / (y x + 1) : ℕ) := by
  obtain ⟨x, hx, hmany⟩ :=
    large_fibre_forces_candidate_scale n X hn hX c rho s hrho hrs hs1 hbudget hlarge
  refine ⟨x, hx, hmany.trans_le ?_⟩
  exact_mod_cast candidate_count_le_smooth_add n x (y x) hn


/-- The palette comparison at the natural cutoff `floor(x^theta)`. -/
theorem candidate_count_le_smooth_rpow (n x : ℕ) (hn : 0 < n) (hx : 0 < x)
    (theta : ℝ) :
    ((candidatesUpTo n x).card : ℝ) ≤
      (smoothShiftedPrimes x ⌊(x : ℝ) ^ theta⌋₊).card +
        (n.primeFactors.card : ℝ) * (x : ℝ) ^ (1 - theta) := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hpow : (0 : ℝ) < (x : ℝ) ^ theta := Real.rpow_pos_of_pos hx' _
  have hfloor : (x : ℝ) ^ theta ≤ (⌊(x : ℝ) ^ theta⌋₊ : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have hdiv : ((x / (⌊(x : ℝ) ^ theta⌋₊ + 1) : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 - theta) := by
    calc
      _ ≤ (x : ℝ) / ((⌊(x : ℝ) ^ theta⌋₊ : ℝ) + 1) := by
        simpa using (Nat.cast_div_le (m := x) (n := ⌊(x : ℝ) ^ theta⌋₊ + 1) :
          ((x / (⌊(x : ℝ) ^ theta⌋₊ + 1) : ℕ) : ℝ) ≤
            (x : ℝ) / ((⌊(x : ℝ) ^ theta⌋₊ + 1 : ℕ) : ℝ))
      _ ≤ (x : ℝ) / ((x : ℝ) ^ theta) :=
        div_le_div_of_nonneg_left (le_of_lt hx') hpow hfloor
      _ = (x : ℝ) ^ (1 - theta) := by rw [Real.rpow_sub hx', Real.rpow_one]
  have hnat := candidate_count_le_smooth_add n x ⌊(x : ℝ) ^ theta⌋₊ hn
  have hreal : ((candidatesUpTo n x).card : ℝ) ≤
      (smoothShiftedPrimes x ⌊(x : ℝ) ^ theta⌋₊).card +
        (n.primeFactors.card : ℝ) * ((x / (⌊(x : ℝ) ^ theta⌋₊ + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact hreal.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ (n.primeFactors.card : ℝ) by positivity))
    ((smoothShiftedPrimes x ⌊(x : ℝ) ^ theta⌋₊).card : ℝ))

/-- Enlarging the smoothness threshold only adds primes. -/
theorem smoothShiftedPrimes_mono (x y z : ℕ) (hyz : y ≤ z) :
    smoothShiftedPrimes x y ⊆ smoothShiftedPrimes x z := by
  classical
  intro p hp
  simp only [smoothShiftedPrimes, Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨hp.1, hp.2.1, fun q hq => le_trans (hp.2.2 q hq) hyz⟩


/-- A quantitative bound for the small-prime term at a polylogarithmic scale. -/
theorem polylog_small_term (N K : ℕ) (hN : 1 ≤ N) (hK : 0 < K) :
    let a : ℝ := 1 / (4 * (K : ℝ))
    (((N ^ K : ℕ) : ℝ) ^ a) * (1 + Real.log (N ^ K : ℕ)) ≤
      (1 + 4 * (K : ℝ)) * Real.sqrt N := by
  dsimp
  let a : ℝ := 1 / (4 * (K : ℝ))
  let u : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := by dsimp [a]; positivity
  have heq : (((N ^ K : ℕ) : ℝ) ^ a) = u := by
    dsimp [u, a]
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp
  have hlog : Real.log (N ^ K : ℕ) ≤ (4 * (K : ℝ)) * u := by
    have h := Real.log_le_rpow_div (x := ((N ^ K : ℕ) : ℝ)) (by positivity) ha
    rw [heq] at h
    have hrewrite : u / a = (4 * (K : ℝ)) * u := by
      dsimp [a]
      field_simp
    linarith
  have hu : 0 ≤ u := by dsimp [u]; exact Real.rpow_nonneg (by positivity) _
  have hu_le : u ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  have hu_sq : u * u = Real.sqrt N := by
    rw [← pow_two, Real.sqrt_eq_rpow]
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  calc
    (((N ^ K : ℕ) : ℝ) ^ (1 / (4 * (K : ℝ)))) * (1 + Real.log (N ^ K : ℕ)) =
        u * (1 + Real.log (N ^ K : ℕ)) := by rw [← heq]
    _ ≤ u * (1 + (4 * (K : ℝ)) * u) := by
      exact mul_le_mul_of_nonneg_left (by linarith [hlog]) hu
    _ = u + (4 * (K : ℝ)) * (u * u) := by ring
    _ ≤ (1 + 4 * (K : ℝ)) * Real.sqrt N := by rw [hu_sq]; nlinarith [hu_le]


/-- An integer scale of size roughly `(log n)^K`. -/
noncomputable def polylogScale (n K : ℕ) : ℕ := ⌈Real.log n⌉₊ ^ K

/-- A polylogarithmic budget, allowing Rankin exponent
    `1 - 1/(2K)`.  Its proof uses the fourth root of `ceil(log n)` to
    absorb the logarithmic factor. -/
theorem eventual_polylog_budget_half (K : ℕ) (hK : 0 < K) (rho : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      0 < polylogScale n K ∧
      let a : ℝ := 1 / (2 * (K : ℝ))
      let s : ℝ := 1 - a
      ((polylogScale n K : ℝ) ^ a) * (1 + Real.log (polylogScale n K)) +
          (2 : ℝ) ^ s * (∑' k : ℕ, (k : ℝ) ^ (-s / rho)) ≤
        (a / 2) * Real.log n := by
  let a : ℝ := 1 / (2 * (K : ℝ))
  let b : ℝ := 1 / (4 * (K : ℝ))
  let s : ℝ := 1 - a
  let A : ℝ := 1 + 4 * (K : ℝ)
  let C : ℝ := (2 : ℝ) ^ s * (∑' k : ℕ, (k : ℝ) ^ (-s / rho))
  let M : ℝ := 1 + 4 * (A + C) / a
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (tsum_nonneg (fun k => Real.rpow_nonneg (by positivity) _))
  have hM : 1 ≤ M := by
    have h : 0 ≤ 4 * (A + C) / a := by positivity
    dsimp [M]
    linarith
  have hlim : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (max (M ^ 4) 1))
  refine ⟨n₀, fun n hn => ?_⟩
  let L : ℝ := Real.log n
  let N : ℕ := ⌈L⌉₊
  let X : ℕ := N ^ K
  let v : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  have hLbig : M ^ 4 ≤ L := (le_max_left _ _).trans (hn₀ n hn)
  have hLone : 1 ≤ L := (le_max_right _ _).trans (hn₀ n hn)
  have hLleN : L ≤ (N : ℝ) := Nat.le_ceil L
  have hNupper : (N : ℝ) ≤ 2 * L := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
    change (N : ℝ) < L + 1 at h
    linarith
  have hNone : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hscale : 0 < polylogScale n K := by
    change 0 < N ^ K
    exact pow_pos (by omega) _
  refine ⟨hscale, ?_⟩
  change ((X : ℝ) ^ a) * (1 + Real.log X) + C ≤ (a / 2) * L
  have hXpos : (0 : ℝ) < X := by
    have : 0 < X := by dsimp [X]; exact pow_pos (by omega) _
    exact_mod_cast this
  have hv0 : 0 ≤ v := Real.rpow_nonneg (by positivity) _
  have hXb : (X : ℝ) ^ b = v := by
    dsimp [X, b, v]
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp
  have hba : a = b + b := by dsimp [a, b]; ring
  have hXa : (X : ℝ) ^ a = v * v := by
    rw [hba, Real.rpow_add hXpos, hXb]
  have hv2 : v ^ 2 = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hv4 : v ^ 4 = N := by
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsmall0 : (X : ℝ) ^ b * (1 + Real.log X) ≤ A * Real.sqrt N := by
    simpa [X, b, A] using polylog_small_term N K hNone hK
  have hsmall : (X : ℝ) ^ a * (1 + Real.log X) ≤ A * v ^ 3 := by
    calc
      _ = v * ((X : ℝ) ^ b * (1 + Real.log X)) := by rw [hXa, hXb]; ring
      _ ≤ v * (A * Real.sqrt N) := mul_le_mul_of_nonneg_left hsmall0 hv0
      _ = A * v ^ 3 := by rw [← hv2]; ring
  have hroot : (M ^ 4) ^ (1 / 4 : ℝ) = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ M)]
    norm_num
  have hMv : M ≤ v := by
    have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ M ^ 4 by positivity)
      (hLbig.trans hLleN) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [hroot] at h
    exact h
  have hv1 : 1 ≤ v := hM.trans hMv
  have hv3 : 1 ≤ v ^ 3 := one_le_pow₀ hv1
  have hcoef : A + C ≤ (a / 4) * M := by
    have heq : (a / 4) * M = a / 4 + A + C := by
      dsimp [M]
      field_simp
      ring
    linarith
  have hCmul : C ≤ C * v ^ 3 := by
    simpa using mul_le_mul_of_nonneg_left hv3 hC
  have hMmul : M * v ^ 3 ≤ v ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hMv (pow_nonneg hv0 3)
    nlinarith [h]
  have hscale_small : A * v ^ 3 + C ≤ (a / 4) * (N : ℝ) := by
    calc
      A * v ^ 3 + C ≤ (A + C) * v ^ 3 := by nlinarith [hCmul]
      _ ≤ ((a / 4) * M) * v ^ 3 := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hv0 3)
      _ = (a / 4) * (M * v ^ 3) := by ring
      _ ≤ (a / 4) * v ^ 4 := mul_le_mul_of_nonneg_left hMmul (by positivity)
      _ = (a / 4) * (N : ℝ) := by rw [hv4]
  have hfinal : (a / 4) * (N : ℝ) ≤ (a / 2) * L := by
    nlinarith [mul_le_mul_of_nonneg_left hNupper (show 0 ≤ a / 4 by positivity)]
  exact (add_le_add_left hsmall C).trans (hscale_small.trans hfinal)

/-- A general smooth-palette extraction: if `x^(theta-delta)` is at least
    twice the number of prime factors of `n`, at least half of a candidate
    prefix exceeding `x^(1-delta)` is `x^theta`-smooth. -/
theorem many_candidates_imply_smooth_half_general
    (n x : ℕ) (hn : 0 < n) (hx : 0 < x) (delta theta : ℝ)
    (hcandidates : (x : ℝ) ^ (1 - delta) < (candidatesUpTo n x).card)
    (hfactor : 2 * (n.primeFactors.card : ℝ) ≤ (x : ℝ) ^ (theta - delta)) :
    (1 / 2 : ℝ) * (x : ℝ) ^ (1 - delta) <
      (smoothShiftedPrimes x ⌊(x : ℝ) ^ theta⌋₊).card := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  let W : ℝ := (x : ℝ) ^ (1 - theta)
  have hW : 0 ≤ W := Real.rpow_nonneg (le_of_lt hxpos) _
  have heq : (x : ℝ) ^ (1 - delta) = (x : ℝ) ^ (theta - delta) * W := by
    dsimp [W]
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have hcount := candidate_count_le_smooth_rpow n x hn hx theta
  change ((candidatesUpTo n x).card : ℝ) ≤
    (smoothShiftedPrimes x ⌊(x : ℝ) ^ theta⌋₊).card +
      (n.primeFactors.card : ℝ) * W at hcount
  have hfactor' := mul_le_mul_of_nonneg_right hfactor hW
  rw [heq] at hcandidates ⊢
  nlinarith

/-- At the polylogarithmic scale, `x^(2/K)` dominates the square of
    `ceil(log n)`. -/
theorem polylog_scale_rpow_lower (n K x : ℕ) (hK : 0 < K)
    (hx : polylogScale n K ≤ x) :
    ((⌈Real.log n⌉₊ : ℕ) : ℝ) ^ 2 ≤ (x : ℝ) ^ (2 / (K : ℝ)) := by
  let N : ℕ := ⌈Real.log n⌉₊
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hle : ((N ^ K : ℕ) : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hx
  have hp := Real.rpow_le_rpow (show (0 : ℝ) ≤ ((N ^ K : ℕ) : ℝ) by positivity)
    hle (show 0 ≤ 2 / (K : ℝ) by positivity)
  have heq : (((N ^ K : ℕ) : ℝ) ^ (2 / (K : ℝ))) = ((N : ℝ) ^ 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (K : ℝ) * (2 / (K : ℝ)) = (2 : ℝ) := by field_simp
    rw [hexp, Real.rpow_two]
  rw [heq] at hp
  exact hp

/-- Once `log n` is large enough, twice the number of distinct prime factors
    is bounded by the square of `ceil(log n)`. -/
theorem twice_prime_factor_card_le_ceil_log_sq (n : ℕ) (hn : 0 < n)
    (hlarge : 2 / Real.log 2 ≤ Real.log n) :
    2 * (n.primeFactors.card : ℝ) ≤ ((⌈Real.log n⌉₊ : ℕ) : ℝ) ^ 2 := by
  let L : ℝ := Real.log n
  let N : ℝ := (⌈L⌉₊ : ℕ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLleN : L ≤ N := Nat.le_ceil L
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hω : (n.primeFactors.card : ℝ) ≤ N / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    exact (prime_factor_card_log_bound n hn).trans hLleN
  have hNbig : 2 / Real.log 2 ≤ N := hlarge.trans hLleN
  have hmul := mul_le_mul_of_nonneg_left hNbig hN0
  simp only [div_eq_mul_inv] at hω hmul
  dsimp [N, L] at *
  nlinarith [hmul]


/-- The inverse-totient multiplicity hypothesis, stated locally rather than
    imported from the problem specification. -/
def NearLinearFibreConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → {n : ℕ | (n : ℝ) ^ (1 - ε) < localg n}.Infinite

/-- Largest prime factor, with `P⁺(1) = 1` (and a harmless value at zero). -/
def greatestPrimeFactor (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

@[simp] theorem greatestPrimeFactor_one : greatestPrimeFactor 1 = 1 := by
  simp [greatestPrimeFactor]

/-- For `n > 1` the preceding definition is the largest actual prime divisor. -/
theorem greatestPrimeFactor_prime_dvd {n : ℕ} (hn : 1 < n) :
    (greatestPrimeFactor n).Prime ∧ greatestPrimeFactor n ∣ n ∧
      ∀ q, q.Prime → q ∣ n → q ≤ greatestPrimeFactor n := by
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    have h' := Nat.primeFactors_eq_empty.mp h
    omega
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hsup : 1 ≤ n.primeFactors.sup id := by
    rw [heq]
    exact hpr.one_lt.le
  have hmax : greatestPrimeFactor n = p := by
    change max 1 (n.primeFactors.sup id) = p
    rw [max_eq_right hsup, heq]
    rfl
  refine ⟨hmax ▸ hpr, hmax ▸ Nat.dvd_of_mem_primeFactors hp, ?_⟩
  intro q hq hqn
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
  have hle := Finset.le_sup (f := id) hqmem
  simpa [greatestPrimeFactor, max_eq_right hsup] using hle

/-- At a threshold at least one, the finite palette definition is exactly
    the largest-prime-factor definition, including `p = 2`. -/
theorem mem_smoothShiftedPrimes_iff (x y p : ℕ) (hy : 1 ≤ y) :
    p ∈ smoothShiftedPrimes x y ↔
      p.Prime ∧ p ≤ x ∧ greatestPrimeFactor (p - 1) ≤ y := by
  classical
  simp only [smoothShiftedPrimes, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, greatestPrimeFactor, max_le_iff, Finset.sup_le_iff,
    id_eq, hy, true_and]
  tauto

/-- The real-variable counting function in the endpoint statement. -/
noncomputable def shiftedSmoothCount (x y : ℝ) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ (greatestPrimeFactor (p - 1) : ℝ) ≤ y}.ncard

/-- This count is genuinely finite; `Set.ncard` is not being used on an
    infinite set. -/
theorem shiftedSmoothCount_finite (x y : ℝ) :
    {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ (greatestPrimeFactor (p - 1) : ℝ) ≤ y}.Finite := by
  apply (Set.finite_Iic ⌊x⌋₊).subset
  intro p hp
  exact Nat.le_floor hp.2.1

/-- On natural scales the real count agrees with the finite palette count. -/
theorem shiftedSmoothCount_nat_rpow (x : ℕ) (theta : ℝ) (hx : 1 ≤ x) (htheta : 0 ≤ theta) :
    shiftedSmoothCount x ((x : ℝ) ^ theta) =
      (smoothShiftedPrimes x ⌊(x : ℝ) ^ theta⌋₊).card := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy : 1 ≤ ⌊(x : ℝ) ^ theta⌋₊ := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow hx' htheta
  have hset :
      {p : ℕ | p.Prime ∧ (p : ℝ) ≤ (x : ℝ) ∧
        (greatestPrimeFactor (p - 1) : ℝ) ≤ (x : ℝ) ^ theta} =
      (↑(smoothShiftedPrimes x ⌊(x : ℝ) ^ theta⌋₊) : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_smoothShiftedPrimes_iff _ _ _ hy,
      Nat.cast_le]
    rw [Nat.le_floor_iff (Real.rpow_nonneg (show (0 : ℝ) ≤ x by positivity) theta)]
  rw [shiftedSmoothCount, hset, Set.ncard_coe_finset]

/-- An unconditional quantitative extraction theorem with all numerical
    budget hypotheses discharged: for every `K ≥ 4`, it holds for all
    sufficiently large targets.  It yields at least half of `x^(1-1/K)`
    smooth shifted primes, with smoothness `x^(4/K)`. -/
theorem eventually_quantitative_extraction (K : ℕ) (hK : 4 ≤ K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (1 - 1 / (4 * (K : ℝ))) < localg n →
      ∃ x : ℕ, polylogScale n K ≤ x ∧
        (1 / 2 : ℝ) * (x : ℝ) ^ (1 - 1 / (K : ℝ)) <
          (shiftedSmoothCount x ((x : ℝ) ^ (4 / (K : ℝ))) : ℝ) := by
  have hKpos : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hKone : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  let a : ℝ := 1 / (2 * (K : ℝ))
  let rho : ℝ := 1 - 1 / (K : ℝ)
  let s : ℝ := 1 - a
  let c : ℝ := 1 - a / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hrho : 0 < rho := by
    dsimp [rho]
    have hdiv : (1 : ℝ) / K < 1 := (div_lt_one hKr).mpr hKone
    linarith
  have ha_small : a < 1 / (K : ℝ) := by
    have hinv : 0 < (K : ℝ)⁻¹ := inv_pos.mpr hKr
    have ha' : a = (1 / 2 : ℝ) * (K : ℝ)⁻¹ := by dsimp [a]; ring
    rw [ha']
    simp only [one_div]
    nlinarith
  have hrs : rho < s := by dsimp [rho, s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hc : c = 1 - 1 / (4 * (K : ℝ)) := by dsimp [c, a]; ring
  obtain ⟨Nbudget, hbudget⟩ := eventual_polylog_budget_half K hKpos rho
  have hloglim : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Nlog, hlog⟩ := Filter.eventually_atTop.mp
    (hloglim.eventually_ge_atTop (2 / Real.log 2))
  refine ⟨max (max Nbudget Nlog) 1, fun n hn hlarge => ?_⟩
  have hnpos : 0 < n := by omega
  have hnlog : Nlog ≤ n := by omega
  have hnbudget : Nbudget ≤ n := by omega
  have hL_prime : 2 / Real.log 2 ≤ Real.log n := hlog n hnlog
  let X := polylogScale n K
  have hB := hbudget n hnbudget
  have hX : 0 < X := hB.1
  have hbudget' : (X : ℝ) ^ (1 - s) * (1 + Real.log X) +
      (2 : ℝ) ^ s * (∑' j : ℕ, (j : ℝ) ^ (-s / rho)) ≤
      (c - s) * Real.log n := by
    have he1 : 1 - s = a := by dsimp [s]; ring
    have he2 : c - s = a / 2 := by dsimp [c, s]; ring
    rw [he1, he2]
    exact hB.2
  have hlarge' : (n : ℝ) ^ c < localg n := by simpa only [hc] using hlarge
  obtain ⟨x, hxX, hmany⟩ := large_fibre_forces_candidate_scale n X hnpos hX c rho s
    hrho hrs hs1 hbudget' hlarge'
  have hxpos : 0 < x := lt_of_lt_of_le hX hxX
  have hxone : 1 ≤ x := by omega
  have hxone' : (1 : ℝ) ≤ x := by exact_mod_cast hxone
  have hpow := polylog_scale_rpow_lower n K x hKpos hxX
  have hexp : 2 / (K : ℝ) ≤ 4 / (K : ℝ) - 1 / (K : ℝ) := by
    have hinv : 0 < (K : ℝ)⁻¹ := inv_pos.mpr hKr
    simp only [div_eq_mul_inv]
    nlinarith
  have hmon : (x : ℝ) ^ (2 / (K : ℝ)) ≤
      (x : ℝ) ^ (4 / (K : ℝ) - 1 / (K : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hxone' hexp
  have hfactor : 2 * (n.primeFactors.card : ℝ) ≤
      (x : ℝ) ^ (4 / (K : ℝ) - 1 / (K : ℝ)) :=
    (twice_prime_factor_card_le_ceil_log_sq n hnpos hL_prime).trans (hpow.trans hmon)
  have hhalf := many_candidates_imply_smooth_half_general n x hnpos hxpos
    (1 / (K : ℝ)) (4 / (K : ℝ)) hmany hfactor
  refine ⟨x, hxX, ?_⟩
  rw [shiftedSmoothCount_nat_rpow x (4 / (K : ℝ)) hxone (by positivity)]
  exact hhalf

/-- The preceding estimate in the form `x ≥ (log n)^(1/delta)` from the
    finite extraction argument, with the rational choice `delta = 1/K`. -/
theorem eventually_extraction_log_scale (K : ℕ) (hK : 4 ≤ K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ (1 - 1 / (4 * (K : ℝ))) < localg n →
      ∃ x : ℕ, (Real.log n) ^ (K : ℝ) ≤ (x : ℝ) ∧
        (1 / 2 : ℝ) * (x : ℝ) ^ (1 - 1 / (K : ℝ)) <
          (shiftedSmoothCount x ((x : ℝ) ^ (4 / (K : ℝ))) : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_quantitative_extraction K hK
  refine ⟨N, fun n hn hlarge => ?_⟩
  obtain ⟨x, hx, hcount⟩ := hN n hn hlarge
  refine ⟨x, ?_, hcount⟩
  calc
    (Real.log n) ^ (K : ℝ) = (Real.log n) ^ K := Real.rpow_natCast _ _
    _ ≤ (((⌈Real.log n⌉₊ : ℕ) : ℝ) ^ K) :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg n) (Nat.le_ceil _) K
    _ = (polylogScale n K : ℝ) := by simp [polylogScale]
    _ ≤ (x : ℝ) := by exact_mod_cast hx

/-- If near-linear inverse-totient multiplicity holds, then for every positive
    `theta, eta` there are arbitrarily large natural scales with more than
    `x^(1-eta)` primes `p ≤ x` whose predecessors have no prime factor above
    `x^theta`. -/
theorem inverse_totient_implies_shifted_smooth_primes
    (hConj : NearLinearFibreConjecture) (theta eta : ℝ)
    (htheta : 0 < theta) (heta : 0 < eta) (B : ℕ) :
    ∃ x : ℕ, B ≤ x ∧ 2 ≤ x ∧
      (x : ℝ) ^ (1 - eta) <
        (smoothShiftedPrimes x ⌊(x : ℝ) ^ theta⌋₊).card := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (4 : ℝ) (max (4 / theta) (4 / eta)))
  have hKfour : (4 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hKtheta : 4 / theta < (K : ℝ) :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hK
  have hKeta : 4 / eta < (K : ℝ) :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hK
  have hKnat : 4 ≤ K := by exact_mod_cast hKfour.le
  have hKpos : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have htheta' : 4 / (K : ℝ) < theta := by
    apply (div_lt_iff₀ hKr).mpr
    have := (div_lt_iff₀ htheta).mp hKtheta
    nlinarith
  have heta' : 4 / (K : ℝ) < eta := by
    apply (div_lt_iff₀ hKr).mpr
    have := (div_lt_iff₀ heta).mp hKeta
    nlinarith
  obtain ⟨Nextract, hextract⟩ := eventually_quantitative_extraction K hKnat
  have hloglim : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Nlog, hlog⟩ := Filter.eventually_atTop.mp
    (hloglim.eventually_ge_atTop (max (B : ℝ) 2))
  let eps : ℝ := 1 / (4 * (K : ℝ))
  have heps : 0 < eps := by dsimp [eps]; positivity
  obtain ⟨n, hnlarge, hnN⟩ := (hConj eps heps).exists_gt (max (max Nextract Nlog) 1)
  have hNextract : Nextract ≤ n := by omega
  have hNlog : Nlog ≤ n := by omega
  have hL := hlog n hNlog
  have hL_B : (B : ℝ) ≤ Real.log n := (le_max_left _ _).trans hL
  have hL_two : (2 : ℝ) ≤ Real.log n := (le_max_right _ _).trans hL
  have hnlarge' : (n : ℝ) ^ (1 - 1 / (4 * (K : ℝ))) < localg n := hnlarge
  obtain ⟨x, hxscale, hhalf⟩ := hextract n hNextract hnlarge'
  have hceilB : B ≤ ⌈Real.log n⌉₊ := by
    have hreal : (B : ℝ) ≤ ((⌈Real.log n⌉₊ : ℕ) : ℝ) := hL_B.trans (Nat.le_ceil _)
    exact_mod_cast hreal
  have hceil2 : 2 ≤ ⌈Real.log n⌉₊ := by
    have hreal : (2 : ℝ) ≤ ((⌈Real.log n⌉₊ : ℕ) : ℝ) := hL_two.trans (Nat.le_ceil _)
    exact_mod_cast hreal
  have hceilX : ⌈Real.log n⌉₊ ≤ polylogScale n K := Nat.le_self_pow hKpos.ne' _
  have hxB : B ≤ x := hceilB.trans (hceilX.trans hxscale)
  have hx2 : 2 ≤ x := hceil2.trans (hceilX.trans hxscale)
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hpow2 := polylog_scale_rpow_lower n K x hKpos hxscale
  have hceil2' : (2 : ℝ) ≤ ((⌈Real.log n⌉₊ : ℕ) : ℝ) := by exact_mod_cast hceil2
  have hpow4 : (4 : ℝ) ≤ (x : ℝ) ^ (2 / (K : ℝ)) := by nlinarith [hpow2]
  have hpow_sq : ((x : ℝ) ^ (1 / (K : ℝ))) ^ 2 = (x : ℝ) ^ (2 / (K : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hxpos)]
    congr 1
    ring
  have hpowone : (2 : ℝ) ≤ (x : ℝ) ^ (1 / (K : ℝ)) := by
    have hu := Real.rpow_nonneg (le_of_lt hxpos) (1 / (K : ℝ))
    nlinarith [hpow_sq]
  have hbase : 0 ≤ (x : ℝ) ^ (1 - 2 / (K : ℝ)) :=
    Real.rpow_nonneg (le_of_lt hxpos) _
  have heq : (x : ℝ) ^ (1 - 1 / (K : ℝ)) =
      (x : ℝ) ^ (1 / (K : ℝ)) * (x : ℝ) ^ (1 - 2 / (K : ℝ)) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have hfac : (x : ℝ) ^ (1 - 2 / (K : ℝ)) ≤
      (1 / 2 : ℝ) * (x : ℝ) ^ (1 - 1 / (K : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hpowone hbase
    rw [heq]
    nlinarith
  have htwo_four : 2 / (K : ℝ) ≤ 4 / (K : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) hKr.le
  have hpower : (x : ℝ) ^ (1 - eta) ≤ (x : ℝ) ^ (1 - 2 / (K : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hY : ⌊(x : ℝ) ^ (4 / (K : ℝ))⌋₊ ≤ ⌊(x : ℝ) ^ theta⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 htheta'.le)
  have hcard : ((smoothShiftedPrimes x ⌊(x : ℝ) ^ (4 / (K : ℝ))⌋₊).card : ℝ) ≤
      (smoothShiftedPrimes x ⌊(x : ℝ) ^ theta⌋₊).card := by
    exact_mod_cast Finset.card_le_card (smoothShiftedPrimes_mono _ _ _ hY)
  rw [shiftedSmoothCount_nat_rpow x (4 / (K : ℝ)) (by omega) (by positivity)] at hhalf
  exact ⟨x, hxB, hx2, ((hpower.trans hfac).trans_lt hhalf).trans_le hcard⟩

/-- The requested endpoint, stated with real scales and the actual largest
    prime factor.  It is conditional only on the explicitly stated local
    inverse-totient multiplicity conjecture. -/
theorem inverse_totient_implies_real_endpoint
    (hConj : NearLinearFibreConjecture) (theta eta : ℝ)
    (htheta : 0 < theta) (heta : 0 < eta) (B : ℝ) :
    ∃ x : ℝ, B < x ∧ 2 ≤ x ∧
      x ^ (1 - eta) < (shiftedSmoothCount x (x ^ theta) : ℝ) := by
  obtain ⟨b, hb⟩ := exists_nat_gt B
  obtain ⟨x, hbx, hx2, hsmooth⟩ :=
    inverse_totient_implies_shifted_smooth_primes hConj theta eta htheta heta b
  refine ⟨x, hb.trans_le (by exact_mod_cast hbx), by exact_mod_cast hx2, ?_⟩
  rw [shiftedSmoothCount_nat_rpow x theta (by omega) htheta.le]
  exact hsmooth

/-- In fact the witnesses may be taken from infinitely many natural scales. -/
theorem inverse_totient_implies_infinitely_many_nat_scales
    (hConj : NearLinearFibreConjecture) (theta eta : ℝ)
    (htheta : 0 < theta) (heta : 0 < eta) :
    {x : ℕ | 2 ≤ x ∧ (x : ℝ) ^ (1 - eta) <
      (shiftedSmoothCount x ((x : ℝ) ^ theta) : ℝ)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨x, hxB, hx2, hsmooth⟩ :=
    inverse_totient_implies_shifted_smooth_primes hConj theta eta htheta heta (B + 1)
  refine ⟨x, ⟨hx2, ?_⟩, by omega⟩
  rw [shiftedSmoothCount_nat_rpow x theta (by omega) htheta.le]
  exact hsmooth

end Erdos821Necessary

#print axioms Erdos821Necessary.fibre_finite
#print axioms Erdos821Necessary.greatestPrimeFactor_prime_dvd
#print axioms Erdos821Necessary.fibre_rankin_product
#print axioms Erdos821Necessary.fibre_rankin_exp
#print axioms Erdos821Necessary.candidate_count_le_smooth_add_sum
#print axioms Erdos821Necessary.large_fibre_forces_candidate_scale
#print axioms Erdos821Necessary.shiftedSmoothCount_nat_rpow
#print axioms Erdos821Necessary.eventual_polylog_budget_half
#print axioms Erdos821Necessary.eventually_quantitative_extraction
#print axioms Erdos821Necessary.eventually_extraction_log_scale
#print axioms Erdos821Necessary.inverse_totient_implies_shifted_smooth_primes
#print axioms Erdos821Necessary.inverse_totient_implies_real_endpoint
#print axioms Erdos821Necessary.inverse_totient_implies_infinitely_many_nat_scales
