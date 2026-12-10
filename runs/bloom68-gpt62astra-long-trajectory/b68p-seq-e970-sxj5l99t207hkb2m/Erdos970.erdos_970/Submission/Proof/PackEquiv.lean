import Submission.Proof.PackBank
import Submission.Proof.PackActual

/-! # A short-bank coprime-packing equivalence

A pointwise packing at the quadratic scale is sufficient but not known to be
necessary on every specified translate. This version allows a short progression
of compatible lifts. A uniform quadratic bound would force large packings on
at least half its members; conversely even one such member suffices.
-/
namespace Erdos970.Research.Brun.Pack
open Finset Real Filter

/-- Indices that are already coprime on the specified lift. -/
def unhit (a : ℤ) (n m : ℕ) : Finset ℕ := (range m).filter (fun i : ℕ => (a + i).natAbs.Coprime n)

/-- Fewer than the requisite holes would permit a cover with one fresh prime
for each missing site. The common CRT shift is allowed to change under this
operation, but none of the original phases changes in index coordinates. -/
theorem unhit_card_gt_of_bound {K t n m : ℕ} (a : ℤ) (hn : 0 < n)
    (hK : n.primeFactors.card + t ≤ K) (h : IntervalBound K m) : t < (unhit a n m).card := by
  classical
  let s := unhit a n m
  let q := fun i : ℕ => Nat.nth Nat.Prime (n+i)
  have hq : Function.Injective q := fun _ _ he => Nat.add_left_cancel ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he)
  have hqn (i : ℕ) : n < q i := by have := Nat.add_two_le_nth_prime (n+i); dsimp [q]; omega
  let P := n.primeFactors ∪ s.image q
  have hP : ∀ p ∈ P, p.Prime := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact Nat.prime_of_mem_primeFactors hp
    obtain ⟨i,-,rfl⟩ := mem_image.mp hp
    exact Nat.prime_nth_prime _
  by_contra! hfew
  have hcard : P.card ≤ K := (card_union_le ..).trans ((Nat.add_le_add_left ((card_image_le).trans hfew) _).trans hK)
  let r := fun p : ℕ => ((-a) % (p : ℤ)).toNat
  let r' := Function.extend q id r
  have hkeep (p : ℕ) (hp : p ∈ n.primeFactors) : r' p = r p := by
    apply Function.extend_apply'
    rintro ⟨i, rfl⟩
    exact (hqn i).not_ge (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨i, hi, hano⟩ := (bound_iff_residueAvoidance _ _).mp h P hP hcard r'
  by_cases hc : (a + i).natAbs.Coprime n
  · have his : i ∈ s := mem_filter.mpr ⟨mem_range.mpr hi,hc⟩
    apply hano (q i) (mem_union_right _ (mem_image_of_mem _ his))
    rw [show r' (q i) = i from hq.extend_apply id r i]
  · obtain ⟨p, hp, hd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hmem := hp.mem_primeFactors hpn hn.ne'
    apply hano p (mem_union_left _ hmem)
    rw [hkeep p hmem, ← Int.natCast_modEq_iff]
    have hcast : (r p : ℤ) = (-a) % p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))
    rw [hcast]
    apply (Int.ModEq.symm ?_).trans (Int.mod_modEq ..).symm
    exact Int.modEq_iff_dvd.mpr (by simpa only [sub_neg_eq_add, add_comm] using Int.natCast_dvd.mpr hd)

/-- Adding all primes through a constant multiple of the budget costs at most
one extra copy of the budget, for all sufficiently large budgets. -/
theorem eventually_prime_count_mul_le (A : ℕ) (hA : 0 < A) :
    ∀ᶠ k : ℕ in atTop, (Nat.primesLE (A*k)).card ≤ k := by
  have htop : Tendsto (fun k : ℕ => ((A*k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hA) tendsto_id)
  have hL := (tendsto_log_atTop.comp htop).eventually_ge_atTop ((log 4 + 1)*(A : ℝ))
  filter_upwards [htop.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos), hL,
    eventually_ge_atTop (2 : ℕ)] with k h hlog hk
  rw [Nat.floor_natCast] at h
  rw [Nat.primesLE_card_eq_primeCounting]
  apply (Nat.cast_le (α := ℝ)).mp
  apply h.trans
  have hx : 1 < ((A*k : ℕ) : ℝ) := Nat.one_lt_cast.mpr ((show 1 < k by omega).trans_le (Nat.le_mul_of_pos_left _ hA))
  rw [div_le_iff₀ (log_pos hx), Nat.cast_mul]
  have he := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg k)
  simp only [Function.comp_apply, Nat.cast_mul] at he
  linarith only [he]

/-- The bank has length `x`, not the period of a prime wheel. Its step is a
multiple of the old modulus and the entire primorial through the square side. -/
def BankAt (x k n : ℕ) (a : ℤ) : Prop :=
  ∃ H ⊆ range x, x ≤ 2*H.card ∧ ∀ h ∈ H, ∃ T ⊆ range (x^2), k < T.card ∧
    (T : Set ℕ).Pairwise (fun i j =>
      (bankSite a (n * primorial x) h i).natAbs.Coprime (bankSite a (n * primorial x) h j).natAbs)

/-- Finite forward implication. At a covered root this would ask for more
sites than the number of payer labels in a single lift. -/
theorem bankAt_of_larger_bound {k n x : ℕ} (hk : 0 < k) (hn : 0 < n) (hcard : n.primeFactors.card ≤ k)
    (hpi : (Nat.primesLE x).card ≤ k) (hx : 8*k ≤ x) (hB : IntervalBound (6*k) (x^2)) (a : ℤ) :
    BankAt x k n a := by
  let M := n * primorial x
  have hM := Nat.mul_pos hn (primorial_pos x)
  have hMc : M.primeFactors.card + 4*k ≤ 6*k := by
    rw [show M.primeFactors = n.primeFactors ∪ Nat.primesLE x by
      dsimp only [M]; rw [Nat.primeFactors_mul hn.ne' (primorial_pos x).ne', primeFactors_primorial]]
    have := card_union_le n.primeFactors (Nat.primesLE x)
    omega
  let s := unhit a M (x^2)
  have h₀ : 4*k < s.card := unhit_card_gt_of_bound a hM hMc hB
  have hsub : s ⊆ range (x^2) := filter_subset ..
  obtain ⟨H,hHx,hHH,hT⟩ := pack_bank_half (s := s) (a := a) hM (dvd_mul_left ..)
    (fun i hi => mem_range.mp (hsub hi)) (fun i hi p hp hpi => (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactors hp, hpi, Nat.dvd_of_mem_primeFactors hp⟩) (mem_filter.mp hi).2)
  refine ⟨H,hHx,hHH,fun h hh => ?_⟩
  obtain ⟨T,hTs,ht,hTx⟩ := hT h hh
  refine ⟨T, hTs.trans hsub, ?_, ht⟩
  by_contra! hfew
  have hx₀ : 0 < x := by omega
  have hb := hTx.trans (Nat.mul_le_mul_right _ hfew)
  have h₁ := Nat.mul_lt_mul_of_pos_right h₀ hx₀
  have h₂ := Nat.mul_le_mul_right s.card hx
  have h₃ := Nat.mul_le_mul_left k (show s.card-1 ≤ s.card from Nat.sub_le ..)
  nlinarith only [hb,h₁,h₂,h₃]

/-- A slightly enlarged input modulus keeps all the original divisibility
choices on every lift. The converse doesn't require the packing sites to be
known to avoid the original modulus. -/
theorem bound_of_bankAt {x k : ℕ} (hx : 0 < x) (hb : ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, BankAt x k n a) : IntervalBound k (x^2) := by
  intro n hn hcard a
  obtain ⟨H,-,hH,hh⟩ := hb n hn hcard a
  obtain ⟨h,hmem⟩ := card_pos.mp (by omega : 0 < H.card)
  obtain ⟨T,hT,ht,hpair⟩ := hh h hmem
  by_contra! hall
  have pay (i : T) : ∃ p ∈ n.primeFactors, p ∣ (bankSite a (n * primorial x) h i.val).natAbs := by
    obtain ⟨p, hp, hd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hall i (mem_range.mp (hT i.property)))
    exact ⟨p, hp.mem_primeFactors hpn hn.ne', (dvd_bankSite_iff (hpn.trans (dvd_mul_right ..)) h i).mpr hd⟩
  choose f hf hfd using pay
  let g := fun i : T => (⟨f i, hf i⟩ : n.primeFactors)
  have hg : Function.Injective g := by
    intro i j he
    apply Subtype.ext
    by_contra hij
    have hfe : f i = f j := congrArg Subtype.val he
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨f i, Nat.prime_of_mem_primeFactors (hf i), hfd i,hfe.symm ▸ hfd j⟩
      (hpair i.property j.property hij)
  exact ht.not_ge ((show T.card ≤ n.primeFactors.card by simpa using Fintype.card_le_of_injective g hg).trans hcard)

/-- Equivalence with a pointwise short-bank test for the *given* modulus `n`.
One uniform `A` must work for every possible starting integer and modulus. -/
theorem quadratic_iff_bank :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (uniformLength k : ℝ) ≤ C*k^2) ↔
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, BankAt (A*k) k n a := by
  constructor
  · rintro ⟨C,hC,hbound⟩
    let D := ⌈C⌉₊ + 1
    let A := 8*D
    have hD : 0 < D := Nat.succ_pos _
    have hA : 0 < A := Nat.mul_pos (by decide) hD
    refine ⟨A,hA,?_⟩
    filter_upwards [eventually_prime_count_mul_le A hA, eventually_gt_atTop (0 : ℕ)] with k hpi hk n hn hnc a
    have h8 : 8*k ≤ A*k := Nat.mul_le_mul_right _ (by dsimp only [A]; omega)
    apply bankAt_of_larger_bound hk hn hnc hpi h8 _ a
    apply (bound_iff_function_le ..).mpr
    apply (Nat.cast_le (α := ℝ)).mp
    apply (hbound (6*k) (Nat.mul_pos (by decide) hk)).trans
    have hD' : C ≤ (D : ℝ) := (Nat.le_ceil C).trans (by dsimp [D]; norm_num)
    have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hcoef : C*36 ≤ (A : ℝ)^2 := by
      dsimp only [A]; push_cast
      nlinarith only [hD', sq_nonneg (D - (1:ℝ)), hD₁]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hcoef (sq_nonneg (k : ℝ))]
  · rintro ⟨A,hA,hbank⟩
    obtain ⟨K,hK⟩ := eventually_atTop.mp hbank
    let B := max (A^2) (uniformLength K)
    have hB : 0 < B := (pow_pos hA 2).trans_le (le_max_left ..)
    refine ⟨B, Nat.cast_pos.mpr hB, fun k hk => ?_⟩
    suffices hh : uniformLength k ≤ B*k^2 by exact_mod_cast hh
    by_cases h : K ≤ k
    · have hb' := function_le_of_bound (bound_of_bankAt (Nat.mul_pos hA hk) (hK k h))
      rw [mul_pow] at hb'
      exact hb'.trans (Nat.mul_le_mul_right _ (le_max_left ..))
    · exact (function_mono (le_of_not_ge h)).trans ((le_max_right ..).trans (Nat.le_mul_of_pos_right B (pow_pos hk 2)))

end Erdos970.Research.Brun.Pack
