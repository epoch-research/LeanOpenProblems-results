import Submission.E773.Laws
import Submission.E773.PrimeGeometry
import Submission.E773.PrimeShell
/-!
# The cofinal prime and arithmetic budget supply law

Count split primes in `[4ᵏ,4ᵏ⁺¹)` and take the root of the upper endpoint as the level.
The budget is an integer root of the level; integer estimates suffice after
absorption of the fixed polynomial and divisor constants.
-/

namespace E773
noncomputable section
open Filter Finset Erdos773.PrimeBand

private theorem poly_eventually_le_two_pow (A r : ℕ) :
    ∀ᶠ n : ℕ in atTop, A*n^r ≤ 2^n := by
  have h := ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) r
    (by norm_num : (1 : ℝ) < 2)).const_mul_left (A : ℝ)).def zero_lt_one
  filter_upwards [h] with k hk
  change ‖(A:ℝ) * (k : ℝ)^r‖ ≤ 1 * ‖(2:ℝ)^k‖ at hk
  simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (A:ℝ)*(k:ℝ)^r),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)] at hk
  exact_mod_cast hk

/-- Integral subpower bound, including on a whole initial range. -/
theorem exists_pow_divisors_le_const_mul (r : ℕ) (hr : r ≠ 0) :
    ∃ C : ℕ, ∀ n : ℕ, n.divisors.card ^ r ≤ C*n := by
  have he : ∀ᶠ k : ℕ in atTop, k^r ≤ 2^k := by simpa using poly_eventually_le_two_pow 1 r
  obtain ⟨s,hs⟩ := eventually_atTop.mp he
  let c : ℕ := 2*(s+1)^r
  have hc : 1 ≤ c := by
    change 0 < 2*(s+1)^r
    positivity
  have hbound (k : ℕ) : (k+1)^r ≤ c * 2^k := by
    by_cases h : k+1<s
    · calc
        _ ≤ (s+1)^r := Nat.pow_le_pow_left (by omega) r
        _ ≤ c := by dsimp [c]; omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
    · exact (hs _ (le_of_not_gt h)).trans (by
        rw [pow_succ]
        have : 2 ≤ c := by
          dsimp [c]
          have haux : 0 < (s+1)^r := by positivity
          omega
        simpa only [mul_comm (2^k)] using Nat.mul_le_mul_right (2^k) this)
  refine ⟨c^(2^r), fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, hr]
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  calc
    ∏ x ∈ n.primeFactors, (n.factorization x + 1)^r
        ≤ ∏ x ∈ n.primeFactors, (if x<2^r then c else 1)*x^(n.factorization x) := by
      apply Finset.prod_le_prod' (fun x hx => ?_)
      have h2 := (Nat.prime_of_mem_primeFactors hx).two_le
      split_ifs with hx'
      · exact (hbound _).trans <| Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
      · rw [one_mul]
        calc
          _ ≤ (2 ^ n.factorization x) ^ r :=
            Nat.pow_le_pow_left (n.factorization x).lt_two_pow_self.succ_le r
          _ = (2 ^ r) ^ n.factorization x := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt hx') _
    _ = c^((n.primeFactors.filter (· < 2^r)).card)*n := by
      rw [prod_mul_distrib, ← prod_filter, prod_const, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right hc
      exact (card_le_card (t:=range (2^r)) (fun x hx => mem_range.mpr (mem_filter.mp hx).2)).trans_eq (card_range _)

/-- On the dyadic level `2^(k+1)`, choose representatives of all split primes in the shell. -/
theorem exists_shellBand (k : ℕ) :
    ∃ B : PrimeBand (2^(k+1)), B.reps.card = (splitShell k).card := by
  classical
  let s := splitShell k
  let root (p : s) : OrderedRoot (p:ℕ) :=
    chooseRoot p (mem_filter.mp p.property).2.1 (mem_filter.mp p.property).2.2
  let b (p : s) : Ang := ((root p).x, (root p).y)
  have hb (p : s) : D (b p) = ((p:ℕ):ℤ) := by
    dsimp [D,b]
    exact_mod_cast (root p).norm_eq
  have inj : Function.Injective b := fun i j hij => by
    apply Subtype.ext
    exact_mod_cast ((hb i).symm.trans <| (congrArg D hij).trans (hb j))
  let reps := Finset.univ.image b
  have hshort : short (2^(k+1)) = 4^(k+1) := by
    change (2^(k+1))^2 = 4^(k+1)
    rw [← pow_mul, mul_comm, pow_mul]; rfl
  refine ⟨{ reps := reps, octant := ?_, prime := ?_, band := ?_, norm_inj := ?_ }, ?_⟩
  · intro a ha; obtain ⟨p, -, rfl⟩ := mem_image.mp ha
    dsimp [b]
    exact ⟨by exact_mod_cast (root p).y_pos, by exact_mod_cast (root p).y_lt_x⟩
  · intro a ha; obtain ⟨p, -, rfl⟩ := mem_image.mp ha
    rw [hb, Int.toNat_natCast]; exact (mem_filter.mp p.property).2.1
  · intro a ha; obtain ⟨p, -, rfl⟩ := mem_image.mp ha
    obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_filter.mp p.property).1
    rw [hb,hshort]
    exact_mod_cast And.intro (show 4^(k+1) ≤ 4*(p:ℕ) by rw [pow_succ]; omega) hh.le
  · intro a ha a' ha'; obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp ha'
    intro h
    rw [hb,hb] at h
    apply congrArg b (Subtype.ext ?_)
    exact_mod_cast h
  · change (Finset.univ.image b).card = _
    rw [card_image_of_injective _ inj, card_univ,Fintype.card_coe]

private theorem log_budget_poly (k : ℕ) :
    Nat.log 2 (bigN (2^(k+1))+2)+1 ≤ 200000*(k+1)^3 := by
  have hn : bigN (2^(k+1)) = 2^((k+1)*100000) := (pow_mul ..).symm
  have h : bigN (2^(k+1))+2 ≤ 2^((k+1)*100000+2) := by
    rw [hn, pow_add]; norm_num
    have : 0 < 2^((k+1)*100000) := by positivity
    omega
  have hh := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by decide)] at hh
  have ht := Nat.le_self_pow (by decide : 3 ≠ 0) (k+1)
  omega

set_option exponentiation.threshold 1100000 in
/-- Cofinal Gaussian prime bands with one budget dominating all ambient divisor losses. -/
theorem supplyLaw : SupplyLaw := by
  classical
  intro E lmin Kmin
  -- Make the root exponent positive even if E=0.
  let r := E+1
  have hr : r ≠ 0 := by dsimp [r]; omega
  obtain ⟨C,hC⟩ := exists_pow_divisors_le_const_mul (r*1000002) (Nat.mul_ne_zero hr (by decide))
  have hW : ∀ᶠ k : ℕ in atTop, (200000*(k+1)^3)^r ≤ 2^(k+1) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually <| poly_eventually_le_two_pow (200000^r) (3*r)] with k hk
    simpa only [mul_pow,← pow_mul] using hk
  obtain ⟨k, hk, hg, hw⟩ := frequently_atTop.mp (frequently_many_splitShell.and_eventually hW)
    (lmin + Kmin^r + 100 + C)
  let l := 2^(k+1)
  let K := Nat.nthRoot r l
  have hkl : k+1 ≤ l := (k+1).lt_two_pow_self.le
  have hpoly : 200000*(k+1)^3 ≤ K := (Nat.le_nthRoot_iff hr).2 hw
  have hK2 : 2 ≤ K := by
    have : 0 < (k+1)^3 := by positivity
    omega
  obtain ⟨B,hrep⟩ := exists_shellBand k
  refine ⟨l, by omega, K, (Nat.le_nthRoot_iff hr).2 (by omega), B, ⟨hK2, (log_budget_poly k).trans hpoly, ?_⟩, ?_, ?_⟩
  · intro n hn
    apply (Nat.le_nthRoot_iff hr).2
    apply (Nat.pow_le_pow_iff_left (by decide : 1000002 ≠ 0)).mp
    calc
      _ = n.divisors.card^(r*1000002) := (pow_mul n.divisors.card r 1000002).symm
      _ ≤ C*n := hC n
      _ ≤ l * (100*l^1000000) := by
        apply Nat.mul_le_mul (by omega)
        simpa only [bigN, ← pow_mul] using hn
      _ ≤ l^(1000000+1)*l := by
        rw [pow_succ l 1000000, mul_comm 100, mul_comm l (_ * _)]
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left _ (by omega)
      _ = l^1000002 := (pow_succ l 1000001).symm
  · change short (2^(k+1)) ≤ K * B.reps.card
    rw [hrep,short,← pow_mul, mul_comm (k+1),pow_mul]
    change 4^(k+1) ≤ K * (splitShell k).card
    rw [pow_succ]
    calc
      _ ≤ ((k+1)^3*(splitShell k).card)*4 := Nat.mul_le_mul_right 4 hg
      _ = (4*(k+1)^3)*(splitShell k).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · exact (Nat.pow_le_pow_right (by omega : 0 < K) (Nat.le_succ E)).trans (Nat.pow_nthRoot_le (Or.inl hr))

end
end E773
