import Submission.Necessary
import Submission.Pigeonhole

/-!
# A conditional equivalence for Erdős 821

The shifted-smooth-prime density asserted below is an explicit hypothesis, not
an unconditional theorem.  The proof of the converse reduces it to the finite
smooth-product pigeonhole, using entirely elementary, quantified estimates.

For a small loss `δ`, take `K > 6/δ`, `theta = eta = 1/K`,
`Y = floor (x^(1/K))`, and `k = Y²`.  On a sufficiently large scale,
`Y^K ≤ x ≤ Y^(K+1)` and the odd smooth-prime pool has at least `Y^(K-1)`
elements.  The capacity is at most `x^(3Y) ≤ Y^k`, while the binomial
coefficient is at least `Y^((K-4)k)`.  Thus the natural threshold
`B = Y^((K-5)k)` satisfies the strict pigeonhole inequality.  The budget
`6 ≤ (K+1)δ` also ensures `((x-1)^k)^(1-δ) ≤ B`.
-/

namespace Erdos821Equivalent

open Finset
open Erdos821Necessary
open Erdos821.Pigeonhole

/-- The natural-scale density input, demanded at arbitrarily large scales. -/
def ShiftedSmoothDensity : Prop :=
  ∀ theta eta : ℝ, 0 < theta → 0 < eta → ∀ N : ℕ,
    ∃ x : ℕ, N < x ∧
      (x : ℝ) ^ (1 - eta) <
        (shiftedSmoothCount x ((x : ℝ) ^ theta) : ℝ)

/-- A useful elementary lower bound for a binomial coefficient. -/
theorem pow_le_choose_of_mul_le {a k n : ℕ} (hk : 0 < k)
    (h : k * a ≤ n + 1 - k) : a ^ k ≤ n.choose k := by
  have hpow : (k * a) ^ k ≤ (n + 1 - k) ^ k := Nat.pow_le_pow_left h k
  have hdesc : (n + 1 - k) ^ k ≤ k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial n k
  have hfact : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
  apply Nat.le_of_mul_le_mul_left (c := k ^ k) _ (pow_pos hk _)
  calc
    k ^ k * a ^ k = (k * a) ^ k := by rw [mul_pow]
    _ ≤ (n + 1 - k) ^ k := hpow
    _ ≤ k.factorial * n.choose k := hdesc
    _ ≤ k ^ k * n.choose k := Nat.mul_le_mul_right _ hfact

/-- A very crude but uniform capacity bound: at most `Y` factors, each at
    most `X^3`. It is intentionally elementary, with no prime-count estimates. -/
theorem smooth_capacity_le_cube_power (X Y k : ℕ) (hX : 2 ≤ X)
    (hk : k ≤ X) : smoothCapacity Y ((X - 1) / 2) k ≤ X ^ (3 * Y) := by
  have hcard : Y.primesLE.card ≤ Y := by
    calc
      Y.primesLE.card ≤ (Finset.Icc 1 Y).card := by
        apply Finset.card_le_card
        intro q hq
        obtain ⟨hqY, hqp⟩ := Nat.mem_primesLE.mp hq
        exact Finset.mem_Icc.mpr ⟨hqp.one_lt.le, hqY⟩
      _ = Y := by simp
  have hfac : ∀ q ∈ Y.primesLE, k * Nat.log q ((X - 1) / 2) + 1 ≤ X ^ 3 := by
    intro q _
    have hlog : Nat.log q ((X - 1) / 2) ≤ X :=
      (Nat.log_le_self _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    have hmul : k * Nat.log q ((X - 1) / 2) ≤ X * X := Nat.mul_le_mul hk hlog
    have h2 : 2 * X ^ 2 ≤ X ^ 3 := by
      calc
        2 * X ^ 2 ≤ X * X ^ 2 := Nat.mul_le_mul_right _ hX
        _ = X ^ 3 := by ring
    have hxpow : 1 ≤ X ^ 2 := by
      have hp : 0 < X ^ 2 := pow_pos (by omega) _
      omega
    nlinarith
  calc
    smoothCapacity Y ((X - 1) / 2) k ≤ ∏ _q ∈ Y.primesLE, X ^ 3 := by
      unfold smoothCapacity
      exact Finset.prod_le_prod (by simp) hfac
    _ = (X ^ 3) ^ Y.primesLE.card := by simp
    _ ≤ (X ^ 3) ^ Y := Nat.pow_le_pow_right (by positivity) hcard
    _ = X ^ (3 * Y) := by rw [pow_mul]

/-- The power-scale estimates imply the strict finite pigeonhole criterion.
    The choice `k = Y²` grows faster than the `Y` capacity factors. -/
theorem numerical_pigeonhole_criterion (X Y K : ℕ) (P : Finset ℕ)
    (hK : 5 ≤ K) (hY2 : 2 ≤ Y)
    (hYlarge : 3 * (K + 1) ≤ Y)
    (hlo : Y ^ K ≤ X) (hhi : X ≤ Y ^ (K + 1))
    (hpool : Y ^ (K - 1) ≤ P.card) :
    smoothCapacity Y ((X - 1) / 2) (Y ^ 2) * Y ^ ((K - 5) * Y ^ 2) <
      2 * P.card.choose (Y ^ 2) := by
  let k : ℕ := Y ^ 2
  have hkY : k ≤ Y ^ (K - 2) := by
    dsimp [k]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hkX : k ≤ X := by
    calc
      k ≤ Y ^ K := by
        dsimp [k]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ X := hlo
  have hX : 2 ≤ X := by
    have : 2 ≤ k := by dsimp [k]; nlinarith
    omega
  have hcap : smoothCapacity Y ((X - 1) / 2) k ≤ Y ^ k := by
    have hexp : (K + 1) * (3 * Y) ≤ k := by
      have hm := Nat.mul_le_mul_right Y hYlarge
      dsimp [k]
      nlinarith
    calc
      smoothCapacity Y ((X - 1) / 2) k ≤ X ^ (3 * Y) :=
        smooth_capacity_le_cube_power X Y k hX hkX
      _ ≤ (Y ^ (K + 1)) ^ (3 * Y) := Nat.pow_le_pow_left hhi _
      _ = Y ^ ((K + 1) * (3 * Y)) := (pow_mul Y (K + 1) (3 * Y)).symm
      _ ≤ Y ^ k := Nat.pow_le_pow_right (by omega) hexp
  have htwice : 2 * Y ^ (K - 2) ≤ Y ^ (K - 1) := by
    calc
      2 * Y ^ (K - 2) ≤ Y * Y ^ (K - 2) := Nat.mul_le_mul_right _ hY2
      _ = Y ^ (K - 1) := by
        rw [← pow_succ']
        congr 1
        omega
  have hshift : k * Y ^ (K - 4) ≤ P.card + 1 - k := by
    have heq : k * Y ^ (K - 4) = Y ^ (K - 2) := by
      dsimp [k]
      rw [← pow_add]
      congr 1
      omega
    rw [heq]
    omega
  have hkpos : 0 < k := by dsimp [k]; positivity
  have hchoose : Y ^ ((K - 4) * k) ≤ P.card.choose k := by
    have h := pow_le_choose_of_mul_le hkpos hshift
    rw [← pow_mul] at h
    exact h
  have hpowpos : 0 < Y ^ ((K - 4) * k) := by positivity
  have hchoosepos : 0 < P.card.choose k := hpowpos.trans_le hchoose
  have hbound : smoothCapacity Y ((X - 1) / 2) k * Y ^ ((K - 5) * k) ≤
      P.card.choose k := by
    calc
      smoothCapacity Y ((X - 1) / 2) k * Y ^ ((K - 5) * k) ≤
          Y ^ k * Y ^ ((K - 5) * k) := Nat.mul_le_mul_right _ hcap
      _ = Y ^ ((K - 4) * k) := by
        rw [← pow_add]
        have heq : K - 4 = 1 + (K - 5) := by omega
        rw [heq, Nat.add_mul, one_mul]
      _ ≤ P.card.choose k := hchoose
  dsimp [k] at *
  omega


/-- Flooring the real `K`th root sandwiches `x` between two natural powers. -/
theorem floor_root_power_bounds (x K : ℕ) (hx : 0 < x) (hK : 0 < K) :
    let Y := ⌊(x : ℝ) ^ (1 / (K : ℝ))⌋₊
    Y ^ K ≤ x ∧ x ≤ (Y + 1) ^ K := by
  let r : ℝ := (x : ℝ) ^ (1 / (K : ℝ))
  let Y : ℕ := ⌊r⌋₊
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  have hrid : r ^ K = (x : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ x)]
    rw [div_mul_cancel₀ 1 hKr, Real.rpow_one]
  have hlow : (Y : ℝ) ^ K ≤ r ^ K :=
    pow_le_pow_left₀ (by positivity) (Nat.floor_le hr) K
  have hhigh : r ^ K ≤ ((Y + 1 : ℕ) : ℝ) ^ K := by
    apply pow_le_pow_left₀ hr
    simpa [Y] using (Nat.lt_floor_add_one r).le
  change Y ^ K ≤ x ∧ x ≤ (Y + 1) ^ K
  constructor
  · exact_mod_cast hlow.trans_eq hrid
  · exact_mod_cast hrid.symm.le.trans hhigh

/-- A root lower bound converts a density exponent into an integer power. -/
theorem root_density_lower (x Y K : ℕ) (hK : 1 ≤ K) (hlo : Y ^ K ≤ x) :
    ((Y ^ (K - 1) : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 - 1 / (K : ℝ)) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hexp : 0 ≤ (1 - 1 / (K : ℝ)) := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have : 1 / (K : ℝ) ≤ 1 := by
      apply (div_le_one hKr).mpr
      assumption
    linarith
  have hle : (Y : ℝ) ^ K ≤ (x : ℝ) := by exact_mod_cast hlo
  have hp := Real.rpow_le_rpow (show (0 : ℝ) ≤ (Y : ℝ) ^ K by positivity) hle hexp
  have hid : ((Y : ℝ) ^ K) ^ (1 - 1 / (K : ℝ)) = (Y : ℝ) ^ (K - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Y)]
    have heq : (K : ℝ) * (1 - 1 / (K : ℝ)) = ((K - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hK]
      push_cast
      field_simp
    rw [heq, Real.rpow_natCast]
  rw [hid] at hp
  exact_mod_cast hp

/-- The finite palette is the desired prime pool after discarding `2`.
    The strict density inequality absorbs the loss of that one prime. -/
theorem odd_smooth_pool (x Y K : ℕ) (hK : 1 ≤ K) (hY : 1 ≤ Y)
    (hlo : Y ^ K ≤ x)
    (hdensity : (x : ℝ) ^ (1 - 1 / (K : ℝ)) <
      (smoothShiftedPrimes x Y).card) :
    ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ p ≤ x) ∧
      (∀ p ∈ P, p - 1 ∈ (Y + 1).smoothNumbers) ∧
      Y ^ (K - 1) ≤ P.card := by
  classical
  let S := smoothShiftedPrimes x Y
  let P := S.erase 2
  have hcardreal : ((Y ^ (K - 1) : ℕ) : ℝ) < (S.card : ℝ) :=
    (root_density_lower x Y K hK hlo).trans_lt hdensity
  have hcard : Y ^ (K - 1) < S.card := by exact_mod_cast hcardreal
  have herase : S.card - 1 ≤ P.card := Finset.pred_card_le_card_erase
  refine ⟨P, ?_, ?_, by omega⟩
  · intro p hp
    have hpS : p ∈ S := (Finset.mem_erase.mp hp).2
    have hpne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    obtain ⟨hprime, hpx, _⟩ := (mem_smoothShiftedPrimes_iff x Y p hY).mp hpS
    exact ⟨hprime, by have := hprime.two_le; omega, hpx⟩
  · intro p hp
    have hpS : p ∈ S := (Finset.mem_erase.mp hp).2
    have hp' : p ∈ smoothShiftedPrimes x Y := hpS
    simp only [smoothShiftedPrimes, Finset.mem_filter, Finset.mem_range] at hp'
    apply Nat.mem_smoothNumbers_of_primeFactors_subset
    · have := hp'.2.1.two_le
      omega
    · intro q hq
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hp'.2.2 q hq))


/-- The natural threshold used in the pigeonhole exceeds the required
    real-power threshold.  The budget `6 ≤ (K+1)δ` pays for all losses. -/
theorem threshold_dominates_rpow (X Y K k : ℕ) (δ : ℝ)
    (hK : 5 ≤ K) (hY : 1 ≤ Y) (hδ : δ ≤ 1)
    (hbudget : 6 ≤ ((K : ℝ) + 1) * δ)
    (hhi : X ≤ Y ^ (K + 1)) :
    (((X - 1) ^ k : ℕ) : ℝ) ^ (1 - δ) ≤
      ((Y ^ ((K - 5) * k) : ℕ) : ℝ) := by
  have hn : (X - 1) ^ k ≤ Y ^ ((K + 1) * k) := by
    calc
      (X - 1) ^ k ≤ X ^ k := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ ≤ (Y ^ (K + 1)) ^ k := Nat.pow_le_pow_left hhi _
      _ = Y ^ ((K + 1) * k) := (pow_mul Y (K + 1) k).symm
  have hr : (((X - 1) ^ k : ℕ) : ℝ) ≤ (Y : ℝ) ^ ((K + 1) * k) := by
    exact_mod_cast hn
  have hbase : 1 ≤ (Y : ℝ) := by exact_mod_cast hY
  have hbudget' : ((K : ℝ) + 1) * (1 - δ) ≤ (K : ℝ) - 5 := by
    nlinarith
  have hmult := mul_le_mul_of_nonneg_right hbudget' (show (0 : ℝ) ≤ k by positivity)
  have hexp : (((K + 1) * k : ℕ) : ℝ) * (1 - δ) ≤
      (((K - 5) * k : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hK]
    nlinarith [hmult]
  calc
    (((X - 1) ^ k : ℕ) : ℝ) ^ (1 - δ) ≤
        ((Y : ℝ) ^ ((K + 1) * k)) ^ (1 - δ) :=
      Real.rpow_le_rpow (by positivity) hr (by linarith)
    _ = (Y : ℝ) ^ ((((K + 1) * k : ℕ) : ℝ) * (1 - δ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Y)]
    _ ≤ (Y : ℝ) ^ (((K - 5) * k : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase hexp
    _ = ((Y ^ ((K - 5) * k) : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]

/-- Arbitrarily large shifted-smooth-prime density supplies the explicit
    finite smooth witnesses; this does not assert the density hypothesis. -/
theorem smooth_witnesses_of_density (H : ShiftedSmoothDensity) :
    SmoothWitnessHypothesis := by
  intro δ hδpos hδhalf N
  obtain ⟨K, hK⟩ := exists_nat_gt (max (6 : ℝ) (6 / δ))
  have hKsix : (6 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hKdiv : 6 / δ < (K : ℝ) := (le_max_right _ _).trans_lt hK
  have hKnat : 5 ≤ K := by
    have h : 6 < K := by exact_mod_cast hKsix
    omega
  have hKpos : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hbudget : 6 ≤ ((K : ℝ) + 1) * δ := by
    have h := (div_lt_iff₀ hδpos).mp hKdiv
    nlinarith
  let T : ℕ := max (N + 1) (max 2 (max (2 ^ K) (3 * (K + 1))))
  obtain ⟨x, hx, hdensity⟩ := H (1 / (K : ℝ)) (1 / (K : ℝ))
    (by positivity) (by positivity) (T ^ K)
  have hxpos : 0 < x := by omega
  let Y : ℕ := ⌊(x : ℝ) ^ (1 / (K : ℝ))⌋₊
  have hroot : Y ^ K ≤ x ∧ x ≤ (Y + 1) ^ K :=
    floor_root_power_bounds x K hxpos hKpos
  have hTY : T ≤ Y := by
    by_contra hnot
    have hpow : (Y + 1) ^ K ≤ T ^ K :=
      Nat.pow_le_pow_left (by omega) K
    exact (Nat.not_lt_of_ge (hroot.2.trans hpow)) hx
  have hYbounds : N + 1 ≤ Y ∧ 2 ≤ Y ∧ 2 ^ K ≤ Y ∧ 3 * (K + 1) ≤ Y := by
    simpa [T, max_le_iff] using hTY
  have hhi : x ≤ Y ^ (K + 1) := by
    calc
      x ≤ (Y + 1) ^ K := hroot.2
      _ ≤ (2 * Y) ^ K := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ K * Y ^ K := by rw [mul_pow]
      _ ≤ Y * Y ^ K := Nat.mul_le_mul_right _ hYbounds.2.2.1
      _ = Y ^ (K + 1) := by rw [pow_succ]; ac_rfl
  have hxone : 1 ≤ x := by omega
  rw [shiftedSmoothCount_nat_rpow x (1 / (K : ℝ)) hxone (by positivity)] at hdensity
  have hdensity' : (x : ℝ) ^ (1 - 1 / (K : ℝ)) <
      (smoothShiftedPrimes x Y).card := by
    simpa [Y] using hdensity
  obtain ⟨P, hP, hsmooth, hpool⟩ :=
    odd_smooth_pool x Y K (by omega) (by omega) hroot.1 hdensity'
  let k : ℕ := Y ^ 2
  let B : ℕ := Y ^ ((K - 5) * k)
  refine ⟨P, x, Y, k, B, hP, hsmooth, ?_, ?_, ?_⟩
  · simpa [k, B] using numerical_pigeonhole_criterion x Y K P hKnat
      hYbounds.2.1 hYbounds.2.2.2 hroot.1 hhi hpool
  · have hYk : Y ≤ k := by
      dsimp [k]
      exact Nat.le_self_pow (by decide) Y
    have hNk : N ≤ k := by omega
    exact hNk.trans_lt Nat.lt_two_pow_self
  · exact threshold_dominates_rpow x Y K k δ hKnat (by omega) (by linarith)
      hbudget hhi


/-- The smooth witness criterion implies the complete inverse-totient
    infinitude conjecture, directly via the finite smooth pigeonhole. -/
theorem inverse_totient_of_smooth_witnesses (H : SmoothWitnessHypothesis) :
    NearLinearFibreConjecture := by
  intro ε hε
  let δ : ℝ := min ε (1 / 2)
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨P, X, Y, k, B, hP, hsmooth, hcrit, hN, hB⟩ := H δ hδpos hδhalf N
  obtain ⟨n, _, _, _, hnlo, hnhi, hf⟩ :=
    smooth_prime_product_pigeonhole P X Y k B hP hsmooth hcrit
  have hn1 : 1 ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow.trans hnlo
  have hnle : (n : ℝ) ≤ (((X - 1) ^ k : ℕ) : ℝ) := by exact_mod_cast hnhi
  have heps : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hbound : (n : ℝ) ^ (1 - δ) ≤ (((X - 1) ^ k : ℕ) : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow (by positivity) hnle (by linarith)
  have hf' : (B : ℝ) < (localg n : ℝ) := by
    change B < localg n at hf
    exact_mod_cast hf
  exact ⟨n, (heps.trans (hbound.trans hB)).trans_lt hf', hN.trans_le hnlo⟩

/-- Conditional converse: the explicit natural-scale density hypothesis
    implies the full inverse-totient multiplicity conjecture. -/
theorem shifted_smooth_density_implies_inverse_totient (H : ShiftedSmoothDensity) :
    NearLinearFibreConjecture :=
  inverse_totient_of_smooth_witnesses (smooth_witnesses_of_density H)

/-- The necessary direction from `Necessary.lean`, in the exact density form
    used for the converse. -/
theorem inverse_totient_implies_shifted_smooth_density
    (H : NearLinearFibreConjecture) : ShiftedSmoothDensity := by
  intro theta eta htheta heta N
  obtain ⟨x, hx, hxN⟩ :=
    (inverse_totient_implies_infinitely_many_nat_scales H theta eta htheta heta).exists_gt N
  exact ⟨x, hxN, hx.2⟩

/-- Exact conditional equivalence.  Neither side is asserted unconditionally. -/
theorem inverse_totient_iff_shifted_smooth_density :
    NearLinearFibreConjecture ↔ ShiftedSmoothDensity :=
  ⟨inverse_totient_implies_shifted_smooth_density,
    shifted_smooth_density_implies_inverse_totient⟩

/-- The same equivalence with the totient fiber written out explicitly. -/
theorem inverse_totient_fiber_iff_shifted_smooth_density :
    (∀ ε : ℝ, 0 < ε →
      {n : ℕ | (n : ℝ) ^ (1 - ε) <
        (({m : ℕ | Nat.totient m = n}.ncard : ℕ) : ℝ)}.Infinite) ↔
      ShiftedSmoothDensity := by
  change NearLinearFibreConjecture ↔ ShiftedSmoothDensity
  exact inverse_totient_iff_shifted_smooth_density

/-- A fully expanded formulation, displaying both the totient fiber and
    the arbitrarily-large-scale density condition. -/
theorem inverse_totient_fiber_iff_explicit_density :
    (∀ ε : ℝ, 0 < ε →
      {n : ℕ | (n : ℝ) ^ (1 - ε) <
        (({m : ℕ | Nat.totient m = n}.ncard : ℕ) : ℝ)}.Infinite) ↔
    (∀ theta eta : ℝ, 0 < theta → 0 < eta → ∀ N : ℕ,
      ∃ x : ℕ, N < x ∧
        (x : ℝ) ^ (1 - eta) <
          (shiftedSmoothCount x ((x : ℝ) ^ theta) : ℝ)) :=
  inverse_totient_fiber_iff_shifted_smooth_density

/-- Equivalently, the good natural scales are infinite for every pair of
    positive exponents, exactly matching the necessary theorem's endpoint. -/
theorem inverse_totient_iff_infinitely_many_nat_scales :
    NearLinearFibreConjecture ↔
      (∀ theta eta : ℝ, 0 < theta → 0 < eta →
        {x : ℕ | 2 ≤ x ∧ (x : ℝ) ^ (1 - eta) <
          (shiftedSmoothCount x ((x : ℝ) ^ theta) : ℝ)}.Infinite) := by
  constructor
  · intro H theta eta htheta heta
    exact inverse_totient_implies_infinitely_many_nat_scales H theta eta htheta heta
  · intro H
    apply shifted_smooth_density_implies_inverse_totient
    intro theta eta htheta heta N
    obtain ⟨x, hx, hxN⟩ := (H theta eta htheta heta).exists_gt N
    exact ⟨x, hxN, hx.2⟩

end Erdos821Equivalent

#print axioms Erdos821Equivalent.numerical_pigeonhole_criterion
#print axioms Erdos821Equivalent.smooth_witnesses_of_density
#print axioms Erdos821Equivalent.inverse_totient_of_smooth_witnesses
#print axioms Erdos821Equivalent.shifted_smooth_density_implies_inverse_totient
#print axioms Erdos821Equivalent.inverse_totient_implies_shifted_smooth_density
#print axioms Erdos821Equivalent.inverse_totient_iff_shifted_smooth_density
#print axioms Erdos821Equivalent.inverse_totient_fiber_iff_shifted_smooth_density
#print axioms Erdos821Equivalent.inverse_totient_fiber_iff_explicit_density
#print axioms Erdos821Equivalent.inverse_totient_iff_infinitely_many_nat_scales
