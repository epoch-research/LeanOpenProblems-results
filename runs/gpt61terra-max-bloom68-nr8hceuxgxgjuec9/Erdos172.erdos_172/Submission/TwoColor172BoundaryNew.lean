import Submission.TwoColor172New

/-!
# An explicit boundary for the almost-closed cover criterion

We define a two-coloring whose trace on powers of 2 alternates on dyadic
blocks of exponents.  Neither color class, even on a tail, is a finite
union of row-almost multiplicatively closed sets.  This demonstrates that
the hypothesis of the conditional all-sizes theorem is not automatic; it is
not a counterexample to Erdős 172.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace TwoColor172BoundaryNew

open TwoColor172New
open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Color by the parity of the binary logarithm of the 2-adic valuation. -/
def logValColor (n : ℕ) : Fin 2 :=
  ⟨(Nat.log2 (n.factorization 2)) % 2, Nat.mod_lt _ (by omega)⟩

/-- On `2^e`, the coloring is the parity of `log2 e`. -/
theorem logValColor_pow (e : ℕ) :
    (logValColor (2^e)).val = (Nat.log2 e) % 2 := by
  change (Nat.log2 ((2^e).factorization 2)) % 2 = (Nat.log2 e) % 2
  rw [Nat.factorization_pow_self Nat.prime_two]

/-- Adding less than `2^k` to `a*2^k` does not change the leading bit. -/
theorem log2_scaled_add (a b k : ℕ) (ha : 0 < a) (hb : b < 2^k) :
    Nat.log2 (b + a*2^k) = Nat.log2 a + k := by
  have ha0 : a ≠ 0 := by omega
  have hloga := (Nat.log2_eq_iff ha0).1 rfl
  have hlo : 2^(Nat.log2 a) * 2^k ≤ a*2^k :=
    Nat.mul_le_mul_right _ hloga.1
  have hhi : (a+1)*2^k ≤ 2^(Nat.log2 a+1) * 2^k :=
    Nat.mul_le_mul_right _ (by omega : a+1 ≤ 2^(Nat.log2 a+1))
  apply (Nat.log2_eq_iff (by positivity : b+a*2^k ≠ 0)).2
  constructor
  · rw [pow_add]
    omega
  · have he : Nat.log2 a + k + 1 = (Nat.log2 a+1)+k := by omega
    rw [he, pow_add]
    nlinarith

/-- Every positive-step arithmetic progression meets both log2-parity
classes. -/
theorem log2_parity_not_constant_on_progression (a b : ℕ) (ha : 0 < a) :
    ∃ k l : ℕ, (Nat.log2 (b+k*a)) % 2 ≠ (Nat.log2 (b+l*a)) % 2 := by
  let r := b+1
  have hbr : b < 2^r := by
    have h := (Nat.lt_two_pow_self (n := r))
    dsimp [r] at *
    omega
  have hbr' : b < 2^(r+1) := by
    have hpow : 2^r ≤ 2^(r+1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨2^r, 2^(r+1), ?_⟩
  have h1 : Nat.log2 (b+2^r*a) = Nat.log2 a+r := by
    simpa [Nat.mul_comm] using log2_scaled_add a b r ha hbr
  have h2 : Nat.log2 (b+2^(r+1)*a) = Nat.log2 a+(r+1) := by
    simpa [Nat.mul_comm] using log2_scaled_add a b (r+1) ha hbr'
  rw [h1,h2]
  omega

/-- Each color occurs at powers of 2 with arbitrarily large exponents. -/
theorem logValColor_power_trace_infinite (c : Fin 2) (B : ℕ) :
    {e : ℕ | B < e ∧ logValColor (2^e) = c}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro K
  let k : ℕ := 2*(max B K+1)+c.val
  let e : ℕ := 2^k
  have hk : max B K < k := by dsimp [k]; omega
  have hke : k < e := Nat.lt_two_pow_self
  have hlarge : max B K < e := lt_trans hk hke
  have hc : logValColor (2^e) = c := by
    apply Fin.ext
    rw [logValColor_pow]
    dsimp [e]
    rw [Nat.log2_two_pow]
    have hcb := c.isLt
    dsimp [k]
    omega
  exact ⟨e, ⟨by omega, hc⟩, by omega⟩

/-- If an almost-closed set lies in a single color on a tail, it contains
only finitely many powers of 2 with positive exponent. -/
theorem almostClosed_logVal_power_trace_finite (C : Set ℕ)
    (hC : AlmostMulClosed C) (c : Fin 2) (B : ℕ)
    (hcolor : ∀ n, B < n → n ∈ C → logValColor n = c) :
    {e : ℕ | 0 < e ∧ 2^e ∈ C}.Finite := by
  classical
  by_contra hnot
  have hinf : {e : ℕ | 0 < e ∧ 2^e ∈ C}.Infinite := hnot
  obtain ⟨a, ha, ha_pos⟩ := hinf.exists_gt 0
  have hpowa : 2^a ∈ C := ha.2
  obtain ⟨N, hN⟩ := hC (2^a) hpowa (by positivity)
  obtain ⟨b, hb, hb_large⟩ := hinf.exists_gt (max B N)
  have hpowb : max B N < 2^b := lt_trans hb_large Nat.lt_two_pow_self
  have hpowle (k : ℕ) : 2^b ≤ 2^(b+k*a) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right b (k*a))
  have hiter (k : ℕ) : 2^(b+k*a) ∈ C := by
    induction k with
    | zero => simpa using hb.2
    | succ k ih =>
        have hlarge : N < 2^(b+k*a) := lt_of_lt_of_le (by omega) (hpowle k)
        have hprod := hN (2^(b+k*a)) ih hlarge
        have he : b+(k+1)*a = a+(b+k*a) := by
          simp only [Nat.add_mul, Nat.one_mul]
          omega
        rw [he, pow_add]
        exact hprod
  have hconst (k : ℕ) : (Nat.log2 (b+k*a)) % 2 = c.val := by
    have hlarge : B < 2^(b+k*a) := lt_of_lt_of_le (by omega) (hpowle k)
    have hc := congrArg Fin.val (hcolor _ hlarge (hiter k))
    simpa [logValColor_pow] using hc
  obtain ⟨k, l, hdiff⟩ := log2_parity_not_constant_on_progression a b ha_pos
  exact hdiff ((hconst k).trans (hconst l).symm)

/-- This explicit two-coloring lies outside the finite-almost-closed-union
criterion for either color, even when equality is only required on a tail. -/
theorem logValColor_no_finite_tail_cover {ι : Type*} [Finite ι]
    (c : Fin 2) (C : ι → Set ℕ) (B : ℕ) (hC : ∀ i, AlmostMulClosed (C i)) :
    ¬ (∀ n, B < n → (logValColor n = c ↔ ∃ i, n ∈ C i)) := by
  classical
  intro hcover
  let T (i : ι) : Set ℕ := {e | 0 < e ∧ 2^e ∈ C i}
  have hfinite (i : ι) : (T i).Finite := by
    apply almostClosed_logVal_power_trace_finite (C i) (hC i) c B
    intro n hn hni
    exact (hcover n hn).2 ⟨i, hni⟩
  have hU : (⋃ i, T i).Finite := Set.finite_iUnion hfinite
  have hsub : {e : ℕ | B < e ∧ logValColor (2^e) = c} ⊆ ⋃ i, T i := by
    intro e he
    have hbig : B < 2^e := lt_trans he.1 Nat.lt_two_pow_self
    obtain ⟨i, hi⟩ := (hcover (2^e) hbig).1 he.2
    apply Set.mem_iUnion.mpr
    exact ⟨i, by have := he.1; dsimp [T]; exact ⟨by omega, hi⟩⟩
  exact (logValColor_power_trace_infinite c B).not_finite (hU.subset hsub)

private theorem color_odd (n : ℕ) (hodd : ¬ 2 ∣ n) : logValColor n = 0 := by
  apply Fin.ext
  change Nat.log2 (n.factorization 2) % 2 = 0
  rw [Nat.factorization_def _ Nat.prime_two, padicValNat.eq_zero_of_not_dvd hodd]
  decide

private theorem color_two : logValColor 2 = 0 := by
  apply Fin.ext
  change (logValColor (2^1)).val = 0
  rw [logValColor_pow]
  decide

private theorem color_16 : logValColor 16 = 0 := by
  apply Fin.ext
  change (logValColor (2^4)).val = 0
  rw [logValColor_pow]
  decide

private theorem color_32 : logValColor 32 = 0 := by
  apply Fin.ext
  change (logValColor (2^5)).val = 0
  rw [logValColor_pow]
  decide

private theorem color_18 : logValColor 18 = 0 := by
  apply Fin.ext
  change Nat.log2 (Nat.factorization 18 2) % 2 = 0
  rw [Nat.factorization_def _ Nat.prime_two]
  have heq : 18 = 2*9 := by norm_num
  rw [heq, padicValNat.mul (by decide : (2:ℕ) ≠ 0) (by decide : (9:ℕ) ≠ 0),
    padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ (9:ℕ)),
    padicValNat.self (by decide : (1:ℕ) < 2)]
  decide

/-- The boundary coloring is not a counterexample even to the positive
triple case: the explicit generators `1, 2, 16` all work in color 0. -/
theorem logValColor_explicit_positive_triple : PositiveTriple logValColor := by
  refine ⟨{1,2,16}, by decide, ?_, 0, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  · intro T hT hTne
    have hdiag : ∀ U ∈ ({1,2,16} : Finset ℕ).powerset, U.Nonempty →
        logValColor (∑ x ∈ U, x) = 0 ∧ logValColor (∏ x ∈ U, x) = 0 := by
      have h1 := color_odd 1 (by norm_num)
      have h3 := color_odd 3 (by norm_num)
      have h17 := color_odd 17 (by norm_num)
      have h19 := color_odd 19 (by norm_num)
      simp only [Finset.powerset_insert, Finset.forall_mem_union, Finset.forall_mem_image]
      simp [color_two, color_16, color_32, color_18, h1, h3, h17, h19]
    exact hdiag T (Finset.mem_powerset.mpr hT) hTne

/-- In particular it satisfies the exact zero-allowing size-three
specification. -/
theorem logValColor_exact_triple : SpecTriple logValColor :=
  (specTriple_iff_positive_or_zero_pair logValColor).2
    (Or.inl logValColor_explicit_positive_triple)

#print axioms logValColor_exact_triple
#print axioms logValColor_explicit_positive_triple
#print axioms logValColor_no_finite_tail_cover
#print axioms logValColor_pow
#print axioms logValColor_power_trace_infinite
#print axioms almostClosed_logVal_power_trace_finite
#print axioms log2_scaled_add
#print axioms log2_parity_not_constant_on_progression

end TwoColor172BoundaryNew
