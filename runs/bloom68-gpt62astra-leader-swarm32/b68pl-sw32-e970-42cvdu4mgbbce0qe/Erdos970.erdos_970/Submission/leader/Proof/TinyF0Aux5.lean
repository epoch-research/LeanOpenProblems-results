import Submission.Proof.DimCore5

/-!
# Deterministic small-prime sieve on a row

`eventually_tiny` is uniform in the row length, the subset of primes, and all
its phases. Only divisor marginals are reduced to a single progression; the
row need not cover a period of the whole prime set. `log_mass_lower` deduces
the uniform Mertens lower inequality from the zero-phase upper sieve and
Chebyshev’s lower estimate for the number of primes.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.TinyF0Aux5

open Finset Filter Core5 DimCore5
noncomputable section

/-- The surviving slots of a row of length `n`. Phases outside `P` play no role. -/
def avoid (n : ℕ) (P : Finset ℕ) (r : (p : ℕ) → ZMod p) : Finset ℕ :=
  (range n).filter fun j => ∀ p ∈ P, (j : ZMod p) ≠ r p

private def marked (P : Finset ℕ) (r : (p : ℕ) → ZMod p) (j : ℕ) : Finset ℕ :=
  P.filter fun p => (j : ZMod p) = r p

/-- A conjunction of prescribed prime residues is exactly one residue class,
including the empty conjunction modulo 1. -/
lemma one_class (D : Finset ℕ) (hp : ∀ p ∈ D, p.Prime) (r : (p : ℕ) → ZMod p) :
    ∃ a : ℕ, ∀ j : ℕ, (∀ p ∈ D, (j : ZMod p) = r p) ↔ j ≡ a [MOD den D] := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0, by simp [den, Nat.modEq_one]⟩
  | @insert p D hpD ih =>
    have hp' := hp p (mem_insert_self p D)
    have hD : ∀ q ∈ D, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hcop : p.Coprime (den D) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp' (hD q hq)).mpr (ne_of_mem_of_not_mem hq hpD).symm
    obtain ⟨b, hb⟩ := ih hD
    let a := Nat.chineseRemainder hcop (r p).val b
    let : NeZero p := ⟨hp'.ne_zero⟩
    refine ⟨a.val, fun j => ?_⟩
    have he : ((j : ZMod p) = r p) ↔ j ≡ (r p).val [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    rw [forall_mem_insert, hb, he, show den (insert p D) = p * den D from prod_insert hpD]
    exact ⟨fun h => Nat.chineseRemainder_modEq_unique hcop h.1 h.2,
      fun h => ⟨(h.of_mul_right _).trans a.prop.1, (h.of_mul_left _).trans a.prop.2⟩⟩

/-- Counting one progression on `[0,n)` costs at most one endpoint, not a modulus. -/
lemma class_count (n a : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((range n).filter fun j => j ≡ a [MOD d]).card : ℝ) - n / (d : ℝ)| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card n hd]
  have hq : ((n / d : ℕ) : ℝ) ≤ n / (d : ℝ) := Nat.cast_div_le
  have hr : (n : ℝ) / d < (n / d : ℕ) + (1 : ℝ) :=
    (div_lt_iff₀ (by exact_mod_cast hd)).mpr (by
      exact_mod_cast (show n < (n / d + 1) * d by simpa only [Nat.mul_comm d _] using Nat.lt_mul_div_succ n hd))
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

private lemma mark_close (n : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (r : (p : ℕ) → ZMod p) {d : ℕ} (hd : d ∈ (den P).divisors) :
    |mark (range n) (fun _ => 1) (marked P r) d - (n : ℝ) * ∏ p ∈ d.primeFactors, recp p| ≤ 1 := by
  have hdvd := (Nat.mem_divisors.mp hd).1
  have hsf := (den_squarefree P hp).squarefree_of_dvd hdvd
  have hD : d.primeFactors ⊆ P := by
    rw [← show (den P).primeFactors = P from Nat.primeFactors_prod hp]
    exact Nat.primeFactors_mono hdvd (den_pos P hp).ne'
  obtain ⟨a, ha⟩ := one_class d.primeFactors (fun p h => hp p (hD h)) r
  have hclass (j : ℕ) : d ∣ den (marked P r j) ↔ j ≡ a [MOD d] := by
    have hm : ∀ p ∈ marked P r j, p.Prime := fun p h => hp p (mem_filter.mp h).1
    have hh := Nat.prod_primeFactors_dvd_iff (n := d) (den_pos _ hm).ne'
    rw [Nat.prod_primeFactors_of_squarefree hsf, show (den (marked P r j)).primeFactors = _
      from Nat.primeFactors_prod hm] at hh
    have hd' : den d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hsf
    have hj := ha j
    rw [hd'] at hj
    rw [hh, ← hj]
    exact ⟨fun h p hpd => (mem_filter.mp (h hpd)).2, fun h p hpd => mem_filter.mpr ⟨hD hpd, h p hpd⟩⟩
  have hmodel : ∏ p ∈ d.primeFactors, recp p = 1 / (d : ℝ) := calc
    _ = 1 / ((den d.primeFactors : ℕ) : ℝ) := by simp [den, recp, one_div]
    _ = _ := by rw [show den d.primeFactors = d from Nat.prod_primeFactors_of_squarefree hsf]
  simp only [mark, hclass, sum_boole, hmodel, mul_one_div]
  exact class_count n a (Nat.pos_of_mem_divisors hd)

private lemma emptyMass_avoid (n : ℕ) (P : Finset ℕ) (r : (p : ℕ) → ZMod p) :
    emptyMass (range n) (fun _ => 1) (marked P r) = ((avoid n P r).card : ℝ) := by
  have he (j : ℕ) : marked P r j = ∅ ↔ ∀ p ∈ P, (j : ZMod p) ≠ r p :=
    ⟨fun h p hp => filter_eq_empty_iff.mp h hp, fun h => filter_eq_empty_iff.mpr fun {p} hp => h p hp⟩
  simp only [emptyMass, he, one_mul, sum_boole, avoid]

/-- Finite comparison: `s` depends only on `ε`; the endpoint price is just `z^s`. -/
theorem finite_compare {ε : ℝ} (hε : 0 < ε) : ∃ s : ℕ, 0 < s ∧ ∀ z : ℝ, 1 < z →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) → ∀ (n : ℕ) (r : (p : ℕ) → ZMod p),
    |((avoid n P r).card : ℝ) - n * mass P recp| ≤ ε * (n * mass P recp) + z ^ s := by
  obtain ⟨s, hs, h⟩ := universal 1 hε
  refine ⟨s, hs, ?_⟩
  intro z hz P hP n r
  have hp : ∀ p ∈ P, p.Prime := fun p h => (hP p h).1
  obtain ⟨B⟩ := h z hz P hP
  have hg : Density 1 P recp := fun p h => ⟨recp_unit (hp p h), by simp⟩
  have hh := B.compare hp (zero_lt_one.trans hz).le (Nat.cast_nonneg n) zero_le_one
    (range n) (fun _ => 1) (fun _ _ => zero_le_one) (marked P r) (fun _ _ => filter_subset _ _)
    recp hg (fun _ hd _ => mark_close n P hp r hd)
  simpa only [emptyMass_avoid, mul_one] using hh

private lemma telescope (k : ℕ) : mass (Icc 2 (k+1)) recp = 1 / ((k : ℝ) + 1) := by
  induction k with
  | zero => norm_num [mass]
  | succ k ih =>
    unfold mass at ih ⊢
    rw [prod_Icc_succ_top (show 2 ≤ (k+1)+1 by omega), ih]
    simp only [recp, Nat.cast_succ]
    field_simp; ring

/-- A floor-uniform elementary mass bound, sufficient for paying endpoint costs. -/
lemma floor_mass_le (P : Finset ℕ) {z : ℝ} (hp : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) :
    1 / ((⌊z⌋₊ : ℝ) + 1) ≤ mass P recp := by
  rw [← telescope]
  have hs : P ⊆ Icc 2 (⌊z⌋₊ + 1) := fun p h =>
    mem_Icc.mpr ⟨(hp p h).1.two_le, (Nat.le_floor (hp p h).2).trans (Nat.le_succ _)⟩
  apply prod_le_prod_of_subset_of_le_one hs
  · intro p h
    have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp h).1
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ))).mpr (by linarith))
  · intro p _ _
    exact sub_le_self _ (by unfold recp; positivity)

/-- Uniform deterministic tiny-core concentration for every choice of phases.
The exponent is chosen *after* the sieve level, independently of all row data. -/
theorem eventually_tiny {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ᶠ w : ℝ in atTop,
      let z := w ^ α
      1 < z ∧ z < w ∧ ∀ n : ℕ, w ^ c ≤ n → ∀ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) → ∀ r : (p : ℕ) → ZMod p,
        |((avoid n P r).card : ℝ) - n * mass P recp| ≤ ε * n * mass P recp := by
  obtain ⟨s, _, h⟩ := finite_compare (half_pos hε)
  let α := min (1/2 : ℝ) (c / ((s : ℝ) + 2))
  have hα : 0 < α := lt_min (by norm_num) (div_pos hc (by positivity))
  have hα₁ : α < 1 := (min_le_left ..).trans_lt (by norm_num)
  have he : α * ((s : ℝ) + 2) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨α, hα, hα₁, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_rpow_atTop hα).eventually_ge_atTop (4 / ε)]
    with w hw hprice
  let z := w ^ α
  have hw₀ := zero_lt_one.trans hw
  have hz : 1 < z := Real.one_lt_rpow hw hα
  have hz₀ := zero_lt_one.trans hz
  refine ⟨hz, Real.rpow_lt_self_of_one_lt hw hα₁, ?_⟩
  intro n hn P hp r
  have hV : 1 / (2*z) ≤ mass P recp := (one_div_le_one_div_of_le (by positivity)
    (show (⌊z⌋₊ : ℝ) + 1 ≤ 2*z by linarith only [Nat.floor_le hz₀.le, hz])).trans (floor_mass_le P hp)
  have hpow : z ^ (s + 2) ≤ (n : ℝ) := calc
    _ = w ^ (α * ((s : ℝ) + 2)) := by rw [← Real.rpow_mul_natCast hw₀.le]; push_cast; rfl
    _ ≤ w ^ c := Real.rpow_le_rpow_of_exponent_le hw.le he
    _ ≤ _ := hn
  have h₁ : 1 ≤ ε*z/4 := by
    have hh : 4 ≤ z * ε := (div_le_iff₀ hε).mp hprice
    linarith
  have hend : z ^ s ≤ ε / 2 * (n * mass P recp) := calc
    _ ≤ (ε*z/4) * z^s := le_mul_of_one_le_left (pow_nonneg hz₀.le _) h₁
    _ = ε/2 * (z^(s+2) * (1/(2*z))) := by rw [pow_succ, pow_succ]; field_simp [hz₀.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hpow hV (by positivity) (Nat.cast_nonneg n)) (half_pos hε).le
  exact (h z hz P hp n r).trans (by linarith only [hend])


/-- Every prime in `(a,m]` survives the zero-phase sieve by primes at most `a`. -/
private lemma primeCounting_le_avoid (a m : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ a) :
    m.primeCounting ≤ a + 1 + (avoid (m+1) P (fun _ => 0)).card := by
  have hs : m.primesLE ⊆ range (a+1) ∪ avoid (m+1) P (fun _ => 0) := by
    intro j hj
    obtain ⟨hjm, hj'⟩ := Nat.mem_primesLE.mp hj
    by_cases hja : j ≤ a
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le hja))
    · apply mem_union_right
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hjm), fun p hpP he => ?_⟩
      have hdiv := (ZMod.natCast_eq_zero_iff j p).mp he
      have heq := (hj'.dvd_iff_eq (hp p hpP).1.ne_one).mp hdiv
      exact hja (heq ▸ (hp p hpP).2)
  simpa only [Nat.primesLE_card_eq_primeCounting, card_range] using
    (card_le_card hs).trans (card_union_le ..)

/-- At row length `x^(s+3)`, removing the first `x` slots and paying `x^s` endpoints
costs less than half the Chebyshev signal. -/
private lemma eventually_prime_error (s : ℕ) : ∀ᶠ x : ℝ in atTop,
    (x + 2 + x^s) * Real.log (x^(s+3)) + 1 ≤ x^(s+3) * (Real.log 2 / 2) := by
  let t := (s : ℝ) + 3
  have ht : 1 ≤ t := by dsimp [t]; linarith only [Nat.cast_nonneg (α := ℝ) s]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (8*t / Real.log 2)] with x hx hbig
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hs : x + 2 + x^s ≤ 3*x^(s+1) := by
    have h₁ : x ≤ x^(s+1) := by simpa only [pow_one] using pow_le_pow_right₀ hx₁ (show 1 ≤ s+1 by omega)
    have h₂ : x^s ≤ x^(s+1) := pow_le_pow_right₀ hx₁ (Nat.le_succ _)
    linarith only [hx, h₁, h₂]
  have hlog : Real.log (x^(s+3)) ≤ t*x := by
    rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self hx₀.le) (zero_le_one.trans ht)
  have hlarge : 8*t ≤ x * Real.log 2 := (div_le_iff₀ hl).mp hbig
  calc
    _ ≤ (3*x^(s+1))*(t*x) + 1 := add_le_add_left (mul_le_mul hs hlog
      (Real.log_nonneg (one_le_pow₀ hx₁)) (by positivity)) _
    _ = 3*t*x^(s+2) + 1 := by rw [show x^(s+2) = x^(s+1)*x from pow_succ ..]; ring
    _ ≤ 4*t*x^(s+2) := by linarith only [one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ (n:=s+2) hx₁)]
    _ ≤ (x * Real.log 2 / 2) * x^(s+2) := mul_le_mul_of_nonneg_right (by linarith only [hlarge]) (by positivity)
    _ = _ := by rw [show x^(s+3) = x^(s+2)*x from pow_succ ..]; ring

private theorem eventually_nat_log_mass : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℕ in atTop,
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ a) → C / (1 + Real.log a) ≤ mass P recp := by
  obtain ⟨s, _, h⟩ := finite_compare (ε := 1) zero_lt_one
  let t := (s : ℝ) + 3
  have ht : 0 < t := by dsimp [t]; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / (8*t), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_natCast_atTop_atTop.eventually (eventually_prime_error s)]
    with a ha hsmall
  intro P hp
  have ha' : (1 : ℝ) < a := by exact_mod_cast ha
  have hp' : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ a := fun p h => ⟨(hp p h).1, by exact_mod_cast (hp p h).2⟩
  let m := a ^ (s+3)
  have hm : (1 : ℝ) < m := by
    simp only [m, Nat.cast_pow]
    exact one_lt_pow₀ ha' (by omega)
  let V := mass P recp
  have hV : 0 ≤ V := mass_nonneg P recp fun p h => recp_unit (hp p h).1
  have hcmp := (abs_le.mp (h a ha' P hp' (m+1) (fun _ => 0))).2
  simp only [Nat.cast_add, Nat.cast_one, one_mul] at hcmp
  have hcount : (m.primeCounting : ℝ) ≤ (a : ℝ) + 1 + (avoid (m+1) P (fun _ => 0)).card := by
    exact_mod_cast primeCounting_le_avoid a m P hp
  have hpi : (m.primeCounting : ℝ) ≤ 4*m*V + ((a : ℝ) + 1 + (a : ℝ)^s) := by
    change _ - _ * V ≤ _ * V + _ at hcmp
    nlinarith only [hcount, hcmp, mul_le_mul_of_nonneg_right hm.le hV]
  have hlog := Real.log_pos hm
  have hlog' : Real.log ((m : ℝ)+1) ≤ 1 + Real.log m := calc
    _ ≤ Real.log (2*(m : ℝ)) := Real.log_le_log (by positivity) (by linarith only [hm])
    _ = Real.log 2 + Real.log m := Real.log_mul (by norm_num) (zero_lt_one.trans hm).ne'
    _ ≤ _ := add_le_add_left (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) _
  have hbudget : ((a : ℝ) + 2 + (a : ℝ)^s) * Real.log m + 1 ≤ (m : ℝ) * (Real.log 2 / 2) := by
    simpa only [m, Nat.cast_pow] using hsmall
  have hv : Real.log 2 / 2 ≤ 4*V*Real.log m := (mul_le_mul_iff_right₀ (zero_lt_one.trans hm)).mp (by
    linarith only [(div_le_iff₀ hlog).mp (Chebyshev.pi_ge m), mul_le_mul_of_nonneg_right hpi hlog.le,
      hlog', hbudget])
  have he : Real.log m = t*Real.log a := by simp only [m, Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_ofNat, t]
  rw [he] at hv
  apply (div_le_iff₀ (by linarith only [Real.log_nonneg ha'.le] : 0 < 1 + Real.log a)).mpr
  apply (div_le_iff₀ (by positivity : 0 < 8*t)).mpr
  change _ ≤ (V * (1 + Real.log a)) * (8*t)
  nlinarith only [hv, mul_nonneg hV ht.le]

/-- Uniform Mertens lower inequality, with one positive constant for *all* real cutoffs `w ≥ 1`
and all prime subsets up to `w`. This uses only the zero-phase upper sieve and `Chebyshev.pi_ge`. -/
theorem log_mass_lower : ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 1 ≤ w → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ w) → C / (1 + Real.log w) ≤ mass P recp := by
  obtain ⟨C, hC, he⟩ := eventually_nat_log_mass
  obtain ⟨a, ha⟩ := eventually_atTop.mp he
  let b := 1 / ((a : ℝ) + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨min C b, lt_min hC hb, ?_⟩
  intro w hw P hp
  have hlog := Real.log_nonneg hw
  by_cases h : a ≤ ⌊w⌋₊
  · have hf : (1:ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hw
    have hlog' := Real.log_le_log (zero_lt_one.trans_le hf) (Nat.floor_le (zero_le_one.trans hw))
    calc
      _ ≤ C / (1 + Real.log w) := div_le_div_of_nonneg_right (min_le_left ..) (by linarith only [hlog])
      _ ≤ C / (1 + Real.log ⌊w⌋₊) := div_le_div_of_nonneg_left hC.le
        (by linarith only [Real.log_nonneg hf]) (by linarith only [hlog'])
      _ ≤ _ := ha _ h P fun p h => ⟨(hp p h).1, Nat.le_floor (hp p h).2⟩
  · calc
      _ ≤ min C b := div_le_self (le_min hC.le hb.le) (by linarith only [hlog])
      _ ≤ b := min_le_right ..
      _ ≤ 1 / ((⌊w⌋₊ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by
        gcongr; exact (Nat.lt_of_not_ge h).le)
      _ ≤ _ := floor_mass_le P hp

end
end Erdos970.TinyF0Aux5
