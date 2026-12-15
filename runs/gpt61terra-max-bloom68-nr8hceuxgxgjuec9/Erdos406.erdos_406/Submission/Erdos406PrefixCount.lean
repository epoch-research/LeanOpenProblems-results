import Submission.Erdos406Partial
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
The exact all-depth modular sieve for Erdős 406: among the `3^k` exponent
classes modulo `3^k`, exactly `2^k` have all of their first `k+1` ternary
digits in `{0,1}`.  This is a partial result, not an unbounded finiteness proof.
-/

namespace Erdos406PrefixCount

open Erdos406Partial


instance cantorDecidable (n : ℕ) : Decidable (Cantor n) := by
  unfold Cantor
  infer_instance

/-- The digit condition separates into the units digit and the remaining word. -/
lemma cantor_iff_head_tail (n : ℕ) : Cantor n ↔ n % 3 ≤ 1 ∧ Cantor (n / 3) := by
  constructor
  · intro h
    exact ⟨cantor_mod n h, cantor_div n h⟩
  · rintro ⟨hmod, htail⟩
    by_cases hn : n = 0
    · simp [hn, Cantor]
    · intro d hd
      rw [Nat.digits_eq_cons_digits_div (by decide) hn] at hd
      simp only [List.mem_cons] at hd
      rcases hd with hd | hd
      · subst d
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · exact htail hd

/-- Ternary `{0,1}` integers in the first block of size `3^k`. -/
abbrev Good (k : ℕ) := {n : Fin (3 ^ k) // Cantor n.val}

/-- Peeling the units digit gives an exact bijection with one binary digit
    and the remaining ternary word. -/
noncomputable def goodSuccEquiv (k : ℕ) : Good (k + 1) ≃ Fin 2 × Good k where
  toFun n := by
    have hmod : n.val.val % 3 < 2 := by
      have := cantor_mod n.val.val n.property
      omega
    have hdiv : n.val.val / 3 < 3 ^ k := by
      have hn : n.val.val < 3 ^ k * 3 := by
        simpa only [pow_succ] using n.val.isLt
      omega
    exact (⟨n.val.val % 3, hmod⟩, ⟨⟨n.val.val / 3, hdiv⟩, cantor_div _ n.property⟩)
  invFun pair := by
    have ha := pair.1.isLt
    have hq := pair.2.val.isLt
    have hlt : pair.1.val + 3 * pair.2.val.val < 3 ^ (k + 1) := by
      rw [pow_succ]
      omega
    refine ⟨⟨pair.1.val + 3 * pair.2.val.val, hlt⟩, ?_⟩
    change Cantor (pair.1.val + 3 * pair.2.val.val)
    apply (cantor_iff_head_tail _).mpr
    constructor
    · omega
    · have hdiv : (pair.1.val + 3 * pair.2.val.val) / 3 = pair.2.val.val := by omega
      rw [hdiv]
      exact pair.2.property
  left_inv n := by
    apply Subtype.ext
    apply Fin.ext
    simp only
    omega
  right_inv pair := by
    apply Prod.ext
    · apply Fin.ext
      have ha := pair.1.isLt
      simp only
      omega
    · apply Subtype.ext
      apply Fin.ext
      have ha := pair.1.isLt
      simp only
      omega

/-- Exactly `2^k` of the integers below `3^k` have no ternary 2. -/
theorem count_good (k : ℕ) : Fintype.card (Good k) = 2 ^ k := by
  classical
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Fintype.card_congr (goodSuccEquiv k), Fintype.card_prod, Fintype.card_fin, ih, pow_succ]
    ring

/-- The class of four in the unit group modulo `3^(k+1)`. -/
def fourUnit (k : ℕ) : (ZMod (3 ^ (k + 1)))ˣ :=
  ZMod.unitOfCoprime 4 ((by decide : Nat.Coprime 4 3).pow_right (k + 1))

/-- Four has exact order `3^k` modulo `3^(k+1)`. -/
theorem order_fourUnit (k : ℕ) : orderOf (fourUnit k) = 3 ^ k := by
  rw [← orderOf_injective (Units.coeHom _) Units.val_injective]
  change orderOf (4 : ZMod (3 ^ (k + 1))) = 3 ^ k
  convert ZMod.orderOf_one_add_prime Nat.prime_three (by decide) k using 1
  all_goals norm_num

/-- Exponent-to-residue map after removing the fixed units digit 1. -/
def fourHigh (k : ℕ) (e : Fin (3 ^ k)) : Fin (3 ^ k) := by
  let r := 4 ^ e.val % 3 ^ (k + 1)
  have hr : r < 3 ^ (k + 1) := Nat.mod_lt _ (pow_pos (by decide) _)
  have hd : r / 3 < 3 ^ k := by
    rw [pow_succ] at hr
    omega
  exact ⟨r / 3, hd⟩

lemma four_pow_mod_three (e : ℕ) : 4 ^ e % 3 = 1 := by
  have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  simpa [Nat.ModEq] using h.pow e

lemma four_residue_units (k e : ℕ) : (4 ^ e % 3 ^ (k + 1)) % 3 = 1 := by
  have hdiv : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
  rw [Nat.mod_mod_of_dvd _ hdiv, four_pow_mod_three]

/-- Exact lift of the generator; this is the arithmetic used by the independent
sparse prefix-tree search. -/
theorem four_power_lift_unit (k : ℕ) :
    4 ^ (3 ^ k) % 3 ^ (k + 2) = 1 + 3 ^ (k + 1) := by
  cases k with
  | zero => norm_num
  | succ k =>
    obtain ⟨t, ht⟩ := power_three_form k
    have hp : 3 ^ (k + 3) = 3 ^ (k + 2) * 3 := by
      rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]
    have hsmall : 1 + 3 ^ (k + 2) < 3 ^ (k + 3) := by
      rw [hp]
      have hpos : 0 < 3 ^ (k + 2) := pow_pos (by decide) _
      omega
    have heq : 4 ^ (3 ^ (k + 1)) =
        (1 + 3 ^ (k + 2)) + 3 ^ (k + 3) * (2 + 3 * t) := by
      rw [ht, hp]
      ring
    change 4 ^ (3 ^ (k + 1)) % 3 ^ (k + 3) = 1 + 3 ^ (k + 2)
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]


/-- Lifting an exponent by one period increments the next base-3 digit by one. -/
theorem four_power_lift_step (k e : ℕ) :
    4 ^ (e + 3 ^ k) % 3 ^ (k + 2) =
      (4 ^ e % 3 ^ (k + 2) + 3 ^ (k + 1)) % 3 ^ (k + 2) := by
  let A := 4 ^ e % 3 ^ (k + 2)
  have hAmod : A % 3 = 1 := by
    dsimp only [A]
    simpa only [show k + 1 + 1 = k + 2 by omega] using four_residue_units (k + 1) e
  have hA : A = 1 + 3 * (A / 3) := by
    have h := Nat.mod_add_div A 3
    omega
  have hM : 3 ^ (k + 2) = 3 ^ (k + 1) * 3 := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
  have hiden : A * (1 + 3 ^ (k + 1)) =
      (A + 3 ^ (k + 1)) + 3 ^ (k + 2) * (A / 3) := by
    calc
      _ = A + 3 ^ (k + 1) * (1 + 3 * (A / 3)) := by rw [← hA]; ring
      _ = _ := by rw [hM]; ring
  rw [pow_add, Nat.mul_mod, four_power_lift_unit]
  change (A * (1 + 3 ^ (k + 1))) % 3 ^ (k + 2) = _
  rw [hiden, Nat.add_mul_mod_self_left]

/-- Any of the three (indeed any number of) exponent lifts rotates the next digit. -/
theorem four_power_lift (k e t : ℕ) :
    4 ^ (e + t * 3 ^ k) % 3 ^ (k + 2) =
      (4 ^ e % 3 ^ (k + 2) + t * 3 ^ (k + 1)) % 3 ^ (k + 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show e + (t + 1) * 3 ^ k = (e + t * 3 ^ k) + 3 ^ k by ring,
      four_power_lift_step, ih, Nat.mod_add_mod]
    congr 1
    ring

/-- The lifted exponents advance the next ternary digit by `t` modulo 3. -/
theorem four_next_digit_lift (k e t : ℕ) :
    (4 ^ (e + t * 3 ^ k) / 3 ^ (k + 1)) % 3 =
      ((4 ^ e / 3 ^ (k + 1)) % 3 + t) % 3 := by
  have hM : 3 ^ (k + 2) = 3 ^ (k + 1) * 3 := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
  have hp : 0 < 3 ^ (k + 1) := pow_pos (by decide) _
  have hq := congrArg (fun n : ℕ => n / 3 ^ (k + 1)) (four_power_lift k e t)
  simp only [hM, Nat.mod_mul_right_div_self, Nat.add_mul_div_right _ _ hp] at hq
  exact hq

/-- Exactly two of the three lifts of any exponent avoid a 2 at the next digit. -/
theorem exactly_two_good_lifts (k e : ℕ) :
    (Finset.univ.filter (fun t : Fin 3 =>
      (4 ^ (e + t.val * 3 ^ k) / 3 ^ (k + 1)) % 3 ≤ 1)).card = 2 := by
  have hcount (d : ℕ) (hd : d < 3) :
      (Finset.univ.filter (fun t : Fin 3 => (d + t.val) % 3 ≤ 1)).card = 2 := by
    interval_cases d <;> decide
  simpa only [four_next_digit_lift] using
    hcount ((4 ^ e / 3 ^ (k + 1)) % 3) (Nat.mod_lt _ (by decide))

/-- The exponent map is injective on one exact period. -/
lemma fourHigh_injective (k : ℕ) : Function.Injective (fourHigh k) := by
  intro e₁ e₂ heq
  have hquot := congrArg Fin.val heq
  change (4 ^ e₁.val % 3 ^ (k + 1)) / 3 =
    (4 ^ e₂.val % 3 ^ (k + 1)) / 3 at hquot
  have h1 := four_residue_units k e₁.val
  have h2 := four_residue_units k e₂.val


  have hr : 4 ^ e₁.val % 3 ^ (k + 1) = 4 ^ e₂.val % 3 ^ (k + 1) := by omega
  have hu : fourUnit k ^ e₁.val = fourUnit k ^ e₂.val := by
    apply Units.ext
    change (4 : ZMod (3 ^ (k + 1))) ^ e₁.val = (4 : ZMod (3 ^ (k + 1))) ^ e₂.val
    have hcast := (ZMod.natCast_eq_natCast_iff'
      (4 ^ e₁.val) (4 ^ e₂.val) (3 ^ (k + 1))).mpr hr
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hmod := (pow_inj_mod (x := fourUnit k)).mp hu
  rw [order_fourUnit, Nat.mod_eq_of_lt e₁.isLt, Nat.mod_eq_of_lt e₂.isLt] at hmod
  exact Fin.ext hmod

/-- Since both sides have `3^k` elements, every ternary unit residue ending
    in 1 occurs exactly once among the `3^k` exponent classes. -/
noncomputable def fourHighEquiv (k : ℕ) : Fin (3 ^ k) ≃ Fin (3 ^ k) :=
  Equiv.ofBijective (fourHigh k)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fourHigh_injective k, rfl⟩)

lemma fourHigh_cantor_iff (k : ℕ) (e : Fin (3 ^ k)) :
    Cantor (4 ^ e.val % 3 ^ (k + 1)) ↔ Cantor (fourHigh k e).val := by
  rw [cantor_iff_head_tail]
  have hu := four_residue_units k e.val
  simp [hu, fourHigh]

/-- Exponent classes passing the first `k+1` digit tests. -/
abbrev Passing (k : ℕ) :=
  {e : Fin (3 ^ k) // Cantor (4 ^ e.val % 3 ^ (k + 1))}

/-- Exact number of surviving classes in the modular prefix sieve. -/
theorem count_passing (k : ℕ) : Fintype.card (Passing k) = 2 ^ k := by
  classical
  let f : Passing k ≃ Good k :=
    (fourHighEquiv k).subtypeEquiv (fun e => fourHigh_cantor_iff k e)
  rw [Fintype.card_congr f, count_good]

/-- Every lower ternary prefix of a Cantor integer is again a Cantor integer. -/
lemma cantor_mod_pow (n k : ℕ) (h : Cantor n) : Cantor (n % 3 ^ k) := by
  induction k generalizing n with
  | zero =>
    have hz : n % 3 ^ 0 = 0 := by rw [pow_zero]; exact Nat.mod_one n
    rw [hz]
    simp [Cantor]
  | succ k ih =>
    apply (cantor_iff_head_tail _).mpr
    constructor
    · have hdiv : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
      rw [Nat.mod_mod_of_dvd _ hdiv]
      exact cantor_mod n h
    · have hd : (n % 3 ^ (k + 1)) / 3 = (n / 3) % 3 ^ k := by
        rw [pow_succ, Nat.mod_mul_left_div_self]
      rw [hd]
      exact ih _ (cantor_div n h)

/-- The period of the residue `4^m mod 3^(k+1)` is `3^k`. -/
lemma four_pow_period (k m : ℕ) :
    4 ^ m % 3 ^ (k + 1) = 4 ^ (m % 3 ^ k) % 3 ^ (k + 1) := by
  have hpow := pow_mod_orderOf (fourUnit k) m
  rw [order_fourUnit] at hpow
  have hval := congrArg
    (fun unit : (ZMod (3 ^ (k + 1)))ˣ => ((unit : ZMod (3 ^ (k + 1))).val)) hpow
  change ((4 : ZMod (3 ^ (k + 1))) ^ (m % 3 ^ k)).val =
    ((4 : ZMod (3 ^ (k + 1))) ^ m).val at hval
  have hcast (t : ℕ) : (4 : ZMod (3 ^ (k + 1))) ^ t =
      ((4 ^ t : ℕ) : ZMod (3 ^ (k + 1))) := by
    exact (Nat.cast_pow 4 t).symm
  rw [hcast, hcast, ZMod.val_natCast, ZMod.val_natCast] at hval
  exact hval.symm

/-- Every fixed prefix test has arbitrarily large passing exponents; hence a
single finite-depth modular sieve cannot prove the target finiteness theorem. -/
theorem passing_unbounded_at_fixed_depth (k bound : ℕ) :
    ∃ m > bound, Cantor (4 ^ m % 3 ^ (k + 1)) := by
  let m := (bound + 1) * 3 ^ k
  have hone : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have hle : bound + 1 ≤ m := by
    dsimp [m]
    simpa using Nat.mul_le_mul_left (bound + 1) hone
  refine ⟨m, by omega, ?_⟩
  have hmod : m % 3 ^ k = 0 := by
    dsimp [m]
    exact Nat.mul_mod_left _ _
  rw [four_pow_period, hmod, pow_zero]
  have hlarge : 1 < 3 ^ (k + 1) := by
    rw [pow_succ]
    omega
  rw [Nat.mod_eq_of_lt hlarge]
  decide

/-- Candidate exponents below a given bound. -/
abbrev SolutionsBelow (bound : ℕ) :=
  {e : Fin bound // Cantor (4 ^ e.val)}

/-- Every actual solution exponent is encoded by a quotient block and a
surviving residue class. -/
noncomputable def solutionBlockEmbedding (k bound : ℕ) :
    SolutionsBelow bound ↪ Fin (bound / 3 ^ k + 1) × Passing k where
  toFun e := by
    have hp : 0 < 3 ^ k := pow_pos (by decide) _
    have hq : e.val.val / 3 ^ k < bound / 3 ^ k + 1 := by
      have h : e.val.val / 3 ^ k ≤ bound / 3 ^ k :=
        Nat.div_le_div_right (Nat.le_of_lt e.val.isLt)
      omega
    have hr : e.val.val % 3 ^ k < 3 ^ k := Nat.mod_lt _ hp
    have hc := cantor_mod_pow (4 ^ e.val.val) (k + 1) e.property
    rw [four_pow_period k e.val.val] at hc
    exact (⟨e.val.val / 3 ^ k, hq⟩, ⟨⟨e.val.val % 3 ^ k, hr⟩, hc⟩)
  inj' := by
    intro e₁ e₂ heq
    apply Subtype.ext
    apply Fin.ext
    have hq := congrArg (fun p => p.1.val) heq
    have hr := congrArg (fun p => p.2.val.val) heq
    change e₁.val.val / 3 ^ k = e₂.val.val / 3 ^ k at hq
    change e₁.val.val % 3 ^ k = e₂.val.val % 3 ^ k at hr
    calc
      e₁.val.val = e₁.val.val % 3 ^ k + 3 ^ k * (e₁.val.val / 3 ^ k) :=
        (Nat.mod_add_div _ _).symm
      _ = e₂.val.val % 3 ^ k + 3 ^ k * (e₂.val.val / 3 ^ k) := by rw [hq, hr]
      _ = e₂.val.val := Nat.mod_add_div _ _

/-- Uniform quantitative upper bound for all initial intervals. -/
theorem count_solutions_le (k bound : ℕ) :
    Fintype.card (SolutionsBelow bound) ≤ (bound / 3 ^ k + 1) * 2 ^ k := by
  calc
    Fintype.card (SolutionsBelow bound) ≤
        Fintype.card (Fin (bound / 3 ^ k + 1) × Passing k) :=
      Fintype.card_le_of_injective (solutionBlockEmbedding k bound)
        (solutionBlockEmbedding k bound).injective
    _ = (bound / 3 ^ k + 1) * 2 ^ k := by
      rw [Fintype.card_prod, Fintype.card_fin, count_passing]

/-- The relative frequency of solution exponents in `[0, bound)`.
    In particular, density zero remains much weaker than finiteness. -/
noncomputable def solutionProportion (bound : ℕ) : ℝ :=
  Fintype.card (SolutionsBelow bound) / bound

lemma solutionProportion_le (k bound : ℕ) (hbound : 0 < bound) :
    solutionProportion bound ≤ ((2 : ℝ) / 3) ^ k + (2 ^ k : ℕ) / (bound : ℝ) := by
  have hcard := count_solutions_le k bound
  have hcardReal : (Fintype.card (SolutionsBelow bound) : ℝ) ≤
      (((bound / 3 ^ k + 1) * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hcard
  have hboundReal : (0 : ℝ) < bound := by exact_mod_cast hbound
  have hperiodReal : (0 : ℝ) < (3 ^ k : ℕ) := by positivity
  unfold solutionProportion
  calc
    (Fintype.card (SolutionsBelow bound) : ℝ) / bound ≤
        (((bound / 3 ^ k + 1) * 2 ^ k : ℕ) : ℝ) / bound :=
      (div_le_div_iff_of_pos_right hboundReal).2 hcardReal
    _ = (((bound / 3 ^ k : ℕ) : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ) / bound := by
      norm_num
    _ ≤ (((bound : ℝ) / (3 ^ k : ℕ)) + 1) * ((2 ^ k : ℕ) : ℝ) / bound := by
      gcongr
      exact Nat.cast_div_le
    _ = ((2 : ℝ) / 3) ^ k + (2 ^ k : ℕ) / (bound : ℝ) := by
      rw [div_pow]
      push_cast
      field_simp

/-- Solution exponents form a set of natural density zero. -/
theorem tendsto_solutionProportion_zero :
    Filter.Tendsto solutionProportion Filter.atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hhalf : 0 < ε / 2 := half_pos hε
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one
    (𝕜 := ℝ) (r := (2 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hgeo (ε / 2) hhalf
  have hgeoNonnegative : 0 ≤ ((2 : ℝ) / 3) ^ k := by positivity
  have hgeoSmall : ((2 : ℝ) / 3) ^ k < ε / 2 := by
    have h := hk k le_rfl
    simpa [Real.dist_eq, abs_of_nonneg hgeoNonnegative] using h
  let error : ℝ := (2 ^ k : ℕ)
  have herror : Filter.Tendsto (fun n : ℕ => error / n) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat error
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp herror (ε / 2) hhalf
  refine ⟨max N 1, fun bound hbound => ?_⟩
  have hNbound : N ≤ bound := (le_max_left N 1).trans hbound
  have hone : 1 ≤ bound := (le_max_right N 1).trans hbound
  have hpositive : 0 < bound := by omega
  have herrNumNonnegative : 0 ≤ error := by
    dsimp [error]
    positivity
  have herrNonnegative : 0 ≤ error / (bound : ℝ) := by positivity
  have herrSmall : error / (bound : ℝ) < ε / 2 := by
    have h := hN bound hNbound
    simpa [Real.dist_eq, abs_of_nonneg herrNonnegative,
      abs_of_nonneg herrNumNonnegative] using h
  have hnonnegative : 0 ≤ solutionProportion bound := by
    unfold solutionProportion
    positivity
  have hle := solutionProportion_le k bound hpositive
  change solutionProportion bound ≤ ((2 : ℝ) / 3) ^ k + error / bound at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonnegative]
  exact hle.trans_lt (by linarith)

end Erdos406PrefixCount
