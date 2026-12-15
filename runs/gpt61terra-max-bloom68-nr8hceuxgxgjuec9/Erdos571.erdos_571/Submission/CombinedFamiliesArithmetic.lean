import Submission.CombinedFamilies
import Submission.Linear

/-!
# Arithmetic coverage of the combined family

The congruence is stated as divisibility of `b-1` or as a `Nat.ModEq`:
this remains correct when `a=1`, where the remainder is `0` rather than
literally `1`.  For `1 < α < 2`, an intrinsic criterion uses the reduced
numerator and denominator of the positive rational gap `2-α`.
-/

open SimpleGraph Filter Asymptotics

namespace E571CombinedFamilies

/-- Rational exponents produced by the two-parameter construction. -/
def InFamily (α : ℚ) : Prop :=
  ∃ a t : ℕ, 1 ≤ a ∧ 1 ≤ t ∧
    α = 2 - (a : ℚ) / ((t*a+1 : ℕ) : ℚ)

/-- Every permitted denominator is strictly larger than the numerator. -/
theorem family_denominator_gt (a t : ℕ) (_ha : 1 ≤ a) (ht : 1 ≤ t) :
    a < t*a + 1 := by
  have hmul : a ≤ t*a := by
    simpa using Nat.mul_le_mul_right a ht
  omega

/-- These fractions are already in lowest terms, including `a = 1`. -/
theorem family_coprime (a t : ℕ) : Nat.Coprime a (t*a+1) := by
  rw [Nat.coprime_mul_right_add_right]
  exact Nat.coprime_one_right a

/-- Every exponent in this family lies strictly between 1 and 2. -/
theorem family_bounds (a t : ℕ) (ha : 1 ≤ a) (ht : 1 ≤ t) :
    1 < (2 : ℚ) - (a : ℚ) / ((t*a+1 : ℕ) : ℚ) ∧
      (2 : ℚ) - (a : ℚ) / ((t*a+1 : ℕ) : ℚ) < 2 := by
  have hab : (a : ℚ) < ((t*a+1 : ℕ) : ℚ) := by
    exact_mod_cast family_denominator_gt a t ha ht
  have ha' : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb : (0 : ℚ) < ((t*a+1 : ℕ) : ℚ) := by linarith
  have hlt : (a : ℚ) / ((t*a+1 : ℕ) : ℚ) < 1 := (div_lt_one₀ hb).2 hab
  have hpos : (0 : ℚ) < (a : ℚ) / ((t*a+1 : ℕ) : ℚ) := div_pos ha' hb
  constructor <;> linarith

/-- An exact characterization of the congruence class, including the
positivity of the quotient `t`. -/
theorem congruence_iff_parameters (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    a ∣ b-1 ↔ ∃ t : ℕ, 1 ≤ t ∧ b = t*a+1 := by
  constructor
  · rintro ⟨t, ht⟩
    have hb : b = t*a+1 := by
      rw [Nat.mul_comm] at ht
      omega
    have htpos : 1 ≤ t := by
      by_contra h
      have ht0 : t = 0 := by omega
      simp [ht0] at hb
      omega
    exact ⟨t, htpos, hb⟩
  · rintro ⟨t, _, rfl⟩
    simp only [Nat.add_sub_cancel]
    exact dvd_mul_left a t

/-- Standard modular-congruence notation, valid even for modulus one. -/
theorem congruence_iff_modEq (a b : ℕ) (hb : 1 ≤ b) :
    (a ∣ b-1) ↔ Nat.ModEq a b 1 := by
  constructor
  · intro h
    exact ((Nat.modEq_iff_dvd' hb).2 h).symm
  · intro h
    exact (Nat.modEq_iff_dvd' hb).1 h.symm

/-- The displayed parameter family exhausts exactly all fractions
`a/b` with `0 < a < b` and `b ≡ 1 (mod a)`. -/
theorem family_iff_modular_parameters (α : ℚ) :
    InFamily α ↔
      ∃ a b : ℕ, 0 < a ∧ a < b ∧ a ∣ b-1 ∧
        α = 2 - (a : ℚ) / (b : ℚ) := by
  constructor
  · rintro ⟨a, t, ha, ht, hα⟩
    refine ⟨a, t*a+1, by omega, family_denominator_gt a t ha ht, ?_, hα⟩
    simp only [Nat.add_sub_cancel]
    exact dvd_mul_left a t
  · rintro ⟨a, b, ha, hab, hcong, hα⟩
    obtain ⟨t, ht, hb⟩ := (congruence_iff_parameters a b ha hab).1 hcong
    refine ⟨a, t, by omega, ht, ?_⟩
    simpa only [hb] using hα

/-- Every rational in the modular-parameter class has the exact
single-bipartite-graph existential clause from the specification. -/
theorem realize_modular_parameters (α : ℚ)
    (h : ∃ a b : ℕ, 0 < a ∧ a < b ∧ a ∣ b-1 ∧
      α = 2 - (a : ℚ) / (b : ℚ)) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  obtain ⟨a, t, ha, ht, rfl⟩ := (family_iff_modular_parameters α).2 h
  exact family a t ha ht

/-- Direct form of the maximal congruence-class result, using the standard
natural modular relation.  It is valid also when `a=1`. -/
theorem realize_mod_one (a b : ℕ) (ha : 1 ≤ a) (hab : a < b)
    (hmod : Nat.ModEq a b 1) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (((2 : ℚ) - (a : ℚ)/(b : ℚ) : ℚ) : ℝ)) := by
  apply realize_modular_parameters
  refine ⟨a, b, by omega, hab, ?_, rfl⟩
  exact (congruence_iff_modEq a b (by omega)).2 hmod

/-- All previously known reciprocal-theta exponents occur with `t=1`. -/
theorem contains_reciprocal_theta (k : ℕ) (hk : 2 ≤ k) :
    InFamily (1 + 1/(k : ℚ)) := by
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hsub : ((k-1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  refine ⟨k-1, 1, by omega, by omega, ?_⟩
  simp only [Nat.one_mul, Nat.sub_add_cancel (show 1 ≤ k by omega), hsub]
  field_simp
  ring

/-- All previously known complete-bipartite exponents occur with `a=1`. -/
theorem contains_complete_bipartite (k : ℕ) (hk : 2 ≤ k) :
    InFamily (2 - 1/(k : ℚ)) := by
  refine ⟨1, k-1, by decide, by omega, ?_⟩
  simp only [Nat.mul_one, Nat.sub_add_cancel (show 1 ≤ k by omega), Nat.cast_one]

/-- An intrinsic test using the reduced fraction of `2-α`. -/
def GapCongruent (α : ℚ) : Prop :=
  (2-α).num.natAbs ∣ (2-α).den - 1

/-- The numerator and denominator of a positive-denominator coprime natural
fraction are exactly the supplied naturals. -/
theorem reduced_fraction_num_den (a b : ℕ) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).num.natAbs = a ∧
      ((a : ℚ) / (b : ℚ)).den = b := by
  have hbz : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hc : Nat.Coprime (a : ℤ).natAbs (b : ℤ).natAbs := by simpa using hcop
  have hn : ((a : ℚ) / (b : ℚ)).num = (a : ℤ) := by
    simpa using (Rat.num_div_eq_of_coprime hbz hc)
  have hd : (((a : ℚ) / (b : ℚ)).den : ℤ) = (b : ℤ) := by
    simpa using (Rat.den_div_eq_of_coprime hbz hc)
  constructor
  · simpa using congrArg Int.natAbs hn
  · exact_mod_cast hd

/-- On the open interval `(1,2)`, the family admits an exact intrinsic
characterization: the reduced numerator of the gap `2-α` divides one
less than its reduced denominator.  Thus no exponent in this congruence
class is missed, and no other exponent is silently claimed by this family. -/
theorem family_iff_gap_congruence (α : ℚ) (hlo : 1 < α) (hhi : α < 2) :
    InFamily α ↔ GapCongruent α := by
  constructor
  · rintro ⟨a, t, ha, ht, hα⟩
    have hg : 2-α = (a : ℚ) / ((t*a+1 : ℕ) : ℚ) := by
      rw [hα]
      ring
    have hb : 0 < t*a+1 := by omega
    have hn := reduced_fraction_num_den a (t*a+1) hb (family_coprime a t)
    unfold GapCongruent
    rw [hg, hn.1, hn.2, Nat.add_sub_cancel]
    exact dvd_mul_left a t
  · intro h
    let δ : ℚ := 2 - α
    let a : ℕ := δ.num.natAbs
    let b : ℕ := δ.den
    have hδpos : 0 < δ := by dsimp [δ]; linarith
    have hδlt : δ < 1 := by dsimp [δ]; linarith
    have hnumpos : 0 < δ.num := Rat.num_pos.mpr hδpos
    have ha : 0 < a := by
      dsimp [a]
      exact Int.natAbs_pos.mpr (ne_of_gt hnumpos)
    have hnat : (a : ℤ) = δ.num := by
      dsimp [a]
      exact Int.natAbs_of_nonneg hnumpos.le
    have hnum : (a : ℚ) = (δ.num : ℚ) := by exact_mod_cast hnat
    have hg : (a : ℚ) / (b : ℚ) = δ := by
      rw [hnum]
      exact Rat.num_div_den δ
    have hb : (0 : ℚ) < (b : ℚ) := by exact_mod_cast δ.den_pos
    have habQ : (a : ℚ) < (b : ℚ) := by
      apply (div_lt_one₀ hb).mp
      rw [hg]
      exact hδlt
    have hab : a < b := by exact_mod_cast habQ
    have hdiv : a ∣ b-1 := by exact h
    obtain ⟨t, ht, hbt⟩ := (congruence_iff_parameters a b ha hab).1 hdiv
    refine ⟨a, t, by omega, ht, ?_⟩
    rw [← hbt, hg]
    dsimp [δ]
    ring

/-- Intrinsic reduced-fraction coverage in the precise Spec form. -/
theorem realize_gap_congruence (α : ℚ) (hlo : 1 < α) (hhi : α < 2)
    (hcong : GapCongruent α) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  obtain ⟨a, t, ha, ht, rfl⟩ := (family_iff_gap_congruence α hlo hhi).2 hcong
  exact family a t ha ht

/-- Merge the entire modular class with the independently known linear
endpoint, without asserting the still-open cases outside this union. -/
theorem realize_with_linear_endpoint (α : ℚ)
    (h : α = 1 ∨ (1 < α ∧ α < 2 ∧ GapCongruent α)) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  rcases h with rfl | ⟨hlo, hhi, hcong⟩
  · exact LinearWitness.endpoint
  · exact realize_gap_congruence α hlo hhi hcong

/-- The natural parameters are uniquely determined by a family exponent
once the numerator is positive.  In particular, there are no hidden
representations that enlarge the congruence class. -/
theorem family_parameters_unique (a t a' t' : ℕ) (ha : 0 < a)
    (heq : (2 : ℚ) - (a : ℚ) / ((t*a+1 : ℕ) : ℚ) =
      (2 : ℚ) - (a' : ℚ) / ((t'*a'+1 : ℕ) : ℚ)) :
    a = a' ∧ t = t' := by
  have hg : (a : ℚ) / ((t*a+1 : ℕ) : ℚ) =
      (a' : ℚ) / ((t'*a'+1 : ℕ) : ℚ) := by linarith
  have h1 := reduced_fraction_num_den a (t*a+1) (by omega) (family_coprime a t)
  have h2 := reduced_fraction_num_den a' (t'*a'+1) (by omega) (family_coprime a' t')
  have haeq : a = a' := by
    calc
      a = ((a : ℚ) / ((t*a+1 : ℕ) : ℚ)).num.natAbs := h1.1.symm
      _ = ((a' : ℚ) / ((t'*a'+1 : ℕ) : ℚ)).num.natAbs := by rw [hg]
      _ = a' := h2.1
  have hbeq : t*a+1 = t'*a'+1 := by
    calc
      t*a+1 = ((a : ℚ) / ((t*a+1 : ℕ) : ℚ)).den := h1.2.symm
      _ = ((a' : ℚ) / ((t'*a'+1 : ℕ) : ℚ)).den := by rw [hg]
      _ = t'*a'+1 := h2.2
  subst a'
  have hmul : t*a = t'*a := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right ha hmul⟩

/-- On the entire range of the specification, the endpoint together with
the two-parameter family is exactly the intrinsic gap-congruence class. -/
theorem family_or_endpoint_iff_gap_congruence (α : ℚ)
    (hlo : 1 ≤ α) (hhi : α < 2) :
    (α = 1 ∨ InFamily α) ↔ GapCongruent α := by
  constructor
  · rintro (rfl | hf)
    · norm_num [GapCongruent]
    · have hlo' : 1 < α := by
        obtain ⟨a, t, ha, ht, hα⟩ := hf
        rw [hα]
        exact (family_bounds a t ha ht).1
      exact (family_iff_gap_congruence α hlo' hhi).1 hf
  · intro h
    by_cases heq : α = 1
    · exact Or.inl heq
    · exact Or.inr ((family_iff_gap_congruence α (lt_of_le_of_ne hlo (Ne.symm heq)) hhi).2 h)

/-- The combined realization theorem, with the same ambient interval and
existential conclusion as Spec and just the explicit congruence hypothesis. -/
theorem realize_gap_congruence_on_spec_range (α : ℚ) (hlo : 1 ≤ α) (hhi : α < 2)
    (hcong : GapCongruent α) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  rcases (family_or_endpoint_iff_gap_congruence α hlo hhi).2 hcong with heq | hf
  · subst α
    exact LinearWitness.endpoint
  · obtain ⟨a, t, ha, ht, rfl⟩ := hf
    exact family a t ha ht

/-- `7/5` illustrates a genuine gap in this *parameterized construction*:
its reduced gap is `3/5`, whose denominator is not `1 mod 3`.  This does
not assert that no different graph could realize the exponent. -/
theorem seven_fifths_not_in_family : ¬ InFamily ((7 : ℚ) / 5) := by
  intro hf
  have h := (family_iff_gap_congruence ((7 : ℚ)/5) (by norm_num) (by norm_num)).1 hf
  norm_num [GapCongruent] at h

end E571CombinedFamilies
