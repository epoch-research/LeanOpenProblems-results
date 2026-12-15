import Submission.Investigation138
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Bertrand

/-!
# Finite-field lower bounds for the two-color van der Waerden numbers

This gives a cyclic version of the Berlekamp finite-field construction, and
consequences at arbitrary lengths via Bertrand's postulate. The results are
exponential in the progression length, and do **not** solve Erdős Problem 138.
The proofs do not use either admitted theorem from `Submission.Spec`.
-/

open Module Filter
open scoped IntermediateField Topology

namespace IndependentBerlekamp

/-- The consecutive differences of a geometric orbit span the whole field. -/
theorem geometric_orbit_nonconstant
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    {n : ℕ} (hfin : finrank F E = n) (L : E →ₗ[F] F) (hL : L ≠ 0)
    {α β : E} (hα : α ≠ 0) (hβ : β ≠ 1)
    (hpowers : LinearIndependent F (fun i : Fin n => β ^ (i : ℕ))) :
    ∃ i : Fin n, L (α * β ^ ((i : ℕ) + 1)) ≠ L (α * β ^ (i : ℕ)) := by
  classical
  by_contra hn
  push Not at hn
  let c : E := α * (β - 1)
  have hc : c ≠ 0 := mul_ne_zero hα (sub_ne_zero.mpr hβ)
  let T : E →ₗ[F] F := L.comp ((Algebra.lmul F E) c)
  have hval (i : Fin n) : T (β ^ (i : ℕ)) = 0 := by
    change L (c * β ^ (i : ℕ)) = 0
    have heq : c * β ^ (i : ℕ) = α * β ^ ((i : ℕ) + 1) - α * β ^ (i : ℕ) := by
      simp only [c, pow_succ]
      ring
    rw [heq, map_sub, hn, sub_self]
  have hspan : Submodule.span F (Set.range fun i : Fin n => β ^ (i : ℕ)) = ⊤ :=
    hpowers.span_eq_top_of_card_eq_finrank' (by simp [hfin])
  have hker : LinearMap.ker T = ⊤ := by
    apply top_unique
    rw [← hspan, Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact hval i
  have hT : T = 0 := LinearMap.ker_eq_top.mp hker
  apply hL
  ext x
  have hh := LinearMap.congr_fun hT (c⁻¹ * x)
  simpa [T, mul_assoc, hc] using hh

/-- Every element outside the prime-degree base field has independent initial powers. -/
theorem prime_dimension_power_independent
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    {n : ℕ} (hfin : finrank F E = n) (hprime : n.Prime) {β : E}
    (hβ : β ∉ (⊥ : IntermediateField F E)) :
    LinearIndependent F (fun i : Fin n => β ^ (i : ℕ)) := by
  rw [← hfin] at hprime ⊢
  have : IsSimpleOrder (IntermediateField F E) :=
    IntermediateField.isSimpleOrder_of_finrank_prime F E hprime
  have htop : F⟮β⟯ = ⊤ := by
    rcases eq_bot_or_eq_top F⟮β⟯ with hbot | htop
    · have hm := IntermediateField.mem_adjoin_simple_self F β
      rw [hbot] at hm
      exact False.elim (hβ hm)
    · exact htop
  have hdeg : (minpoly F β).natDegree = finrank F E :=
    (Field.primitive_element_iff_minpoly_natDegree_eq F β).mp htop
  rw [← hdeg]
  exact linearIndependent_pow β

/-- Obstruction to increasing the ground-field size: a nonzero kernel vector stays
    monochromatic along every orbit whose ratio belongs to the base field. -/
theorem base_scalar_orbit_zero
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (hdim : 2 ≤ finrank F E) (L : E →ₗ[F] F) (b : F) :
    ∃ α : E, α ≠ 0 ∧ ∀ i : ℕ, L (α * (algebraMap F E b) ^ i) = 0 := by
  have hr : finrank F F < finrank F E := by simp; omega
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hr
  obtain ⟨α, hα⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hker)
  have hα0 : (α : E) ≠ 0 := by
    intro hz
    apply hα
    exact Subtype.ext hz
  have hL : L α = 0 := α.property
  refine ⟨α, hα0, fun i => ?_⟩
  calc
    L ((α : E) * (algebraMap F E b) ^ i) = L ((b ^ i) • (α : E)) := by
      rw [Algebra.smul_def, map_pow, mul_comm]
    _ = (b ^ i) • L α := L.map_smul _ _
    _ = 0 := by rw [hL, smul_zero]

/-- The only two elements in the embedded base field F₂ are 0 and 1. -/
theorem not_mem_f2 {E : Type*} [Field E] [Algebra (ZMod 2) E] {β : E}
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) : β ∉ (⊥ : IntermediateField (ZMod 2) E) := by
  rw [IntermediateField.mem_bot]
  rintro ⟨b, hb⟩
  fin_cases b
  · change (algebraMap (ZMod 2) E) 0 = β at hb
    apply hβ0
    simpa using hb.symm
  · change (algebraMap (ZMod 2) E) 1 = β at hb
    apply hβ1
    simpa using hb.symm

/-- Finite-field cyclic template used in the constructive Berlekamp bound. -/
theorem finite_field_template (p : ℕ) (hp : p.Prime) :
    ∃ χ : ℕ → Fin 2, Function.Periodic χ (2 ^ p - 1) ∧
      ∀ a d : ℕ, 0 < d → d < 2 ^ p - 1 →
        ∃ i : ℕ, i < p + 1 ∧ χ (a + i * d) ≠ χ a := by
  classical
  let E := GaloisField 2 p
  have hp0 : p ≠ 0 := hp.ne_zero
  have hfin : Module.finrank (ZMod 2) E = p := GaloisField.finrank 2 hp0
  obtain ⟨L, hL1⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) (one_ne_zero : (1 : E) ≠ 0)
  have hL : L ≠ 0 := by
    intro heq
    apply hL1
    simp [heq]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have horder : orderOf g = 2 ^ p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, GaloisField.card 2 p hp0]
  let χ : ℕ → Fin 2 := fun n => L ((g : E) ^ n)
  have hq : (g : E) ^ (2 ^ p - 1) = 1 := by
    have hh := pow_orderOf_eq_one g
    rw [horder] at hh
    simpa using congrArg (fun u : Eˣ => (u : E)) hh
  refine ⟨χ, ?_, ?_⟩
  · intro a
    dsimp [χ]
    rw [pow_add, hq, mul_one]
  intro a d hd hdq
  let α : E := (g : E) ^ a
  let β : E := (g : E) ^ d
  have hα : α ≠ 0 := pow_ne_zero _ g.ne_zero
  have hβ0 : β ≠ 0 := pow_ne_zero _ g.ne_zero
  have hgu : g ^ d ≠ 1 := pow_ne_one_of_lt_orderOf hd.ne' (by rw [horder]; exact hdq)
  have hβ1 : β ≠ 1 := by
    intro heq
    apply hgu
    apply Units.ext
    simpa [β] using heq
  have hβbase := not_mem_f2 hβ0 hβ1
  have hpow : LinearIndependent (ZMod 2) (fun i : Fin p => β ^ (i : ℕ)) := by
    exact prime_dimension_power_independent hfin hp hβbase
  obtain ⟨i, hi⟩ := geometric_orbit_nonconstant hfin L hL hα hβ1 hpow
  by_contra hh
  push Not at hh
  apply hi
  have h0 := hh i.val (by omega)
  have h1 := hh (i.val + 1) (by omega)
  have hg0 : χ (a + i.val * d) = L (α * β ^ i.val) := by
    dsimp [χ, α, β]
    rw [pow_add, ← pow_mul, Nat.mul_comm]
  have hg1 : χ (a + (i.val + 1) * d) = L (α * β ^ (i.val + 1)) := by
    dsimp [χ, α, β]
    rw [pow_add, ← pow_mul, Nat.mul_comm]
  rw [hg0] at h0
  rw [hg1] at h1
  exact h1.trans h0.symm

/-- A concrete, proven exponential lower bound at prime lengths. -/
theorem berlekamp_prime_bound {p : ℕ} (hp : p.Prime) :
    p * (2 ^ p - 1) < Erdos138.W (p + 1) := by
  obtain ⟨χ, _, hχ⟩ := finite_field_template p hp
  have hk : 2 ≤ p + 1 := by have h := hp.two_le; omega
  have h := Erdos138Investigation.template_bound (q := 2 ^ p - 1) hk χ hχ
  simpa using h

/-- On prime lengths the cyclic construction gives at least `2 ^ p` points. -/
theorem prime_power_bound {p : ℕ} (hp : p.Prime) :
    (2 : ℕ) ^ p < Erdos138.W (p + 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hx : (2 : ℕ) ≤ 2 ^ p := by
    have h := Nat.pow_le_pow_right (n := 2) (by norm_num) hp2
    norm_num at h ⊢
    omega
  have hm : (2 : ℕ) ^ p ≤ 2 * (2 ^ p - 1) := by omega
  have hp_mul : 2 * ((2 : ℕ) ^ p - 1) ≤ p * (2 ^ p - 1) :=
    Nat.mul_le_mul_right _ hp2
  exact hm.trans_lt (hp_mul.trans_lt (berlekamp_prime_bound hp))

/-- Retaining the linear factor from the prime construction at every length. -/
theorem all_length_berlekamp_bound {k : ℕ} (hk : 3 ≤ k) :
    (((k - 1) / 2) + 1) * (2 ^ (((k - 1) / 2) + 1) - 1) < Erdos138.W k := by
  let n : ℕ := (k - 1) / 2
  have hn : n ≠ 0 := by dsimp [n]; omega
  obtain ⟨p, hp, hnp, hupper⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  have hp_plus : p + 1 ≤ k := by dsimp [n] at hupper; omega
  have hn1 : n + 1 ≤ p := by omega
  have hpow : (2 : ℕ) ^ (n + 1) ≤ 2 ^ p :=
    Nat.pow_le_pow_right (by norm_num) hn1
  have hsub : (2 : ℕ) ^ (n + 1) - 1 ≤ 2 ^ p - 1 := Nat.sub_le_sub_right hpow 1
  have hprod : (n + 1) * (2 ^ (n + 1) - 1) ≤ p * (2 ^ p - 1) := Nat.mul_le_mul hn1 hsub
  exact hprod.trans_lt ((berlekamp_prime_bound hp).trans_le (Erdos138Investigation.W_mono hp_plus))

example : 21 < Erdos138.W 4 := by
  simpa using (berlekamp_prime_bound (p := 3) (by norm_num))

/-- An all-length exponential lower bound, using Bertrand's postulate. -/
theorem exponential_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    2 ^ ((k - 1) / 2) < Erdos138.W k := by
  let n : ℕ := (k - 1) / 2
  have hn : n ≠ 0 := by dsimp [n]; omega
  obtain ⟨p, hp, hnp, hupper⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  have hp_plus : p + 1 ≤ k := by dsimp [n] at hupper; omega
  have hpow : (2 : ℕ) ^ n < 2 ^ p :=
    Nat.pow_lt_pow_right (by norm_num) hnp
  have hle : (2 : ℕ) ^ n ≤ 2 ^ p - 1 := by omega
  have hmult : (2 : ℕ) ^ p - 1 ≤ p * (2 ^ p - 1) := by
    have h := Nat.mul_le_mul_right (2 ^ p - 1) hp.one_le
    simpa using h
  exact hle.trans_lt (hmult.trans_lt ((berlekamp_prime_bound hp).trans_le
    (Erdos138Investigation.W_mono hp_plus)))

/-- To prove Erdős 138 it is necessary and sufficient to dominate every fixed
    exponential base along *all sufficiently large prime lengths*. Bertrand's
    postulate then bridges the gaps between primes. -/
theorem root_iff_prime_family :
    Tendsto (fun k : ℕ => (Erdos138.W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∀ A : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime → A ^ p ≤ Erdos138.W (p + 1) := by
  rw [Erdos138Investigation.root_iff_eventual_powers]
  constructor
  · intro h A
    have shifted : ∀ᶠ p : ℕ in atTop, (A + 1) ^ (p + 1) ≤ Erdos138.W (p + 1) :=
      (tendsto_add_atTop_nat 1).eventually (h (A + 1))
    filter_upwards [shifted] with p hp hprime
    calc
      A ^ p ≤ (A + 1) ^ p := Nat.pow_le_pow_left (Nat.le_succ A) p
      _ ≤ (A + 1) ^ (p + 1) := Nat.pow_le_pow_right (Nat.zero_lt_succ A) (by omega)
      _ ≤ Erdos138.W (p + 1) := hp
  · intro h A
    obtain ⟨p0, hp0⟩ := Filter.eventually_atTop.mp (h ((A + 1) ^ 2))
    apply Filter.eventually_atTop.mpr
    refine ⟨2 * p0 + 3, ?_⟩
    intro k hk
    let n : ℕ := (k - 1) / 2
    have hn : n ≠ 0 := by dsimp [n]; omega
    obtain ⟨p, hprime, hnp, hupper⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
    have hp0le : p0 ≤ p := by dsimp [n] at hnp; omega
    have hp_plus : p + 1 ≤ k := by dsimp [n] at hupper; omega
    have hk2p : k ≤ 2 * p := by dsimp [n] at hnp; omega
    have hbound := hp0 p hp0le hprime
    calc
      A ^ k ≤ (A + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ A) k
      _ ≤ (A + 1) ^ (2 * p) := Nat.pow_le_pow_right (Nat.zero_lt_succ A) hk2p
      _ = ((A + 1) ^ 2) ^ p := pow_mul _ _ _
      _ ≤ Erdos138.W (p + 1) := hbound
      _ ≤ Erdos138.W k := Erdos138Investigation.W_mono hp_plus

/-- An exact constructive target on prime lengths, requiring no limit notation
    for the coloring problem itself. -/
theorem root_iff_prime_bad_colorings :
    Tendsto (fun k : ℕ => (Erdos138.W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∀ A : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime →
        ∃ C : Finset.Icc 1 (A ^ p) → Fin 2, ¬ContainsMonoAPofLength C (p + 1) := by
  rw [root_iff_prime_family]
  constructor
  · intro h A
    filter_upwards [h (A + 1)] with p hp hprime
    apply Erdos138Investigation.bad_coloring_iff.mpr
    have hlt : A ^ p < (A + 1) ^ p := Nat.pow_lt_pow_left (Nat.lt_succ_self A) hprime.ne_zero
    exact hlt.trans_le (hp hprime)
  · intro h A
    filter_upwards [h A] with p hp hprime
    exact Nat.le_of_lt (Erdos138Investigation.bad_coloring_iff.mp (hp hprime))

/-- Sufficient (not asserted necessary) finite-cyclic construction target on
    prime progression lengths. Our finite-field construction attains q = 2^p-1;
    Erdős 138 would follow if q could be made to dominate A^p for every fixed A. -/
theorem root_of_prime_cyclic_templates
    (h : ∀ A : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime →
      ∃ q : ℕ, A ^ p ≤ q ∧ 0 < q ∧
        ∃ χ : ℕ → Fin 2, Function.Periodic χ q ∧
          ∀ a < q, ∀ d, 0 < d → d < q →
            ∃ i : ℕ, i < p + 1 ∧ χ (a + i * d) ≠ χ a) :
    Tendsto (fun k : ℕ => (Erdos138.W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop := by
  apply root_iff_prime_family.mpr
  intro A
  filter_upwards [h A] with p hp hprime
  obtain ⟨q, hq, hqpos, χ, hperiod, hfinite⟩ := hp hprime
  have hk : 2 ≤ p + 1 := by have htwo := hprime.two_le; omega
  have hb := Erdos138Investigation.finite_cyclic_template_bound hqpos hk χ hperiod hfinite
  have hb' : p * q < Erdos138.W (p + 1) := by simpa using hb
  have hmul : q ≤ p * q := by
    have hh := Nat.mul_le_mul_right q hprime.one_le
    simpa using hh
  exact hq.trans (hmul.trans (Nat.le_of_lt hb'))

/-- The verified bounds imply that every number below √2 is an eventual root lower bound. -/
theorem root_eventually_above {b : ℝ} (hb : b < Real.sqrt 2) :
    ∀ᶠ k : ℕ in atTop, b < (Erdos138.W k : ℝ) ^ (1 / (k : ℝ)) := by
  have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hpowt : Tendsto (fun k : ℕ => (2 : ℝ) ^ ((1 / 2 : ℝ) - (k : ℝ)⁻¹))
      atTop (𝓝 (Real.sqrt 2)) := by
    have ht : Tendsto (fun k : ℕ => (1 / 2 : ℝ) - (k : ℝ)⁻¹) atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.sub hinv
    have hc := (Real.continuousAt_const_rpow (a := (2 : ℝ)) (b := 1 / 2) (by norm_num)).tendsto
    simpa [Real.sqrt_eq_rpow, Function.comp_def] using hc.comp ht
  filter_upwards [hpowt.eventually_const_lt hb, eventually_ge_atTop (3 : ℕ)] with k hk hk3
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let n : ℕ := (k - 1) / 2
  have hn : k ≤ 2 * n + 2 := by dsimp [n]; omega
  have hn' : (k : ℝ) ≤ 2 * (n : ℝ) + 2 := by exact_mod_cast hn
  have hdiv : (1 / 2 : ℝ) - (k : ℝ)⁻¹ ≤ (n : ℝ) / (k : ℝ) := by
    apply (le_div_iff₀ hkpos).mpr
    field_simp
    linarith
  have hbound : ((2 : ℝ) ^ n) ≤ (Erdos138.W k : ℝ) := by
    exact_mod_cast (le_of_lt (exponential_lower_bound hk3))
  calc
    b < (2 : ℝ) ^ ((1 / 2 : ℝ) - (k : ℝ)⁻¹) := hk
    _ ≤ (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
    _ = ((2 : ℝ) ^ n) ^ (1 / (k : ℝ)) := by
      rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (Erdos138.W k : ℝ) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hbound (by positivity)

/-- Arbitrarily far out, the roots exceed any specified number below 2. -/
theorem root_frequently_above {b : ℝ} (hb : b < 2) :
    ∃ᶠ k : ℕ in atTop, b < (Erdos138.W k : ℝ) ^ (1 / (k : ℝ)) := by
  have hcast : Tendsto (fun p : ℕ => ((p + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hinv : Tendsto (fun p : ℕ => (((p + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have hpowt : Tendsto (fun p : ℕ => (2 : ℝ) ^ (1 - (((p + 1 : ℕ) : ℝ))⁻¹))
      atTop (𝓝 2) := by
    have ht : Tendsto (fun p : ℕ => (1 : ℝ) - (((p + 1 : ℕ) : ℝ))⁻¹)
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    have hc := (Real.continuousAt_const_rpow (a := (2 : ℝ)) (b := 1) (by norm_num)).tendsto
    simpa [Function.comp_def] using hc.comp ht
  obtain ⟨p0, hp0⟩ := (hpowt.eventually_const_lt hb).exists_forall_of_atTop
  apply frequently_atTop.mpr
  intro N
  obtain ⟨p, hpg, hp⟩ := Nat.exists_infinite_primes (max N p0)
  have hple : p0 ≤ p := (le_max_right _ _).trans hpg
  have hNp : N ≤ p + 1 := by have hN := (le_max_left N p0).trans hpg; omega
  refine ⟨p + 1, hNp, ?_⟩
  have hpc : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  have hdiv : (1 : ℝ) - (((p + 1 : ℕ) : ℝ))⁻¹ = (p : ℝ) / ((p + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  have hbound : ((2 : ℝ) ^ p) ≤ (Erdos138.W (p + 1) : ℝ) := by
    exact_mod_cast (le_of_lt (prime_power_bound hp))
  calc
    b < (2 : ℝ) ^ (1 - (((p + 1 : ℕ) : ℝ))⁻¹) := hp0 p hple
    _ = (2 : ℝ) ^ ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) := by rw [hdiv]
    _ = ((2 : ℝ) ^ p) ^ (1 / ((p + 1 : ℕ) : ℝ)) := by
      rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (Erdos138.W (p + 1) : ℝ) ^ (1 / ((p + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hbound (by positivity)

#print axioms geometric_orbit_nonconstant
#print axioms prime_dimension_power_independent
#print axioms base_scalar_orbit_zero
#print axioms not_mem_f2
#print axioms finite_field_template
#print axioms berlekamp_prime_bound
#print axioms all_length_berlekamp_bound
#print axioms exponential_lower_bound
#print axioms root_iff_prime_family
#print axioms root_iff_prime_bad_colorings
#print axioms root_of_prime_cyclic_templates
#print axioms root_eventually_above
#print axioms prime_power_bound
#print axioms root_frequently_above

end IndependentBerlekamp
