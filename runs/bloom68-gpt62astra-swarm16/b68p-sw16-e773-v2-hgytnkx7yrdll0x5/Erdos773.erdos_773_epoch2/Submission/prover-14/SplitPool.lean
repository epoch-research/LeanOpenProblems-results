import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Favorable dyadic pools of split primes

The pool at `M` consists of the primes `p ≡ 1 mod 4` with `M < p ≤ 2*M`.
The AP divergence of the `log p / p` series forces `frequently_good`. The single
sequence `scale` obtained by diagonal selection satisfies `eventually_card_pool`.
`representative_of_mem` and `card_gaussianPool` transfer the pool to Gaussian integers.
-/

namespace Erdos773.SplitPool

open Finset Filter

/-- Primes in the half-open dyadic interval that split in the Gaussian integers. -/
def pool (M : ℕ) : Finset ℕ :=
  (Ioc M (2 * M)).filter fun p => p.Prime ∧ p % 4 = 1

@[simp] theorem mem_pool {p M : ℕ} :
    p ∈ pool M ↔ M < p ∧ p ≤ 2 * M ∧ p.Prime ∧ p % 4 = 1 := by
  simp [pool, and_assoc]

/-- The other side of the count bound: the dyad contains exactly `M` integers. -/
theorem card_pool_le (M : ℕ) : (pool M).card ≤ M := by
  calc (pool M).card ≤ (Ioc M (2 * M)).card := Finset.card_filter_le ..
       _ = M := by rw [Nat.card_Ioc]; omega

/-- The `log p / p` mass of the split primes in shell `j`. -/
noncomputable def shellMass (j : ℕ) : ℝ :=
  ∑ p ∈ pool (2 ^ j), Real.log p / p

theorem shellMass_nonneg (j : ℕ) : 0 ≤ shellMass j := by
  apply sum_nonneg
  intro p hp
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (mem_pool.mp hp).2.2.1.one_le
  exact div_nonneg (Real.log_nonneg hp1) p.cast_nonneg

/-- A pointwise estimate on each dyadic shell, keeping the logarithmic factor. -/
theorem shellMass_le (j : ℕ) : shellMass j ≤ ((pool (2 ^ j)).card : ℝ) *
    ((((j : ℝ) + 1) * Real.log 2) / ((2 ^ j : ℕ) : ℝ)) := by
  unfold shellMass
  calc
    _ ≤ ∑ _p ∈ pool (2 ^ j), (((j : ℝ) + 1) * Real.log 2) / ((2 ^ j : ℕ) : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hl, hu, hp, -⟩ := mem_pool.mp hp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      have hu' : p ≤ 2 ^ (j + 1) := by simpa only [pow_succ'] using hu
      have hlog : Real.log p ≤ ((j : ℝ) + 1) * Real.log 2 := by
        calc Real.log p ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
               Real.log_le_log hp0 (by exact_mod_cast hu')
             _ = _ := by rw [Real.log_pow, Nat.cast_add_one]
      exact (div_le_div_of_nonneg_right hlog hp0.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hl.le))
    _ = _ := by simp

/-- In a power-sparse tail, the weighted shell masses have a summable majorant:
`(j+1) * log 2 * (2^(-δ))^j`. -/
theorem summable_shellMass_of_eventually_card_le {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ j : ℕ in atTop, ((pool (2 ^ j)).card : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ (1 - δ)) :
    Summable shellMass := by
  let r : ℝ := 2 ^ (-δ)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ r by dsimp [r]; positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hδ)
  have hgeom : Summable (fun j : ℕ => (((j : ℝ) + 1) * r ^ j) * Real.log 2) := by
    simpa [add_mul] using ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
      (summable_geometric_of_norm_lt_one hr)).mul_right (Real.log 2)
  apply hgeom.of_norm_bounded_eventually_nat
  filter_upwards [h] with j hj
  rw [Real.norm_eq_abs, abs_of_nonneg (shellMass_nonneg j)]
  have hratio : ((2 ^ j : ℕ) : ℝ) ^ (1 - δ) / ((2 ^ j : ℕ) : ℝ) = r ^ j := by
    push_cast
    rw [← Real.rpow_sub_one (by positivity), show 1 - δ - 1 = -δ by ring]
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  calc
    shellMass j ≤ _ := shellMass_le j
    _ ≤ ((2 ^ j : ℕ) : ℝ) ^ (1 - δ) * ((((j : ℝ) + 1) * Real.log 2) / ((2 ^ j : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hj (by positivity)
    _ = (((j : ℝ) + 1) * r ^ j) * Real.log 2 := by rw [← hratio]; ring

private noncomputable def apWeight (p : ℕ) : ℝ :=
  (if p.Prime then ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) p else 0) / p

private theorem apWeight_nonneg (p : ℕ) : 0 ≤ apWeight p := by
  unfold apWeight
  apply div_nonneg _ p.cast_nonneg
  split_ifs <;> first | exact ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _ | rfl

private theorem apWeight_eq (p : ℕ) : apWeight p =
    if p.Prime ∧ p % 4 = 1 then Real.log p / p else 0 := by
  have hres : (p : ZMod 4) = 1 ↔ p % 4 = 1 := by
    simpa using ZMod.natCast_eq_natCast_iff' p 1 4
  by_cases hp : p.Prime
  · by_cases h : p % 4 = 1
    · simp [apWeight, hp, ArithmeticFunction.vonMangoldt.residueClass, h, hres.mpr h,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [apWeight, hp, ArithmeticFunction.vonMangoldt.residueClass, h, mt hres.mp h]
  · simp [apWeight, hp]

/-- Regroup the nonsummable AP series into the exact right-closed dyadic shells.
The two indices left out, `0` and `1`, have zero mass. -/
theorem not_summable_shellMass : ¬ Summable shellMass := by
  intro hs
  have hblock (j : ℕ) : ∑ p ∈ Ico (2 ^ j + 1) (2 ^ (j + 1) + 1), apWeight p = shellMass j := by
    have hI : Ico (2 ^ j + 1) (2 ^ (j + 1) + 1) = Ioc (2 ^ j) (2 * 2 ^ j) := by
      ext p
      simp only [mem_Ico, mem_Ioc, pow_succ']; omega
    rw [hI, shellMass, pool, sum_filter]
    simp_rw [apWeight_eq]
  have hpart (j : ℕ) :
      ∑ p ∈ range (2 ^ j + 1), apWeight p = ∑ k ∈ range j, shellMass k := by
    induction j with
    | zero => norm_num [sum_range_succ, apWeight]
    | succ j ih =>
      rw [sum_range_succ (f := shellMass), ← ih, ← hblock]
      apply (sum_range_add_sum_Ico apWeight _).symm
      rw [pow_succ]; omega
  apply ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div (a := (1 : ZMod 4))
    isUnit_one
  change Summable apWeight
  apply summable_of_sum_range_le apWeight_nonneg (c := ∑' j, shellMass j)
  intro n
  calc
    _ ≤ ∑ p ∈ range (2 ^ n + 1), apWeight p := sum_le_sum_of_subset_of_nonneg
      (range_mono (by have := n.lt_two_pow_self; omega)) (fun _ _ _ => apWeight_nonneg _)
    _ = _ := hpart n
    _ ≤ _ := hs.sum_le_tsum _ fun _ _ => shellMass_nonneg _

/-- Every fixed exponent loss admits arbitrarily large good dyads. -/
theorem frequently_good {δ : ℝ} (hδ : 0 < δ) : ∃ᶠ j : ℕ in atTop,
    ((2 ^ j : ℕ) : ℝ) ^ (1 - δ) < ((pool (2 ^ j)).card : ℝ) := by
  by_contra h
  apply not_summable_shellMass (summable_shellMass_of_eventually_card_le hδ _)
  simpa only [not_frequently, not_lt] using h

theorem exists_good_exponent (δ : ℝ) (hδ : 0 < δ) (J : ℕ) : ∃ j ≥ J,
    ((2 ^ j : ℕ) : ℝ) ^ (1 - δ) ≤ ((pool (2 ^ j)).card : ℝ) := by
  obtain ⟨j, hj, hgood⟩ := frequently_atTop.mp (frequently_good hδ) J
  exact ⟨j, hj, hgood.le⟩

/-- Pick an increasing sequence of good indices, using the error `1/(k+1)` at stage `k`. -/
private theorem exists_diagonal :
    ∃ e : ℕ → ℕ, StrictMono e ∧ 0 < e 0 ∧ ∀ k : ℕ,
      ((2 ^ e k : ℕ) : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) ≤ ((pool (2 ^ e k)).card : ℝ) := by
  have H (k J : ℕ) := exists_good_exponent (1 / ((k : ℝ) + 1)) (by positivity) J
  choose next hle hgood using H
  let e : ℕ → ℕ := Nat.rec (next 0 1) fun k prev => next (k + 1) (prev + 1)
  refine ⟨e, strictMono_nat_of_lt_succ (fun k => ?_), hle 0 1, fun k => ?_⟩
  · exact hle (k + 1) (e k + 1)
  · cases k with
    | zero => exact hgood 0 1
    | succ k => exact hgood (k + 1) (e k + 1)

/-- One choice of exponents, made once for all `δ`. -/
noncomputable def exponent : ℕ → ℕ := Classical.choose exists_diagonal

theorem exponent_strictMono : StrictMono exponent := (Classical.choose_spec exists_diagonal).1

/-- The common favorable sequence `Mₖ`. -/
noncomputable def scale (k : ℕ) : ℕ := 2 ^ exponent k

theorem scale_eq (k : ℕ) : scale k = 2 ^ exponent k := rfl

theorem scale_strictMono : StrictMono scale :=
  (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).comp exponent_strictMono

theorem tendsto_scale : Tendsto scale atTop atTop := scale_strictMono.tendsto_atTop

theorem one_lt_scale (k : ℕ) : 1 < scale k := by
  have h0 : 0 < exponent 0 := (Classical.choose_spec exists_diagonal).2.1
  exact one_lt_pow₀ (by decide) (h0.trans_le (exponent_strictMono.monotone k.zero_le)).ne'

/-- The quantitative stage-by-stage guarantee on the chosen sequence. -/
theorem card_pool_scale (k : ℕ) : (scale k : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) ≤
    ((pool (scale k)).card : ℝ) := (Classical.choose_spec exists_diagonal).2.2 k

theorem pool_scale_nonempty (k : ℕ) : (pool (scale k)).Nonempty := by
  apply card_pos.mp
  have h : 0 < (scale k : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans (one_lt_scale k))
  exact_mod_cast (Real.rpow_pos_of_pos h _).trans_le (card_pool_scale k)

/-- On this *one* sequence the lower bound holds eventually for every positive loss. -/
theorem eventually_card_pool (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop,
    (scale k : ℝ) ^ (1 - δ) ≤ ((pool (scale k)).card : ℝ) := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with k hk
  have hbase : 1 ≤ (scale k : ℝ) := by exact_mod_cast (one_lt_scale k).le
  exact (Real.rpow_le_rpow_of_exponent_le hbase (sub_le_sub_left hk.le 1)).trans (card_pool_scale k)

/-- Existential packaging of `scale` for applications that choose their own names. -/
theorem exists_scales : ∃ (M e : ℕ → ℕ), (∀ k, M k = 2 ^ e k) ∧ StrictMono M ∧
    Tendsto M atTop atTop ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
      (M k : ℝ) ^ (1 - δ) ≤ ((pool (M k)).card : ℝ) :=
  ⟨scale, exponent, scale_eq, scale_strictMono, tendsto_scale, eventually_card_pool⟩

private theorem coprime_of_squarefree_sum {a b : ℕ} (h : Squarefree (a * a + b * b)) : a.Coprime b := by
  change a.gcd b = 1
  have ha := Nat.gcd_dvd_left a b
  have hb := Nat.gcd_dvd_right a b
  exact Nat.isUnit_iff.mp (h _ (dvd_add (mul_dvd_mul ha ha) (mul_dvd_mul hb hb)))

private theorem diff_parity_of_odd_sum {a b : ℕ} (h : (a * a + b * b) % 2 = 1) : a % 2 ≠ b % 2 := by
  intro he
  rw [Nat.add_mod, Nat.mul_mod a a, Nat.mul_mod b b, he] at h
  rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb <;> simp [hb] at h

/-- Natural sum-of-squares coordinates, with their ordinary primitiveness and parity. -/
theorem exists_coords {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p ∧ 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a % 2 ≠ b % 2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have h' : a * a + b * b = p := by simpa only [sq] using h
  refine ⟨a, b, h, ?_, ?_, coprime_of_squarefree_sum (h' ▸ hp.squarefree), ?_⟩
  · by_contra! hz
    have haz : a = 0 := by omega
    simp [haz] at h
    exact Nat.Prime.not_prime_pow (x := b) (by decide : 2 ≤ 2) (h.symm ▸ hp)
  · by_contra! hz
    have hbz : b = 0 := by omega
    simp [hbz] at h
    exact Nat.Prime.not_prime_pow (x := a) (by decide : 2 ≤ 2) (h.symm ▸ hp)
  · exact diff_parity_of_odd_sum (h' ▸ show p % 2 = 1 by omega)

private theorem exists_positive_rep {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    ∃ z : GaussianInt, z.norm = p ∧ 0 < z.re ∧ 0 < z.im := by
  obtain ⟨a, b, h, ha, hb, -⟩ := exists_coords hp hm
  refine ⟨⟨a, b⟩, ?_, by change (0 : ℤ) < a; exact_mod_cast ha,
    by change (0 : ℤ) < b; exact_mod_cast hb⟩
  have h' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast h
  simpa [Zsqrtd.norm, sq] using h'

/-- Choose once per split prime, independently of which pool contains it. -/
noncomputable def representative (p : ℕ) : GaussianInt :=
  if h : p.Prime ∧ p % 4 = 1 then (exists_positive_rep h.1 h.2).choose else 0

theorem representative_spec {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    (representative p).norm = p ∧ 0 < (representative p).re ∧ 0 < (representative p).im := by
  simp only [representative, dif_pos (And.intro hp hm)]
  exact (exists_positive_rep hp hm).choose_spec

theorem representative_primitive {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) :
    IsCoprime (representative p).re (representative p).im ∧
      (representative p).re % 2 ≠ (representative p).im % 2 := by
  let z := representative p
  change IsCoprime z.re z.im ∧ z.re % 2 ≠ z.im % 2
  obtain ⟨hn, hr, hi⟩ : z.norm = p ∧ 0 < z.re ∧ 0 < z.im := representative_spec hp hm
  have h : z.re.natAbs * z.re.natAbs + z.im.natAbs * z.im.natAbs = p := by
    rw [← GaussianInt.natAbs_norm_eq, hn, Int.natAbs_natCast]
  refine ⟨Int.isCoprime_iff_nat_coprime.mpr (coprime_of_squarefree_sum (h ▸ hp.squarefree)), ?_⟩
  have hne := diff_parity_of_odd_sum (h ▸ show p % 2 = 1 by omega)
  intro he
  apply hne
  have he' : ((z.re.natAbs : ℤ) % 2) = ((z.im.natAbs : ℤ) % 2) := by
    simpa only [Int.natAbs_of_nonneg hr.le, Int.natAbs_of_nonneg hi.le] using he
  exact_mod_cast he'

/-- All guarantees on the Gaussian representative of an actual pool element. -/
theorem representative_of_mem {p M : ℕ} (hp : p ∈ pool M) :
    (representative p).norm = p ∧ 0 < (representative p).re ∧ 0 < (representative p).im ∧
      IsCoprime (representative p).re (representative p).im ∧
        (representative p).re % 2 ≠ (representative p).im % 2 := by
  obtain ⟨-, -, hpr, hm⟩ := mem_pool.mp hp
  obtain ⟨hn, hr, hi⟩ := representative_spec hpr hm
  exact ⟨hn, hr, hi, representative_primitive hpr hm⟩

theorem representative_injOn (M : ℕ) : Set.InjOn representative (pool M : Set ℕ) := by
  intro p hp q hq he
  have hn := congrArg Zsqrtd.norm he
  rw [(representative_of_mem hp).1, (representative_of_mem hq).1] at hn
  exact_mod_cast hn

/-- The finite pool transferred to Gaussian integers without losing cardinality. -/
noncomputable def gaussianPool (M : ℕ) : Finset GaussianInt := (pool M).image representative

@[simp] theorem card_gaussianPool (M : ℕ) : (gaussianPool M).card = (pool M).card :=
  card_image_of_injOn (representative_injOn M)

theorem eventually_card_gaussianPool (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop,
    (scale k : ℝ) ^ (1 - δ) ≤ ((gaussianPool (scale k)).card : ℝ) := by
  simpa only [card_gaussianPool] using eventually_card_pool δ hδ

end Erdos773.SplitPool
