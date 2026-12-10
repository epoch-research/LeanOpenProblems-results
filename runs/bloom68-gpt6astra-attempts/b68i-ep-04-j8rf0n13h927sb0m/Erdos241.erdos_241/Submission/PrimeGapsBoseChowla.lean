import Submission.BoseChowla
import Submission.AsymptoticCriterion

/-!
# Lower-bound foundations for strong B₃ sets

This file does not import `Submission.Spec`. It proves a prime-power-subsequence
lower bound from the closed finite Bose–Chowla construction. The function
`finiteMaximum` is the same finite supremum as `Erdos241.f · 3`, after unfolding
`BoseChowla.StrongB`; it is defined independently to avoid importing the problem's
conjecture placeholders.

For an arbitrary `F`, the only combinatorial premise is `DominatesB3 F`.
In particular, no monotonicity of `F` is assumed.

The final section gives an explicitly CONDITIONAL bridge from
`RelativePrimeGaps` to the epsilon formulation of the lower-liminf bound.
There is no proof or axiom asserting `RelativePrimeGaps` here. The unconditional
subsequence result does not imply the all-indices lower-liminf bound, and none
of these results settles the cube-root asymptotic conjecture.
-/

open Filter
open scoped Topology Asymptotics

namespace PrimeGaps

/-- The maximum-size interface, with all finite strong B₃ constructions included. -/
def DominatesB3 (F : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → BoseChowla.StrongB 3 A →
    A.card ≤ F N

/-- A closed finite maximum witnessing the domination interface. -/
noncomputable def finiteMaximum (N : ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.Icc 1 N).powerset.filter (BoseChowla.StrongB 3)).sup Finset.card

/-- The domination premise is satisfied by the actual finite supremum. -/
theorem dominatesB3_finiteMaximum : DominatesB3 finiteMaximum := by
  classical
  intro N A hA hB
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hB⟩)

/-- The finite construction for every genuine prime power, not only for primes. -/
theorem exists_strongB3_primePower (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((p ^ k) ^ 3 - 1) ∧ A.card = p ^ k ∧
      BoseChowla.StrongBMod 3 ((p ^ k) ^ 3 - 1) A ∧ BoseChowla.StrongB 3 A := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk]
  simpa only [hcard] using
    BoseChowla.exists_strongB_of_finiteField (GaloisField p k) 3 (by decide)

/-- An unconditional lower count at each prime-power construction index. -/
theorem primePower_le {F : ℕ → ℕ} (hF : DominatesB3 F)
    (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    p ^ k ≤ F ((p ^ k) ^ 3 - 1) := by
  obtain ⟨A, hA, hcard, _, hB⟩ := exists_strongB3_primePower p k hp hk
  simpa only [hcard] using hF _ A hA hB

/-- The real cube root has its expected value on nonnegative reals. -/
lemma cube_cuberoot {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  simpa using Real.rpow_inv_natCast_pow hx (by decide : (3 : ℕ) ≠ 0)

/-- A convenient conversion of a cubic counting lower bound to its normalized form. -/
lemma one_le_div_cuberoot {N m : ℕ} (hN : 0 < N) (hNm : N ≤ m ^ 3) :
    1 ≤ (m : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hroot : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (Nat.cast_nonneg m)
    rw [cube_cuberoot (Nat.cast_nonneg N)]
    exact_mod_cast hNm
  exact (one_le_div (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)).mpr hroot

/-- Each prime-power index already has normalized lower count at least one. -/
theorem one_le_normalized_primePower {F : ℕ → ℕ} (hF : DominatesB3 F)
    (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    1 ≤ (F ((p ^ k) ^ 3 - 1) : ℝ) /
      (((p ^ k) ^ 3 - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
  have hq : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
  have hN : 0 < (p ^ k) ^ 3 - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ hq (by decide : (3 : ℕ) ≠ 0))
  apply one_le_div_cuberoot hN
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (primePower_le hF p k hp hk) 3)

/-- A concrete sequence of construction indices in the fields of order `2^(k+1)`. -/
def binaryIndex (k : ℕ) : ℕ := (2 ^ (k + 1)) ^ 3 - 1

/-- The construction indices tend to infinity; no prime-distribution theorem is used. -/
theorem tendsto_binaryIndex : Tendsto binaryIndex atTop atTop := by
  exact (tendsto_sub_atTop_nat 1).comp
    ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp
        (tendsto_add_atTop_nat 1)))

/-- The lower bound holds at every term of an explicit unbounded prime-power sequence. -/
theorem one_le_normalized_binaryIndex {F : ℕ → ℕ} (hF : DominatesB3 F) (k : ℕ) :
    1 ≤ (F (binaryIndex k) : ℝ) / (binaryIndex k : ℝ) ^ ((1 : ℝ) / 3) :=
  one_le_normalized_primePower hF 2 (k + 1) Nat.prime_two (by omega)

/-- Arbitrarily large positive indices attain the normalized lower bound one.
This is a subsequence / lower-limsup statement, NOT an eventual lower-liminf bound. -/
theorem unbounded_normalized_lower_bound {F : ℕ → ℕ} (hF : DominatesB3 F) :
    ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 0 < N ∧
      1 ≤ (F N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
  intro N₀
  obtain ⟨k, hk₀, hkpos⟩ := ((tendsto_binaryIndex.eventually (eventually_ge_atTop N₀)).and
    (tendsto_binaryIndex.eventually (eventually_gt_atTop 0))).exists
  exact ⟨binaryIndex k, hk₀, hkpos, one_le_normalized_binaryIndex hF k⟩

/-- Filter version of the same unconditional subsequence statement. -/
theorem frequently_one_le_normalized {F : ℕ → ℕ} (hF : DominatesB3 F) :
    ∃ᶠ N : ℕ in atTop, 1 ≤ (F N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [frequently_atTop]
  intro N₀
  obtain ⟨N, hN₀, _, hN⟩ := unbounded_normalized_lower_bound hF N₀
  exact ⟨N, hN₀, hN⟩

/-- Real-valued `limsup` needs an upper-boundedness premise for a general `F`.
The frequent lower bound above requires no such premise. -/
theorem one_le_limsup_normalized {F : ℕ → ℕ} (hF : DominatesB3 F)
    (hupper : IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ ↦ (F N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3))) :
    1 ≤ limsup (fun N : ℕ ↦ (F N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop :=
  le_limsup_of_frequently_le (frequently_one_le_normalized hF) hupper

/-- A closed, unconditional result for the finite supremum itself. -/
theorem finiteMaximum_unbounded_normalized_lower_bound :
    ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 0 < N ∧
      1 ≤ (finiteMaximum N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) :=
  unbounded_normalized_lower_bound dominatesB3_finiteMaximum

/- Conditional all-indices bridge: the analytic dependency is explicit. -/

/-- The missing analytic input: every fixed relative left interval eventually
contains a prime. This is only a proposition definition, not an asserted theorem. -/
def RelativePrimeGaps : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ p : ℕ, p.Prime ∧ (1 - ε) * x < (p : ℝ) ∧ (p : ℝ) ≤ x

/-- A prime with cube at most `N` supplies a construction in `[1,N]`.
Domination suffices; monotonicity of `F` is not needed. -/
theorem prime_le_of_cube_le {F : ℕ → ℕ} (hF : DominatesB3 F)
    {p N : ℕ} (hp : p.Prime) (hN : p ^ 3 ≤ N) : p ≤ F N := by
  obtain ⟨A, hA, hcard, hB⟩ := BoseChowla.exists_B3_prime p hp
  rw [← hcard]
  apply hF N A _ hB
  intro x hx
  obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hA hx)
  exact Finset.mem_Icc.mpr ⟨hx1, hxN.trans ((Nat.sub_le _ _).trans hN)⟩

/-- CONDITIONAL epsilon form of the lower-liminf bound. The prime-gap premise is
not discharged by this file. It is independent of the target asymptotic conjecture. -/
theorem eventually_normalized_lower_of_relativePrimeGaps
    {F : ℕ → ℕ} (hF : DominatesB3 F) (hgap : RelativePrimeGaps)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 - ε < (F N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hroot : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [hroot.eventually (hgap ε hε), eventually_gt_atTop (0 : ℕ)]
    with N hprime hNpos
  obtain ⟨p, hp, hlower, hupper⟩ := hprime
  have hpcube : p ^ 3 ≤ N := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg p) hupper 3
    rw [cube_cuberoot (Nat.cast_nonneg N)] at h
    exact_mod_cast h
  apply (lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNpos) _)).mpr
  exact hlower.trans_le (Nat.cast_le.mpr (prime_le_of_cube_le hF hp hpcube))

/-- CONDITIONAL reduction: both the sharp upper bound and relative prime gaps
remain explicit hypotheses. This does not assert either missing input. -/
theorem isEquivalent_of_sharp_upper {F : ℕ → ℕ}
    (hF : DominatesB3 F) (hgap : RelativePrimeGaps)
    (hu : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, (F N : ℝ)^3 / (N : ℝ) < 1 + ε) :
    (fun N ↦ (F N : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hroot_ne : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  apply (Asymptotics.isEquivalent_iff_tendsto_one hroot_ne).mpr
  change Tendsto (fun N : ℕ ↦ (F N : ℝ) / (N : ℝ)^((1 : ℝ) / 3)) atTop (𝓝 1)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have h := eventually_normalized_lower_of_relativePrimeGaps hF hgap
      (show (0 : ℝ) < 1 - a by linarith)
    simpa only [sub_sub_cancel] using h
  · intro b hb
    have hb0 : (0 : ℝ) < b := lt_trans zero_lt_one hb
    have hb3 : (1 : ℝ) < b ^ 3 := by nlinarith [sq_nonneg (b - 1)]
    filter_upwards [hu (b ^ 3 - 1) (by linarith)] with N hN
    change (F N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) < b
    by_contra hn
    have hp := pow_le_pow_left₀ (le_of_lt hb0) (le_of_not_gt hn) 3
    rw [div_pow, AsymptoticCriterion.cube_rpow_one_third (Nat.cast_nonneg _)] at hp
    linarith

end PrimeGaps

#print axioms PrimeGaps.dominatesB3_finiteMaximum
#print axioms PrimeGaps.exists_strongB3_primePower
#print axioms PrimeGaps.primePower_le
#print axioms PrimeGaps.one_le_normalized_primePower
#print axioms PrimeGaps.tendsto_binaryIndex
#print axioms PrimeGaps.unbounded_normalized_lower_bound
#print axioms PrimeGaps.frequently_one_le_normalized
#print axioms PrimeGaps.one_le_limsup_normalized
#print axioms PrimeGaps.finiteMaximum_unbounded_normalized_lower_bound
#print axioms PrimeGaps.eventually_normalized_lower_of_relativePrimeGaps
