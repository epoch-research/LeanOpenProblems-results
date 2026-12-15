import Submission.GPY.VaughanReduction

/-!
# Small-conductor primitive character sums

This file isolates the small-conductor Siegel–Walfisz-type input and proves
that it controls the `1/φ`-weighted primitive character mean.  The input is
an explicit proposition, not an axiom or an established theorem here.  Its
conductor-one instance includes a quantitative prime number theorem.
-/

open Finset Filter Real
open scoped BigOperators Topology

set_option maxHeartbeats 1000000

namespace GPY.SmallConductors

open GPY.ScaleBounds GPY.PrimitiveCharacter GPY.PrimePowersCharacters
open GPY.ConductorDecomposition

/-- Small-conductor Siegel–Walfisz proposition, with maximal natural
endpoints and any fixed logarithmic conductor range and saving.  The centered
principal character at conductor one is included.  It is proved later in
`GPY.UnconditionalDistribution`. -/
def SmallConductorSiegelWalfisz : Prop :=
  ∀ D B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
    ∀ q ∈ Finset.Icc 1 ⌊logScale T ^ D⌋₊,
      ∀ χ ∈ primitiveSet q, psiCharacterMax T q χ ≤ C * (T : ℝ) / logScale T ^ B

/-- A pointwise uniform bound on primitive characters also bounds their
`1/φ`-weighted sum, since there are at most `φ(q)` of them. -/
theorem primitiveWeighted_le_of_pointwise (T q : ℕ) (hq : 0 < q)
    (E : ℝ) (hE : 0 ≤ E)
    (hpoint : ∀ χ ∈ primitiveSet q, psiCharacterMax T q χ ≤ E) :
    primitiveWeighted T q ≤ E := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hcardle : (primitiveSet q).card ≤ q.totient := by
    calc
      _ ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
      _ = _ := hcard
  have hcardreal : ((primitiveSet q).card : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast hcardle
  have hsum : (∑ χ ∈ primitiveSet q, psiCharacterMax T q χ) ≤ (q.totient : ℝ) * E := by
    calc
      _ ≤ ∑ _χ ∈ primitiveSet q, E := Finset.sum_le_sum hpoint
      _ = ((primitiveSet q).card : ℝ) * E := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardreal hE
  change (∑ χ ∈ primitiveSet q, psiCharacterMax T q χ) / (q.totient : ℝ) ≤ E
  exact (div_le_iff₀ hφ).2 (by nlinarith)

/-- Siegel–Walfisz gives an arbitrarily strong logarithmic saving for the
whole `1/φ`-weighted small-conductor sum. -/
theorem small_primitive_mean_of_SW (hSW : SmallConductorSiegelWalfisz)
    (D B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
      (∑ q ∈ Finset.Icc 1 ⌊logScale T ^ D⌋₊, primitiveWeighted T q) ≤
        C * (T : ℝ) / logScale T ^ B := by
  obtain ⟨C, hC, hbound⟩ := hSW D (B + D)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with T hboundT
  let L := logScale T
  let J := ⌊L ^ D⌋₊
  let E := C * (T : ℝ) / L ^ (B + D)
  have hLp : 0 < L := by have := logScale_ge_one T; dsimp [L]; linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpoint : ∀ q ∈ Finset.Icc 1 J, primitiveWeighted T q ≤ E := by
    intro q hq
    exact primitiveWeighted_le_of_pointwise T q (Finset.mem_Icc.mp hq).1 E hE (hboundT q hq)
  have hJ : (J : ℝ) ≤ L ^ D := Nat.floor_le (pow_nonneg hLp.le _)
  have hcard : (Finset.Icc 1 J).card = J := by simp
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 J, E := Finset.sum_le_sum hpoint
    _ = (J : ℝ) * E := by simp [hcard]
    _ ≤ L ^ D * E := mul_le_mul_of_nonneg_right hJ hE
    _ = C * (T : ℝ) / L ^ B := by
      dsimp [E]
      rw [pow_add]
      field_simp

#print axioms primitiveWeighted_le_of_pointwise
#print axioms small_primitive_mean_of_SW

end GPY.SmallConductors
