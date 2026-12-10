import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCoreBoolean

/-!
# Public reusable repair theorems

`RepairInput` contains only hypotheses on row permutations and weights.
`RepairInput.model` constructs the finite group, subset, and embedding.
The Boolean version adds only the averaged square-defect hypothesis.
All statements hold for `0 ≤ a ≤ 1/100`, including `a = 0`.
-/
noncomputable section
namespace LatinRepairCore
attribute [local instance] Classical.propDecidable
universe u
variable {X : Type u} [Fintype X] [Nonempty X]

/-- Failure of a multiplication equation whose three labels are in the domain
of a partially defined embedding. -/
def MultiplicationFailure {K : Type*} [Mul K] (T : X → Equiv.Perm X)
    (Y : Set X) (φ : Y → K) (p : X × X) : Prop :=
  ∃ hx : p.1 ∈ Y, ∃ hy : p.2 ∈ Y, ∃ hz : T p.1 p.2 ∈ Y,
    φ ⟨T p.1 p.2, hz⟩ ≠ φ ⟨p.1, hx⟩ * φ ⟨p.2, hy⟩

/-- Output data of the group-repair theorem. This is a conclusion, never an
input hypothesis of the repair construction. -/
structure RepairModel (T : X → Equiv.Perm X) (a eta : ℝ) where
  K : Type u
  [group : Group K]
  [fintype : Fintype K]
  Y : Set X
  phi : Y → K
  injective : Function.Injective phi
  good_card : (1 - a) * Fintype.card X ≤ (Nat.card Y : ℝ)
  card_lower : (1 - a) * Fintype.card X ≤ (Fintype.card K : ℝ)
  card_upper : (Fintype.card K : ℝ) ≤ Fintype.card X / (1 - 10 * a)
  errors : ((Finset.univ.filter (MultiplicationFailure T Y phi)).card : ℝ) ≤
    4 * eta * (Fintype.card X : ℝ) ^ 2

attribute [instance] RepairModel.group RepairModel.fintype

/-- The elementary abelian two-group output, expressed without choosing a basis.
The trivial group is included. -/
structure BooleanModel (T : X → Equiv.Perm X) (a eta : ℝ) extends RepairModel T a eta where
  square_one : ∀ g : K, g * g = 1
  commutative : ∀ g h : K, g * h = h * g
  card_power_two : ∃ k : ℕ, Fintype.card K = 2 ^ k

namespace RepairInput
variable (D : RepairInput X)

/-- Complete constructive output of the dimension-free group-repair lemma.
The group is the verified `8a` quotient of good translation ratios. -/
def model : RepairModel D.T D.a D.eta where
  K := D.K
  group := inferInstance
  fintype := inferInstance
  Y := D.Good
  phi := D.phi
  injective := D.phi_injective
  good_card := by
    change (1 - D.a) * Fintype.card X ≤ (Nat.card D.Y : ℝ)
    rw [Nat.card_eq_fintype_card]
    exact D.card_good
  card_lower := D.card_lower
  card_upper := D.card_upper
  errors := D.card_badPair

/-- Complete Boolean output, with no additional exact-algebra assumptions. -/
def booleanModel (hsq : D.SquareBound) : BooleanModel D.T D.a D.eta where
  toRepairModel := D.model
  square_one := D.all_square_one hsq
  commutative := D.commutative hsq
  card_power_two := D.card_power_two hsq

/-- For zero error the repaired order is exactly the input order. -/
lemma card_eq_of_zero (ha : D.a = 0) : Fintype.card D.K = Fintype.card X := by
  have hl := D.card_lower
  have hu := D.card_upper
  simp only [ha, sub_zero, mul_zero, one_mul, div_one] at hl hu
  exact_mod_cast le_antisymm hu hl

/-- The repaired order is a power of two in the announced dimension-free interval. -/
theorem exists_power_two_in_interval (hsq : D.SquareBound) :
    ∃ k : ℕ, (1 - D.a) * Fintype.card X ≤ ((2 ^ k : ℕ) : ℝ) ∧
      ((2 ^ k : ℕ) : ℝ) ≤ Fintype.card X / (1 - 10 * D.a) := by
  obtain ⟨k, hk⟩ := D.card_power_two hsq
  exact ⟨k, by simpa only [hk] using D.card_lower,
    by simpa only [hk] using D.card_upper⟩

end RepairInput

/-- **Dimension-free group repair.** All the assumptions are explicit in
`RepairInput`; in particular, no group is assumed on its ratios or labels. -/
theorem group_repair (D : RepairInput X) : Nonempty (RepairModel D.T D.a D.eta) :=
  ⟨D.model⟩

/-- **Dimension-free Boolean group repair.** The extra hypothesis is only the
mean normalized Hamming distance of `T_x²` from the identity. -/
theorem boolean_group_repair (D : RepairInput X)
    (hsq : avg (fun x => ham (D.T x * D.T x) 1) ≤ D.a ^ 2) :
    Nonempty (BooleanModel D.T D.a D.eta) :=
  ⟨D.booleanModel hsq⟩

end LatinRepairCore
