import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCoreRows
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCoreInvolutions

/-! The exponent-two and power-of-two conclusions for the repaired group. -/
noncomputable section
namespace LatinRepairCore
attribute [local instance] Classical.propDecidable

variable {X : Type*} [Fintype X] [Nonempty X]

/-- The absolute numerical constant in the involution-density estimate. -/
lemma involution_fraction_bound {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 100) :
    (22 : ℝ) / 25 ≤ (1 - a - 4 * a ^ 2) * (1 - 10 * a) := by
  have hc : 1 - 2 * a ≤ 1 - a - 4 * a ^ 2 := by
    nlinarith [mul_nonneg ha0 (show 0 ≤ 1 - 4 * a by linarith)]
  have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1 - 10 * a by linarith)
  nlinarith [sq_nonneg a]

namespace RepairInput
variable (D : RepairInput X)

/-- The additional averaged hypothesis used only for the Boolean conclusion. -/
def SquareBound : Prop := avg (fun x => ham (D.T x * D.T x) 1) ≤ D.a ^ 2

/-- Good labels whose translations are approximate involutions. -/
def GoodSquare (x : X) : Prop := D.Good x ∧ ham (D.T x * D.T x) 1 ≤ 1 / 4

lemma mass_goodSquare (hsq : D.SquareBound) :
    1 - D.a - 4 * D.a ^ 2 ≤ mass D.GoodSquare := by
  have hgood := D.mass_good
  have hbad := mass_gt_le (fun x => ham_nonneg (D.T x * D.T x) 1)
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hcomp := mass_compl (fun x => (1 : ℝ) / 4 < ham (D.T x * D.T x) 1)
  have hinter := mass_and_ge D.Good (fun x => ham (D.T x * D.T x) 1 ≤ 1 / 4)
  change avg (fun x => ham (D.T x * D.T x) 1) ≤ D.a ^ 2 at hsq
  change mass D.Good + mass (fun x => ham (D.T x * D.T x) 1 ≤ 1 / 4) - 1 ≤
    mass D.GoodSquare at hinter
  simp only [not_lt] at hcomp
  linarith

lemma phi_square_one (x : D.Y) (hx : ham (D.T x.val * D.T x.val) 1 ≤ 1 / 4) :
    D.phi x * D.phi x = 1 := by
  exact D.gapSystem.mul_eq_of_near (D.translationRep x) (D.translationRep x)
    D.gapSystem.oneRep hx

/-- Inject approximate involution labels into exact involutions of the quotient. -/
def goodSquareToInvolutions : {x // D.GoodSquare x} → {g : D.K // g * g = 1} :=
  fun x => ⟨D.phi ⟨x.val, x.property.1⟩,
    D.phi_square_one ⟨x.val, x.property.1⟩ x.property.2⟩

lemma goodSquareToInvolutions_injective : Function.Injective D.goodSquareToInvolutions := by
  intro x y hxy
  apply Subtype.ext
  have hh : D.phi ⟨x.val, x.property.1⟩ = D.phi ⟨y.val, y.property.1⟩ :=
    congrArg Subtype.val hxy
  exact congrArg (fun z : D.Y => z.val) (D.phi_injective hh)

lemma card_involutions_lower (hsq : D.SquareBound) :
    (1 - D.a - 4 * D.a ^ 2) * Fintype.card X ≤
      (Fintype.card {g : D.K // g * g = 1} : ℝ) := by
  have hm := mul_le_mul_of_nonneg_right (D.mass_goodSquare hsq)
    (le_of_lt (card_pos_real (X := X)))
  exact hm.trans (mass_le_card_of_injective D.goodSquareToInvolutions
    D.goodSquareToInvolutions_injective)

/-- At least 88 percent of the quotient elements are exact involutions. -/
lemma involution_mass_lower (hsq : D.SquareBound) :
    (22 : ℝ) / 25 ≤ mass (fun g : D.K => g * g = 1) := by
  have ha := D.a_small
  have ha0 := D.a_nonneg
  have hfactor := involution_fraction_bound ha0 ha
  have hc : 0 ≤ 1 - D.a - 4 * D.a ^ 2 := by
    nlinarith [mul_nonneg ha0 (show 0 ≤ 1 - 4 * D.a by linarith)]
  have hu := (le_div_iff₀ (show 0 < 1 - 10 * D.a by linarith)).1 D.card_upper
  have hl := D.card_involutions_lower hsq
  have hQ := card_pos_real (X := D.K)
  have hmass := mass_mul_card (fun g : D.K => g * g = 1)
  have hcount : (22 / 25) * (Fintype.card D.K : ℝ) ≤
      Fintype.card {g : D.K // g * g = 1} := by
    calc
      _ ≤ ((1 - D.a - 4 * D.a ^ 2) * (1 - 10 * D.a)) * Fintype.card D.K :=
        mul_le_mul_of_nonneg_right hfactor hQ.le
      _ = (1 - D.a - 4 * D.a ^ 2) * (Fintype.card D.K * (1 - 10 * D.a)) := by ring
      _ ≤ (1 - D.a - 4 * D.a ^ 2) * Fintype.card X := mul_le_mul_of_nonneg_left hu hc
      _ ≤ _ := hl
  nlinarith

/-- Every element of the repaired group has square one. -/
theorem all_square_one (hsq : D.SquareBound) : ∀ g : D.K, g * g = 1 := by
  apply all_square_eq_one_of_mass
  have := D.involution_mass_lower hsq
  linarith

/-- The repaired group is abelian; its exponent divides two. -/
theorem commutative (hsq : D.SquareBound) : ∀ g h : D.K, g * h = h * g :=
  commutative_of_squares (D.all_square_one hsq)

/-- The repaired group has order exactly `2^k`, including the trivial group. -/
theorem card_power_two (hsq : D.SquareBound) : ∃ k : ℕ, Fintype.card D.K = 2 ^ k :=
  card_power_two_of_squares (D.all_square_one hsq)

/-- The resulting commutative group structure has the same multiplication as
the already constructed group. -/
abbrev commGroup (hsq : D.SquareBound) : CommGroup D.K where
  __ := (inferInstance : Group D.K)
  mul_comm := D.commutative hsq

end RepairInput
end LatinRepairCore
