import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCore

/-!
# Partial Latin squares and finite counting tools

A partial square has an arbitrary total value function and a domain predicate.
Values outside the domain are ignored. Row and column injectivity are required
only for original cells. All three label sets are copies of `X`.
-/
noncomputable section
open scoped BigOperators
namespace LatinRepair
open LatinRepairCore
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [Fintype X] [Nonempty X]

lemma avg_equiv {Z : Type*} [Fintype Z] [Nonempty Z] (e : X ≃ Z) (f : Z → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp e f, Fintype.card_congr e]

lemma mass_equiv {Z : Type*} [Fintype Z] [Nonempty Z] (e : X ≃ Z) (P : Z → Prop) :
    mass (fun x => P (e x)) = mass P := avg_equiv e (fun z => if P z then (1 : ℝ) else 0)

lemma avg_comm {Z : Type*} [Fintype Z] [Nonempty Z] (f : X → Z → ℝ) :
    avg (fun x => avg (f x)) = avg (fun z => avg (fun x => f x z)) := by
  simp only [avg, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (Fintype.card Z : ℝ)]

lemma avg_mass_swap {Z : Type*} [Fintype Z] [Nonempty Z] (P : X → Z → Prop) :
    avg (fun x => mass (P x)) = avg (fun z => mass (fun x => P x z)) :=
  avg_comm (fun x z => if P x z then (1 : ℝ) else 0)

/-- Non-strict finite averaging on a positive-mass subset. In particular this
works when all errors are zero. -/
lemma exists_le_on {P : X → Prop} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    {c : ℝ} (hP : 0 < mass P) (h : avg f ≤ c * mass P) :
    ∃ x, P x ∧ f x ≤ c := by
  obtain ⟨x₀, hx₀⟩ := exists_of_mass_pos hP
  by_contra! hn
  let g : X → ℝ := fun x => if P x then c else 0
  have hg : ∀ x, g x ≤ f x := by
    intro x
    by_cases hx : P x
    · simpa [g, hx] using (hn x hx).le
    · simpa [g, hx] using hf x
  have hlt : avg g < avg f := by
    apply div_lt_div_of_pos_right _ card_pos_real
    apply Finset.sum_lt_sum (fun x _ => hg x)
    exact ⟨x₀, Finset.mem_univ _, by simpa [g, hx₀] using hn x₀ hx₀⟩
  have heq : avg g = c * mass P := by
    rw [mass, ← avg_mul]
    congr 1
    funext x
    dsimp [g]
    split_ifs <;> simp
  linarith

lemma exists_le_of_avg_le {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {c : ℝ}
    (h : avg f ≤ c) : ∃ x, f x ≤ c := by
  obtain ⟨x, _, hx⟩ := exists_le_on (P := fun _ => True) hf
    (by simp) (by simpa using h)
  exact ⟨x, hx⟩

lemma mass_or3_le (P Q R : X → Prop) :
    mass (fun x => P x ∨ Q x ∨ R x) ≤ mass P + mass Q + mass R := by
  have h₁ := mass_or_le P (fun x => Q x ∨ R x)
  have h₂ := mass_or_le Q R
  linarith

lemma mass_or5_le (P Q R S T : X → Prop) :
    mass (fun x => P x ∨ Q x ∨ R x ∨ S x ∨ T x) ≤
      mass P + mass Q + mass R + mass S + mass T := by
  have h₁ := mass_or3_le P Q (fun x => R x ∨ S x ∨ T x)
  have h₂ := mass_or3_le R S T
  linarith

/-- Absolute count of a predicate, with one fixed classical decision instance. -/
def count {Z : Type*} [Fintype Z] (P : Z → Prop) : ℕ := (Finset.univ.filter P).card

lemma count_eq_card (P : X → Prop) : count P = Fintype.card {x // P x} :=
  (Fintype.card_subtype P).symm

lemma mass_le_iff_count (P : X → Prop) (c : ℝ) :
    mass P ≤ c ↔ (count P : ℝ) ≤ c * Fintype.card X := by
  rw [count, mass_eq_card, div_le_iff₀ card_pos_real]

/-- A partial injection on a finite set extends to a permutation. This does not
assert simultaneous row and column completion. -/
lemma exists_perm_extension (P : X → Prop) (f : X → X)
    (hf : ∀ x y, P x → P y → f x = f y → x = y) :
    ∃ π : Equiv.Perm X, ∀ x, P x → π x = f x := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun x : {x // P x} => x.val) (fun x : {x // P x} => f x.val)
    Subtype.val_injective (by
      intro x y hxy
      exact Subtype.ext (hf x y x.property y.property hxy))
  exact ⟨π, fun x hx => hπ ⟨x, hx⟩⟩

lemma mass_triple (P : X → X → X → Prop) :
    mass (fun p : X × (X × X) => P p.1 p.2.1 p.2.2) =
      avg (fun x => avg (fun y => mass (P x y))) := by
  rw [mass_prod (fun x (p : X × X) => P x p.1 p.2)]
  congr 1
  funext x
  exact mass_prod (P x)

lemma mass_tri_perm_first (P : X → X → Prop) (π : X → X → Equiv.Perm X) :
    mass (fun p : X × (X × X) => P p.1 (π p.1 p.2.1 p.2.2)) =
      mass (fun p : X × X => P p.1 p.2) := by
  rw [mass_prod (fun r (p : X × X) => P r (π r p.1 p.2))]
  have h (r : X) : mass (fun p : X × X => P r (π r p.1 p.2)) = mass (P r) := by
    rw [mass_prod (fun s c => P r (π r s c))]
    simp_rw [mass_perm]
    exact avg_const _
  simp_rw [h]
  exact (mass_prod P).symm

lemma mass_tri_perm_second (P : X → X → Prop) (π : X → X → Equiv.Perm X) :
    mass (fun p : X × (X × X) => P p.2.1 (π p.1 p.2.1 p.2.2)) =
      mass (fun p : X × X => P p.1 p.2) := by
  rw [mass_prod (fun r (p : X × X) => P p.1 (π r p.1 p.2))]
  have h (r : X) : mass (fun p : X × X => P p.1 (π r p.1 p.2)) =
      mass (fun p : X × X => P p.1 p.2) := by
    rw [mass_prod (fun s c => P s (π r s c))]
    simp_rw [mass_perm]
    exact (mass_prod P).symm
  simp_rw [h]
  exact avg_const _

/-- A finite partial Latin square; undefined values have no mathematical role. -/
structure PartialLatin (X : Type*) where
  dom : X → X → Prop
  val : X → X → X
  row_injective : ∀ r c d, dom r c → dom r d → val r c = val r d → c = d
  col_injective : ∀ r s c, dom r c → dom s c → val r c = val s c → r = s

namespace PartialLatin
variable (L : PartialLatin X)

/-- The absolute number of original holes. -/
def H : ℕ := count (fun p : X × X => ¬ L.dom p.1 p.2)

/-- Fully defined ordered bad parallelograms: one diagonal is equal and the
other is unequal. There are no implicit missing-cross-cell charges here. -/
def Bad (r s c d : X) : Prop :=
  L.dom r c ∧ L.dom s d ∧ L.dom r d ∧ L.dom s c ∧
    L.val r c = L.val s d ∧ L.val r d ≠ L.val s c

/-- The absolute number of the specified ordered quadruples. -/
def B : ℕ := count (fun p : X × (X × (X × X)) =>
  L.Bad p.1 p.2.1 p.2.2.1 p.2.2.2)

def rowHole (r : X) : ℝ := mass (fun c => ¬ L.dom r c)
def colHole (c : X) : ℝ := mass (fun r => ¬ L.dom r c)
def holeMass : ℝ := mass (fun p : X × X => ¬ L.dom p.1 p.2)

lemma rowHole_nonneg (r : X) : 0 ≤ L.rowHole r := mass_nonneg _
lemma rowHole_le_one (r : X) : L.rowHole r ≤ 1 := mass_le_one _
lemma colHole_nonneg (c : X) : 0 ≤ L.colHole c := mass_nonneg _

lemma mean_rowHole : avg L.rowHole = L.holeMass := (mass_prod _).symm

lemma mean_colHole : avg L.colHole = L.holeMass := by
  unfold colHole mass
  rw [avg_comm]
  exact L.mean_rowHole

lemma holeMass_le {eps : ℝ} (hH : (L.H : ℝ) ≤ eps * (Fintype.card X : ℝ) ^ 2) :
    L.holeMass ≤ eps := by
  apply (mass_le_iff_count (X := X × X) (fun p => ¬ L.dom p.1 p.2) eps).2
  simpa only [H, Fintype.card_prod, Nat.cast_mul, pow_two] using hH

/-- Arbitrary rowwise completion, preserving precisely the defined cells. -/
structure RowCompletion where
  π : X → Equiv.Perm X
  agrees : ∀ r c, L.dom r c → π r c = L.val r c

lemma rowCompletion_exists : Nonempty L.RowCompletion := by
  have h : ∀ r, ∃ π : Equiv.Perm X, ∀ c, L.dom r c → π c = L.val r c := by
    intro r
    exact exists_perm_extension (L.dom r) (L.val r) (L.row_injective r)
  choose π hπ using h
  exact ⟨⟨π, hπ⟩⟩

end PartialLatin
end LatinRepair
