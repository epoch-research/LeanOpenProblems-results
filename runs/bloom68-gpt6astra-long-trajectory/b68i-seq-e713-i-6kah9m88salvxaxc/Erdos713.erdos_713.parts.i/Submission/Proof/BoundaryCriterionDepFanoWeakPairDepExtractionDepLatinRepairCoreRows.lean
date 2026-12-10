import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCoreQuotient
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCoreCounting

/-!
# Repair of weighted row-permutation operations

The hypotheses are only on an indexed family of permutations and real weights.
In particular, no right translations, right identity, or quotient-group
structure are assumed.
-/
noncomputable section
open scoped BigOperators
namespace LatinRepairCore
attribute [local instance] Classical.propDecidable

variable {X : Type*} [Fintype X] [Nonempty X]

/-- Explicit input data for the dimension-free group repair lemma. The mean of
`defect T (T x)` is the normalized associativity-failure count. -/
structure RepairInput (X : Type*) [Fintype X] [Nonempty X] where
  T : X → Equiv.Perm X
  e : X
  w : X → ℝ
  a : ℝ
  eta : ℝ
  eps : ℝ
  a_nonneg : 0 ≤ a
  a_small : a ≤ 1 / 100
  weight_nonneg : ∀ x, 0 ≤ w x
  weight_le_one : ∀ x, w x ≤ 1
  identity_row : T e = 1
  identity_weight : w e ≤ a
  separation : ∀ x y, x ≠ y → 1 - w x - w y ≤ ham (T x) (T y)
  mean_weight : avg w ≤ eps
  mean_assoc : avg (fun x => defect T (T x)) ≤ eta
  budget : eta + eps ≤ a ^ 2

namespace RepairInput
variable (D : RepairInput X)

/-- Good row labels. -/
def Good (x : X) : Prop := defect D.T (D.T x) + D.w x ≤ D.a

lemma good_of_zero (ha : D.a = 0) (x : X) : D.Good x := by
  have havg : avg (fun y => defect D.T (D.T y) + D.w y) ≤ 0 := by
    rw [avg_add]
    have h1 := add_le_add D.mean_assoc D.mean_weight
    have h2 := D.budget
    rw [ha] at h2
    nlinarith
  have hz := eq_zero_of_avg_le_zero (fun y =>
    add_nonneg (defect_nonneg D.T (D.T y)) (D.weight_nonneg y)) havg x
  change defect D.T (D.T x) + D.w x ≤ D.a
  rw [hz, ha]

lemma mass_good : 1 - D.a ≤ mass D.Good := by
  by_cases ha : D.a = 0
  · have hall := D.good_of_zero ha
    have hm : mass D.Good = 1 := by simp [mass, hall]
    rw [hm, ha]
    norm_num
  have hp : 0 < D.a := lt_of_le_of_ne D.a_nonneg (Ne.symm ha)
  have h := mass_gt_le (fun x => add_nonneg (defect_nonneg D.T (D.T x))
    (D.weight_nonneg x)) hp
  have hc : mass D.Good = 1 - mass (fun x => D.a < defect D.T (D.T x) + D.w x) := by
    change mass (fun x => defect D.T (D.T x) + D.w x ≤ D.a) = _
    simpa only [not_lt] using
      mass_compl (fun x => D.a < defect D.T (D.T x) + D.w x)
  rw [avg_add] at h
  have h1 := D.mean_assoc
  have h2 := D.mean_weight
  have h3 := D.budget
  rw [hc]
  nlinarith

lemma good_e : D.Good D.e := by
  simpa [Good, D.identity_row] using D.identity_weight

lemma good_weight {x : X} (hx : D.Good x) : D.w x ≤ D.a := by
  have := defect_nonneg D.T (D.T x)
  unfold Good at hx
  linarith

lemma good_defect {x : X} (hx : D.Good x) : defect D.T (D.T x) ≤ D.a := by
  have := D.weight_nonneg x
  unfold Good at hx
  linarith

/-- Ratios of two good translations; not presumed multiplicatively closed. -/
def Ratio (g : Equiv.Perm X) : Prop :=
  ∃ u v, D.Good u ∧ D.Good v ∧ g = D.T u * (D.T v)⁻¹

lemma ratio_one : D.Ratio 1 :=
  ⟨D.e, D.e, D.good_e, D.good_e, by simp⟩

lemma ratio_inv {g : Equiv.Perm X} (hg : D.Ratio g) : D.Ratio g⁻¹ := by
  rcases hg with ⟨u, v, hu, hv, rfl⟩
  exact ⟨v, u, hv, hu, by simp⟩

lemma ratio_defect {g : Equiv.Perm X} (hg : D.Ratio g) : defect D.T g ≤ 2 * D.a := by
  rcases hg with ⟨u, v, hu, hv, rfl⟩
  have hh := defect_mul_le D.T (D.T u) (D.T v)⁻¹
  rw [defect_inv] at hh
  have h1 := D.good_defect hu
  have h2 := D.good_defect hv
  linarith

lemma ratio_gap {g h : Equiv.Perm X} (hg : D.Ratio g) (hh : D.Ratio h) :
    ham g h ≤ 8 * D.a ∨ 1 - 8 * D.a ≤ ham g h := by
  have hd := defect_gap D.T g h
  have hg' := D.ratio_defect hg
  have hh' := D.ratio_defect hh
  have hr0 := ham_nonneg g h
  have hr1 := ham_le_one g h
  by_cases hr : ham g h ≤ 1 / 2
  · left
    nlinarith [mul_nonneg hr0 (show 0 ≤ 1 / 2 - ham g h by linarith)]
  · right
    nlinarith [mul_nonneg (show 0 ≤ 1 - ham g h by linarith)
      (show 0 ≤ ham g h - 1 / 2 by linarith)]

lemma mass_good_pair (g : Equiv.Perm X) :
    1 - 2 * D.a ≤ mass (fun y => D.Good y ∧ D.Good (g y)) := by
  have hm := mass_and_ge D.Good (fun y => D.Good (g y))
  rw [mass_perm] at hm
  have hg := D.mass_good
  linarith

/-- Approximate closure, obtained by averaging on the admissible labels. -/
lemma ratio_rounding {g h : Equiv.Perm X} (hg : D.Ratio g) (hh : D.Ratio h) :
    ∃ k, D.Ratio k ∧ ham (g * h) k ≤ 5 * D.a := by
  have hE : defect D.T (g * h) ≤ 4 * D.a := by
    have := defect_mul_le D.T g h
    have h1 := D.ratio_defect hg
    have h2 := D.ratio_defect hh
    linarith
  by_cases haz : D.a = 0
  · have hd : ham ((g * h) * D.T D.e) (D.T ((g * h) D.e)) = 0 :=
      eq_zero_of_avg_le_zero (fun y => ham_nonneg ((g * h) * D.T y) (D.T ((g * h) y)))
        (by simpa [haz, defect] using hE) D.e
    refine ⟨D.T ((g * h) D.e) * (D.T D.e)⁻¹,
      ⟨(g * h) D.e, D.e, D.good_of_zero haz _, D.good_e, rfl⟩, ?_⟩
    have heq := ham_mul_right (g * h) (D.T ((g * h) D.e) * (D.T D.e)⁻¹) (D.T D.e)
    simp only [mul_assoc, inv_mul_cancel, mul_one] at heq
    rw [mul_assoc] at hd
    rw [← heq, hd, haz]
    norm_num
  have hP := D.mass_good_pair (g * h)
  have ha := D.a_small
  have hp : 0 < D.a := lt_of_le_of_ne D.a_nonneg (Ne.symm haz)
  have hPpos : 0 < mass (fun y => D.Good y ∧ D.Good ((g * h) y)) := by linarith
  have hstrict : defect D.T (g * h) <
      5 * D.a * mass (fun y => D.Good y ∧ D.Good ((g * h) y)) := by
    have hsmall : 0 < 1 - 10 * D.a := by linarith
    nlinarith [mul_pos hp hsmall,
      mul_nonneg (show 0 ≤ 5 * D.a by linarith)
        (show 0 ≤ mass (fun y => D.Good y ∧ D.Good ((g * h) y)) -
          (1 - 2 * D.a) by linarith)]
  obtain ⟨y, hy, hdy⟩ := exists_le_of_mass (fun y => ham_nonneg ((g * h) * D.T y)
    (D.T ((g * h) y))) hPpos hstrict
  refine ⟨D.T ((g * h) y) * (D.T y)⁻¹,
    ⟨(g * h) y, y, hy.2, hy.1, rfl⟩, ?_⟩
  have hd := ham_mul_right (g * h) (D.T ((g * h) y) * (D.T y)⁻¹) (D.T y)
  simp only [mul_assoc, inv_mul_cancel, mul_one] at hd
  exact hd.symm.trans_le hdy

/-- All hypotheses of the independent gap-quotient construction are proved
from the weighted row-permutation input. -/
def gapSystem : GapSystem X where
  a := D.a
  a_nonneg := D.a_nonneg
  a_small := D.a_small
  carrier := D.Ratio
  one_mem := D.ratio_one
  inv_mem := fun _ hg => D.ratio_inv hg
  gap := fun _ hg _ hh => D.ratio_gap hg hh
  rounding := fun _ hg _ hh => D.ratio_rounding hg hh

/-- The exact repaired group. -/
abbrev K := D.gapSystem.K

/-- Good labels, as a finite type. -/
abbrev Y := {x // D.Good x}

instance : Fintype D.Y := by unfold Y; infer_instance

/-- The translation of a good label is itself a ratio, since `T_e = 1`. -/
def translationRep (x : D.Y) : D.gapSystem.Rep :=
  ⟨D.T x.val, ⟨x.val, D.e, x.property, D.good_e, by simp [D.identity_row]⟩⟩

/-- Canonical embedding into the constructed quotient. -/
def phi (x : D.Y) : D.K := D.gapSystem.classOf (D.translationRep x)

lemma phi_injective : Function.Injective D.phi := by
  intro x y hxy
  have hd : ham (D.T x.val) (D.T y.val) ≤ 8 * D.a :=
    (D.gapSystem.classOf_eq_iff (D.translationRep x) (D.translationRep y)).1 hxy
  apply Subtype.ext
  by_contra hne
  have hs := D.separation x.val y.val hne
  have hx := D.good_weight x.property
  have hy := D.good_weight y.property
  have ha := D.a_small
  linarith

lemma card_good : (1 - D.a) * Fintype.card X ≤ (Fintype.card D.Y : ℝ) := by
  have := mul_le_mul_of_nonneg_right D.mass_good (le_of_lt (card_pos_real (X := X)))
  simpa only [mass_mul_card] using this

lemma card_lower : (1 - D.a) * Fintype.card X ≤ (Fintype.card D.K : ℝ) := by
  have hc : (Fintype.card D.Y : ℝ) ≤ Fintype.card D.K := by
    exact_mod_cast Fintype.card_le_of_injective D.phi D.phi_injective
  exact D.card_good.trans hc

/-- A pointwise sufficient condition for exact multiplication in the repaired group. -/
lemma phi_mul_of_near (x y z : D.Y) (_hz : D.T x.val y.val = z.val)
    (hd : ham (D.T x.val * D.T y.val) (D.T z.val) ≤ 1 / 4) :
    D.phi x * D.phi y = D.phi z := by
  exact D.gapSystem.mul_eq_of_near (D.translationRep x) (D.translationRep y)
    (D.translationRep z) hd

/-- A representative acts correctly at every admissible low-defect label.
This does not assert a pointwise action of quotient classes on `X`. -/
lemma class_mul_phi (g : D.gapSystem.Rep) (y z : D.Y) (_hz : g.val y.val = z.val)
    (hd : ham (g.val * D.T y.val) (D.T z.val) ≤ 1 / 4) :
    D.gapSystem.classOf g * D.phi y = D.phi z := by
  exact D.gapSystem.mul_eq_of_near g (D.translationRep y) (D.translationRep z) hd

/-- Labels at which a representative acts correctly within the good set. -/
def Admissible (g : Equiv.Perm X) (y : X) : Prop :=
  D.Good y ∧ D.Good (g y) ∧ ham (g * D.T y) (D.T (g y)) ≤ 1 / 4

lemma mass_admissible (g : D.gapSystem.Rep) :
    1 - 10 * D.a ≤ mass (D.Admissible g.val) := by
  have hgood := D.mass_good_pair g.val
  have hbad := mass_gt_le (fun y => ham_nonneg (g.val * D.T y) (D.T (g.val y)))
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hE := D.ratio_defect g.property
  have hcomp := mass_compl (fun y => (1 : ℝ) / 4 < ham (g.val * D.T y) (D.T (g.val y)))
  have hinter := mass_and_ge (fun y => D.Good y ∧ D.Good (g.val y))
    (fun y => ham (g.val * D.T y) (D.T (g.val y)) ≤ 1 / 4)
  have heq : mass (fun y => (D.Good y ∧ D.Good (g.val y)) ∧
      ham (g.val * D.T y) (D.T (g.val y)) ≤ 1 / 4) = mass (D.Admissible g.val) := by
    change mass (fun y => (D.Good y ∧ D.Good (g.val y)) ∧
      ham (g.val * D.T y) (D.T (g.val y)) ≤ 1 / 4) =
        mass (fun y => D.Good y ∧ D.Good (g.val y) ∧
          ham (g.val * D.T y) (D.T (g.val y)) ≤ 1 / 4)
    simp only [and_assoc]
  rw [heq] at hinter
  simp only [not_lt] at hcomp
  change (1 / 4) * mass (fun y => 1 / 4 < ham (g.val * D.T y) (D.T (g.val y))) ≤
    defect D.T g.val at hbad
  linarith

/-- Injection of the admissible labels into an exact group-ratio fiber. -/
def admissibleToFiber (g : D.gapSystem.Rep) :
    {y // D.Admissible g.val y} → MulFiber D.phi (D.gapSystem.classOf g) := fun y =>
  ⟨(⟨g.val y.val, y.property.2.1⟩, ⟨y.val, y.property.1⟩),
    (D.class_mul_phi g ⟨y.val, y.property.1⟩ ⟨g.val y.val, y.property.2.1⟩ rfl
      y.property.2.2).symm⟩

lemma admissibleToFiber_injective (g : D.gapSystem.Rep) :
    Function.Injective (D.admissibleToFiber g) := by
  intro x y hxy
  apply Subtype.ext
  exact congrArg (fun z => z.val.2.val) hxy

lemma fiber_lower (h : D.K) :
    (1 - 10 * D.a) * Fintype.card X ≤ (Fintype.card (MulFiber D.phi h) : ℝ) := by
  induction h using Quotient.inductionOn with | h g =>
    have hc := mass_le_card_of_injective (D.admissibleToFiber g)
      (D.admissibleToFiber_injective g)
    have hm := mul_le_mul_of_nonneg_right (D.mass_admissible g)
      (le_of_lt (card_pos_real (X := X)))
    exact hm.trans hc

/-- The dimension-free upper bound, from exact double counting in the group
that has already been constructed. -/
lemma card_upper : (Fintype.card D.K : ℝ) ≤ Fintype.card X / (1 - 10 * D.a) := by
  have hh := card_mul_le_of_fibers D.phi D.fiber_lower
  have hY : (Fintype.card D.Y : ℝ) ≤ Fintype.card X := by
    exact_mod_cast Fintype.card_subtype_le D.Good
  have hY0 : (0 : ℝ) ≤ Fintype.card D.Y := by positivity
  have hq := card_pos_real (X := X)
  have ha := D.a_small
  apply (le_div_iff₀ (by linarith : 0 < 1 - 10 * D.a)).2
  nlinarith [sq_le_sq₀ hY0 hq.le |>.2 hY]

/-- Exactly the pairs whose three relevant labels are good but whose
multiplication equation fails. The existential proof arguments are irrelevant. -/
def BadPair (p : X × X) : Prop :=
  ∃ hx : D.Good p.1, ∃ hy : D.Good p.2, ∃ hz : D.Good (D.T p.1 p.2),
    D.phi ⟨D.T p.1 p.2, hz⟩ ≠ D.phi ⟨p.1, hx⟩ * D.phi ⟨p.2, hy⟩

lemma badPair_high {p : X × X} (hp : D.BadPair p) :
    1 / 4 < ham (D.T p.1 * D.T p.2) (D.T (D.T p.1 p.2)) := by
  rcases hp with ⟨hx, hy, hz, hne⟩
  apply lt_of_not_ge
  intro hd
  exact hne (D.phi_mul_of_near ⟨p.1, hx⟩ ⟨p.2, hy⟩ ⟨D.T p.1 p.2, hz⟩ rfl hd).symm

/-- At most `4 eta` of all pairs are multiplication errors within the good set. -/
lemma mass_badPair : mass D.BadPair ≤ 4 * D.eta := by
  have hm := mass_mono (fun p (hp : D.BadPair p) => D.badPair_high hp)
  have hmark := mass_gt_le
    (fun p : X × X => ham_nonneg (D.T p.1 * D.T p.2) (D.T (D.T p.1 p.2)))
    (by norm_num : (0 : ℝ) < 1 / 4)
  rw [avg_prod (fun x y => ham (D.T x * D.T y) (D.T (D.T x y)))] at hmark
  change (1 / 4) * mass (fun p : X × X =>
    1 / 4 < ham (D.T p.1 * D.T p.2) (D.T (D.T p.1 p.2))) ≤
      avg (fun x => defect D.T (D.T x)) at hmark
  have hE := D.mean_assoc
  linarith

/-- Unnormalized form of the multiplication-error estimate. -/
lemma card_badPair :
    ((Finset.univ.filter D.BadPair).card : ℝ) ≤
      4 * D.eta * (Fintype.card X : ℝ) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right D.mass_badPair
    (le_of_lt (card_pos_real (X := X × X)))
  rw [mass_eq_card, div_mul_cancel₀ _ (card_pos_real (X := X × X)).ne'] at h
  simpa only [Fintype.card_prod, Nat.cast_mul, pow_two, mul_assoc] using h

end RepairInput
end LatinRepairCore
