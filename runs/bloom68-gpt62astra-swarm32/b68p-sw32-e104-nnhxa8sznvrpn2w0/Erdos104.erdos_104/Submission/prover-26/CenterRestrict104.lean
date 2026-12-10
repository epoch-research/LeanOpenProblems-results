import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Tactic.LinearCombination

/-!
# Restricting unit-circle centers to a seed field

`Point K` is the coordinate plane, with no metric or Archimedean hypothesis on `K`.
For a subfield `F`, `Based F p` means that both coordinates of `p` lie in `F`.
In a linearly ordered field, three distinct based points on a unit circle force its center
to be based as well (`based_center_of_three_inc`). The proof solves two perpendicular
bisectors without taking square roots. For a finite set `S`, `seedField S` is generated
as a field by the coordinates; `seedRing S` is their finite-type `ℚ`-algebra.
-/

namespace Erdos104.CenterRestrict

/-- The coordinate plane over the scalar type `K`. -/
abbrev Point (K : Type*) := K × K

section Coordinates

variable {R : Type*} [CommRing R]

/-- Squared distance in coordinates. -/
def distSq (p q : Point R) : R := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Incidence of a point `p` with the unit circle centered at `q`. -/
def Inc (p q : Point R) : Prop := distSq p q = 1

/-- Twice the signed area of the triangle with vertices `a, b, c`. -/
def orient (a b c : Point R) : R :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

theorem distSq_comm (p q : Point R) : distSq p q = distSq q p := by unfold distSq; ring

private theorem bisector {a b q : Point R} (h : distSq a q = distSq b q) :
    2 * ((b.1 - a.1) * (q.1 - a.1) + (b.2 - a.2) * (q.2 - a.2)) = distSq b a := by
  unfold distSq at h ⊢
  linear_combination h

/-- Cramer's rule for the two bisectors, before dividing by `2 * orient a b c`. -/
theorem scaled_center {a b c q : Point R}
    (hab : distSq a q = distSq b q) (hac : distSq a q = distSq c q) :
    2 * orient a b c * (q.1 - a.1) = distSq b a * (c.2 - a.2) - distSq c a * (b.2 - a.2) ∧
    2 * orient a b c * (q.2 - a.2) = (b.1 - a.1) * distSq c a - (c.1 - a.1) * distSq b a := by
  rw [← bisector hab, ← bisector hac]
  constructor <;> unfold orient <;> ring

/-- The squared-chord identity `|ab|² |ac|² |bc|² = (2 det)² |qa|²` on a circle.
Over a domain, collinearity therefore forces one of the three squared chords to vanish. -/
theorem chord_product {a b c q : Point R}
    (hab : distSq a q = distSq b q) (hac : distSq a q = distSq c q) :
    distSq b a * distSq c a * distSq b c = (2 * orient a b c) ^ 2 * distSq q a := by
  obtain ⟨hx, hy⟩ := scaled_center hab hac
  calc
    _ = (distSq b a * (c.2 - a.2) - distSq c a * (b.2 - a.2)) ^ 2 +
        ((b.1 - a.1) * distSq c a - (c.1 - a.1) * distSq b a) ^ 2 := by unfold distSq; ring
    _ = _ := by rw [← hx, ← hy]; simp only [mul_pow, distSq, mul_add]

end Coordinates

section Restriction

variable {K : Type*} [Field K] (F : Subfield K)

/-- A point is based over `F` if both coordinates belong to `F`. -/
def Based (p : Point K) : Prop := p.1 ∈ F ∧ p.2 ∈ F

/-- Scalar inclusion of planes, bundled so that it can also be used with `Finset.map`. -/
def castPoint : Point F ↪ Point K :=
  (Function.Embedding.subtype (· ∈ F)).prodMap (Function.Embedding.subtype (· ∈ F))

/-- Read a based point as an actual point of `F × F`. -/
def restrictPoint (p : Point K) (hp : Based F p) : Point F := (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)

@[simp] theorem based_castPoint (p : Point F) : Based F (castPoint F p) := ⟨p.1.2, p.2.2⟩

@[simp] theorem castPoint_restrictPoint (p : Point K) (hp : Based F p) :
    castPoint F (restrictPoint F p hp) = p := rfl

@[simp] theorem restrictPoint_castPoint (p : Point F) :
    restrictPoint F (castPoint F p) (based_castPoint F p) = p := rfl

theorem based_iff_exists_castPoint (p : Point K) : Based F p ↔ ∃ v, castPoint F v = p :=
  ⟨fun hp ↦ ⟨restrictPoint F p hp, rfl⟩, fun ⟨v, hv⟩ ↦ hv ▸ based_castPoint F v⟩

@[simp] theorem restrictPoint_eq_iff {p q : Point K} (hp : Based F p) (hq : Based F q) :
    restrictPoint F p hp = restrictPoint F q hq ↔ p = q := (castPoint F).injective.eq_iff.symm

/-- Restricting a labeled family neither identifies nor separates any labels. -/
theorem injective_restrictPoint_iff {ι : Sort*} (p : ι → Point K) (hp : ∀ i, Based F (p i)) :
    Function.Injective (fun i ↦ restrictPoint F (p i) (hp i)) ↔ Function.Injective p :=
  ⟨fun h _ _ hij ↦ h ((restrictPoint_eq_iff F _ _).2 hij),
   fun h _ _ hij ↦ h ((restrictPoint_eq_iff F _ _).1 hij)⟩

@[simp] theorem coe_distSq (p q : Point F) :
    ((distSq p q : F) : K) = distSq (castPoint F p) (castPoint F q) := rfl

@[simp] theorem coe_distSq_restrictPoint {p q : Point K} (hp : Based F p) (hq : Based F q) :
    ((distSq (restrictPoint F p hp) (restrictPoint F q hq) : F) : K) = distSq p q := rfl

theorem distSq_mem {p q : Point K} (hp : Based F p) (hq : Based F q) : distSq p q ∈ F :=
  (distSq (restrictPoint F p hp) (restrictPoint F q hq)).2

@[simp] theorem inc_castPoint_iff (p q : Point F) :
    Inc (castPoint F p) (castPoint F q) ↔ Inc p q := by
  change (((distSq p q : F) : K) = ((1 : F) : K)) ↔ distSq p q = 1
  exact Subtype.val_injective.eq_iff

@[simp] theorem inc_restrictPoint_iff {p q : Point K} (hp : Based F p) (hq : Based F q) :
    Inc (restrictPoint F p hp) (restrictPoint F q hq) ↔ Inc p q := (inc_castPoint_iff F _ _).symm

/-- Rational transcendence is intrinsic to a value: testing it in the subfield or in
its ambient field gives the same answer. -/
theorem transcendental_coe_iff [CharZero K] (x : F) :
    Transcendental ℚ (x : K) ↔ Transcendental ℚ x :=
  (isAlgebraic_algHom_iff F.subtype.toRatAlgHom F.subtype.injective (a := x)).not

/-- A selected squared distance stays transcendental (or algebraic) after restriction. -/
@[simp] theorem transcendental_distSq_restrictPoint_iff [CharZero K] {p q : Point K}
    (hp : Based F p) (hq : Based F q) :
    Transcendental ℚ (distSq (restrictPoint F p hp) (restrictPoint F q hq)) ↔
      Transcendental ℚ (distSq p q) := (transcendental_coe_iff F _).symm

end Restriction

section Center

variable {K : Type*} [Field K]

/-- The rational bisector formula. Its geometric use below always has nonzero denominator. -/
def circumcenter (a b c : Point K) : Point K :=
  (a.1 + (distSq b a * (c.2 - a.2) - distSq c a * (b.2 - a.2)) / (2 * orient a b c),
   a.2 + ((b.1 - a.1) * distSq c a - (c.1 - a.1) * distSq b a) / (2 * orient a b c))

@[simp] theorem castPoint_circumcenter (F : Subfield K) (a b c : Point F) :
    castPoint F (circumcenter a b c) = circumcenter (castPoint F a) (castPoint F b) (castPoint F c) :=
  rfl

/-- Solve the two bisectors of a noncollinear triple. -/
theorem circumcenter_eq [CharZero K] {a b c q : Point K} (hn : orient a b c ≠ 0)
    (hab : distSq a q = distSq b q) (hac : distSq a q = distSq c q) : circumcenter a b c = q := by
  have hden : 2 * orient a b c ≠ 0 := mul_ne_zero two_ne_zero hn
  have solve {u v n : K} (h : 2 * orient a b c * (v - u) = n) :
      u + n / (2 * orient a b c) = v := by rw [← h, mul_div_cancel_left₀ _ hden, add_sub_cancel]
  obtain ⟨hx, hy⟩ := scaled_center hab hac
  exact Prod.ext (solve hx) (solve hy)

variable [LinearOrder K] [IsStrictOrderedRing K]

@[simp] theorem distSq_eq_zero_iff {p q : Point K} : distSq p q = 0 ↔ p = q := by
  rw [distSq, add_eq_zero_iff_of_nonneg (sq_nonneg (p.1 - q.1)) (sq_nonneg (p.2 - q.2))]
  simp only [sq_eq_zero_iff, sub_eq_zero, Prod.ext_iff]

/-- Three distinct points on a circle in an ordered field are noncollinear. -/
theorem orient_ne_zero_of_equidistant {a b c q : Point K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : distSq a q = distSq b q) (h₂ : distSq a q = distSq c q) : orient a b c ≠ 0 := by
  intro h
  have he := chord_product h₁ h₂
  rw [h, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
  exact mul_ne_zero (mul_ne_zero (distSq_eq_zero_iff.not.mpr hab.symm)
    (distSq_eq_zero_iff.not.mpr hac.symm)) (distSq_eq_zero_iff.not.mpr hbc) he

/-- Recover the actual center; the only distinctness assumptions are on the three points. -/
theorem circumcenter_eq_of_three_inc {a b c q : Point K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : Inc a q) (hb : Inc b q) (hc : Inc c q) : circumcenter a b c = q :=
  circumcenter_eq (orient_ne_zero_of_equidistant hab hac hbc (ha.trans hb.symm) (ha.trans hc.symm))
    (ha.trans hb.symm) (ha.trans hc.symm)

/-- If three distinct points based over `F` lie on a unit circle, its center is based
as well. No assumption about the center's coordinates is needed. -/
theorem based_center_of_three_inc (F : Subfield K) {a b c q : Point K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : Based F a) (hb : Based F b) (hc : Based F c)
    (h₁ : Inc a q) (h₂ : Inc b q) (h₃ : Inc c q) : Based F q := by
  rw [← circumcenter_eq_of_three_inc hab hac hbc h₁ h₂ h₃]
  exact based_castPoint F (circumcenter (restrictPoint F a ha) (restrictPoint F b hb)
    (restrictPoint F c hc))

end Center

section Seeds

variable {K : Type*}

/-- The coordinate set of a finite seed: the union of the two coordinate images. -/
def seedCoords (S : Finset (Point K)) : Set K :=
  Prod.fst '' (S : Set (Point K)) ∪ Prod.snd '' (S : Set (Point K))

/-- Compatibility with taking both images as finsets first. -/
theorem seedCoords_eq_coe [DecidableEq K] (S : Finset (Point K)) :
    seedCoords S = (↑(S.image Prod.fst ∪ S.image Prod.snd) : Set K) := by
  simp only [seedCoords, Finset.coe_union, Finset.coe_image]

theorem seedCoords_finite (S : Finset (Point K)) : (seedCoords S).Finite :=
  (S.finite_toSet.image Prod.fst).union (S.finite_toSet.image Prod.snd)

variable [Field K]

/-- The subfield of the ambient field generated by the seed coordinates. -/
def seedField (S : Finset (Point K)) : Subfield K := Subfield.closure (seedCoords S)

theorem based_seedField_of_mem {S : Finset (Point K)} {p : Point K} (hp : p ∈ S) :
    Based (seedField S) p :=
  ⟨Subfield.subset_closure (Or.inl ⟨p, hp, rfl⟩), Subfield.subset_closure (Or.inr ⟨p, hp, rfl⟩)⟩

/-- The seed field is the *least* subfield over which all the seed points are based. -/
theorem seedField_le_iff (S : Finset (Point K)) (F : Subfield K) :
    seedField S ≤ F ↔ ∀ p ∈ S, Based F p := by
  rw [seedField, Subfield.closure_le]
  constructor
  · intro h p hp
    exact ⟨h (Or.inl ⟨p, hp, rfl⟩), h (Or.inr ⟨p, hp, rfl⟩)⟩
  · rintro h _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact (h p hp).1
    · exact (h p hp).2

theorem based_seedField_center [LinearOrder K] [IsStrictOrderedRing K]
    {S : Finset (Point K)} {a b c q : Point K} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h₁ : Inc a q) (h₂ : Inc b q) (h₃ : Inc c q) :
    Based (seedField S) q :=
  based_center_of_three_inc _ hab hac hbc (based_seedField_of_mem ha) (based_seedField_of_mem hb)
    (based_seedField_of_mem hc) h₁ h₂ h₃

variable [CharZero K]

/-- Over the prime field in characteristic zero, `adjoin` and subfield `closure` agree. -/
theorem ratAdjoin_toSubfield (s : Set K) :
    (IntermediateField.adjoin ℚ s).toSubfield = Subfield.closure s := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_union, sup_eq_right, Subfield.closure_le]
  rintro _ ⟨r, rfl⟩
  exact SubfieldClass.ratCast_mem (Subfield.closure s) r

/-- A subfield closure of finitely many scalars is a finitely generated field extension
of `ℚ`; it need not be a finite-type `ℚ`-algebra. -/
theorem essFiniteType_closure_of_finite {s : Set K} (hs : s.Finite) :
    Algebra.EssFiniteType ℚ (Subfield.closure s) := by
  rw [← ratAdjoin_toSubfield]
  exact IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite hs)

instance seedField_essFiniteType (S : Finset (Point K)) : Algebra.EssFiniteType ℚ (seedField S) :=
  essFiniteType_closure_of_finite (seedCoords_finite S)

/-- The seed field is also finitely generated in the absolute (prime-field) sense. -/
instance seedField_fg (S : Finset (Point K)) : Field.FG (seedField S) :=
  Field.fg_iff_essFiniteType.mpr (Algebra.EssFiniteType.of_comp ℚ _ _)

/-- The `ℚ`-subalgebra of polynomial expressions in the seed coordinates. -/
def seedRing (S : Finset (Point K)) : Subalgebra ℚ K := Algebra.adjoin ℚ (seedCoords S)

instance seedRing_finiteType (S : Finset (Point K)) : Algebra.FiniteType ℚ (seedRing S) :=
  Algebra.FiniteType.adjoin_of_finite (seedCoords_finite S)

/-- Elements of the seed field are precisely the fractions in the finite-type coordinate
algebra, and the denominator can always be taken nonzero. -/
theorem mem_seedField_iff_div {S : Finset (Point K)} {x : K} :
    x ∈ seedField S ↔ ∃ a ∈ seedRing S, ∃ b ∈ seedRing S, b ≠ 0 ∧ x = a / b := by
  rw [seedField, ← ratAdjoin_toSubfield]
  change x ∈ IntermediateField.adjoin ℚ (seedCoords S) ↔ _
  rw [IntermediateField.mem_adjoin_iff_div]
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    by_cases h : b = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simpa [h] using e⟩
    · exact ⟨a, ha, b, hb, h, e⟩
  · rintro ⟨a, ha, b, hb, _, e⟩
    exact ⟨a, ha, b, hb, e⟩

end Seeds

end Erdos104.CenterRestrict
