import Submission.Certificate
import Submission.Inversion

/-!
# Rational models and the ordered chamber

`PositiveOrderedCertificate` includes pair injectivity at every cardinality,
including zero, one and two.  `positive_of_circle_homogeneous` is the algebraic
half of a finite Ramsey reduction: a circle-sign homogeneous `(m+1)`-tuple is
translated, inverted at its first point, and shortened to a positive `m`-tuple.
-/

namespace Support.Inversive

/-- Rational coefficient coordinates and actual nonnegative rational lengths. -/
structure RationalModel (ι : Type*) where
  D : ℕ
  x : ι → ℚ
  y : ι → ℚ
  r : ι → ι → ℚ
  D_pos : 0 < D
  squares : ∀ i j, norm (D : ℚ) (x i - x j) (y i - y j) = r i j ^ 2
  nonneg : ∀ i j, 0 ≤ r i j
  injective : Function.Injective (fun i => (x i, y i))

namespace RationalModel

variable {ι κ : Type*}

theorem norm_sub_pos (P : RationalModel ι) {i j : ι} (hij : i ≠ j) :
    0 < norm (P.D : ℚ) (P.x i - P.x j) (P.y i - P.y j) := by
  apply norm_pos (by exact_mod_cast P.D_pos)
  intro h
  have hxy := Prod.mk.inj h
  exact hij (P.injective (Prod.ext (sub_eq_zero.mp hxy.1) (sub_eq_zero.mp hxy.2)))

theorem r_pos (P : RationalModel ι) {i j : ι} (hij : i ≠ j) : 0 < P.r i j := by
  have h := P.norm_sub_pos hij
  rw [P.squares] at h
  have hn := P.nonneg i j
  nlinarith

/-- Relabeling by any injection. -/
def map (P : RationalModel ι) (f : κ ↪ ι) : RationalModel κ where
  D := P.D
  x := P.x ∘ f
  y := P.y ∘ f
  r i j := P.r (f i) (f j)
  D_pos := P.D_pos
  squares i j := P.squares (f i) (f j)
  nonneg i j := P.nonneg (f i) (f j)
  injective := P.injective.comp f.injective

/-- Reflection changes neither the characteristic nor any length. -/
def reflect (P : RationalModel ι) : RationalModel ι where
  D := P.D
  x := P.x
  y i := -P.y i
  r := P.r
  D_pos := P.D_pos
  squares i j := by
    convert P.squares i j using 1
    simp only [norm]
    ring
  nonneg := P.nonneg
  injective := by
    intro i j h
    apply P.injective
    have hxy := Prod.mk.inj h
    exact Prod.ext hxy.1 (neg_inj.mp hxy.2)

/-- Invert at `p` after translating it to zero, retaining only labels different
from `p`.  The formula for lengths has no irrational square root. -/
def invertAt (P : RationalModel ι) (p : ι) (f : κ ↪ ι)
    (hf : ∀ i, f i ≠ p) : RationalModel κ := by
  let X := fun t => P.x t - P.x p
  let Y := fun t => P.y t - P.y p
  let q := fun t => norm (P.D : ℚ) (X t) (Y t)
  let x := fun i => X (f i) / q (f i)
  let y := fun i => Y (f i) / q (f i)
  let r := fun i j => P.r (f i) (f j) / (P.r (f i) p * P.r (f j) p)
  have hs : ∀ i j, norm (P.D : ℚ) (x i - x j) (y i - y j) = r i j ^ 2 := by
    intro i j
    apply distance_invert
      (P.D : ℚ) (X (f i)) (Y (f i)) (X (f j)) (Y (f j))
      (P.r (f i) p) (P.r (f j) p) (P.r (f i) (f j))
      (P.squares (f i) p) (P.squares (f j) p) ?_
      (P.r_pos (hf i)).ne' (P.r_pos (hf j)).ne'
    convert P.squares (f i) (f j) using 1
    simp [X, Y]
  refine
    { D := P.D
      x := x
      y := y
      r := r
      D_pos := P.D_pos
      squares := hs
      nonneg := ?_
      injective := ?_ }
  · intro i j
    exact div_nonneg (P.nonneg _ _)
      (mul_nonneg (P.nonneg _ _) (P.nonneg _ _))
  · intro i j hij
    by_contra hne
    have hr : 0 < r i j := div_pos (P.r_pos (f.injective.ne hne))
      (mul_pos (P.r_pos (hf i)) (P.r_pos (hf j)))
    have hxy := Prod.mk.inj hij
    have hz := hs i j
    rw [hxy.1, hxy.2] at hz
    simp only [sub_self, norm, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hz
    nlinarith

theorem invertAt_orient (P : RationalModel ι) (p : ι) (f : κ ↪ ι)
    (hf : ∀ i, f i ≠ p) (i j k : κ) :
    orient (P.invertAt p f hf).x (P.invertAt p f hf).y i j k =
      weightedCircle (P.D : ℚ) P.x P.y p (f i) (f j) (f k) /
      (norm (P.D : ℚ) (P.x (f i) - P.x p) (P.y (f i) - P.y p) *
       norm (P.D : ℚ) (P.x (f j) - P.x p) (P.y (f j) - P.y p) *
       norm (P.D : ℚ) (P.x (f k) - P.x p) (P.y (f k) - P.y p)) := by
  change orient (fun t => (P.x t - P.x p) /
      norm (P.D : ℚ) (P.x t - P.x p) (P.y t - P.y p))
    (fun t => (P.y t - P.y p) /
      norm (P.D : ℚ) (P.x t - P.x p) (P.y t - P.y p)) (f i) (f j) (f k) = _
  rw [orient_invert _ _ _ p _ _ _ (sub_self _) (sub_self _)
    (P.norm_sub_pos (hf i)).ne' (P.norm_sub_pos (hf j)).ne'
    (P.norm_sub_pos (hf k)).ne', weightedCircle_translate]

theorem invertAt_circle (P : RationalModel ι) (p : ι) (f : κ ↪ ι)
    (hf : ∀ i, f i ≠ p) (i j k l : κ) :
    weightedCircle ((P.invertAt p f hf).D : ℚ)
      (P.invertAt p f hf).x (P.invertAt p f hf).y i j k l =
      -weightedCircle (P.D : ℚ) P.x P.y (f i) (f j) (f k) (f l) /
      (norm (P.D : ℚ) (P.x (f i) - P.x p) (P.y (f i) - P.y p) *
       norm (P.D : ℚ) (P.x (f j) - P.x p) (P.y (f j) - P.y p) *
       norm (P.D : ℚ) (P.x (f k) - P.x p) (P.y (f k) - P.y p) *
       norm (P.D : ℚ) (P.x (f l) - P.x p) (P.y (f l) - P.y p)) := by
  change weightedCircle (P.D : ℚ) (fun t => (P.x t - P.x p) /
      norm (P.D : ℚ) (P.x t - P.x p) (P.y t - P.y p))
    (fun t => (P.y t - P.y p) /
      norm (P.D : ℚ) (P.x t - P.x p) (P.y t - P.y p))
      (f i) (f j) (f k) (f l) = _
  rw [weightedCircle_invert _ _ _ _ _ _ _ (P.norm_sub_pos (hf i)).ne'
    (P.norm_sub_pos (hf j)).ne' (P.norm_sub_pos (hf k)).ne'
    (P.norm_sub_pos (hf l)).ne', weightedCircle_translate]

/-- Reversal of the order, without changing the underlying point set. -/
def reverse {m : ℕ} (P : RationalModel (Fin m)) : RationalModel (Fin m) :=
  P.map ⟨Fin.rev, Fin.rev_injective⟩

end RationalModel

/-- `true` denotes positive sign and `false` denotes negative sign. -/
def HasSign (s : Bool) (z : ℚ) : Prop := if s then 0 < z else z < 0

theorem hasSign_neg (s : Bool) (z : ℚ) : HasSign (!s) (-z) ↔ HasSign s z := by
  cases s <;> simp [HasSign]

theorem hasSign_div {s : Bool} {z d : ℚ} (hz : HasSign s z) (hd : 0 < d) :
    HasSign s (z / d) := by
  cases s
  · exact div_neg_of_neg_of_pos hz hd
  · exact div_pos hz hd

def OrientationSign {m : ℕ} (P : RationalModel (Fin m)) (s : Bool) : Prop :=
  ∀ i j k, i < j → j < k → HasSign s (orient P.x P.y i j k)

def CircleSign {m : ℕ} (P : RationalModel (Fin m)) (s : Bool) : Prop :=
  ∀ i j k l, i < j → j < k → k < l →
    HasSign s (weightedCircle (P.D : ℚ) P.x P.y i j k l)

/-- The positive ordered rational-coefficient certificate, with unrestricted
positive natural characteristic and explicit nonnegative rational lengths. -/
def PositiveOrderedCertificate (m : ℕ) : Prop :=
  ∃ P : RationalModel (Fin m), OrientationSign P true ∧ CircleSign P true

theorem orientationSign_reflect {m : ℕ} {P : RationalModel (Fin m)} {s : Bool}
    (h : OrientationSign P s) : OrientationSign P.reflect (!s) := by
  intro i j k hij hjk
  change HasSign (!s) (orient P.x (fun t => -P.y t) i j k)
  rw [orient_reflect, hasSign_neg]
  exact h i j k hij hjk

theorem circleSign_reflect {m : ℕ} {P : RationalModel (Fin m)} {s : Bool}
    (h : CircleSign P s) : CircleSign P.reflect (!s) := by
  intro i j k l hij hjk hkl
  change HasSign (!s) (weightedCircle (P.D : ℚ) P.x (fun t => -P.y t) i j k l)
  rw [weightedCircle_reflect, hasSign_neg]
  exact h i j k l hij hjk hkl

theorem orientationSign_reverse {m : ℕ} {P : RationalModel (Fin m)} {s : Bool}
    (h : OrientationSign P s) : OrientationSign P.reverse (!s) := by
  intro i j k hij hjk
  change HasSign (!s) (orient P.x P.y i.rev j.rev k.rev)
  rw [orient_reverse P.x P.y k.rev j.rev i.rev, hasSign_neg]
  exact h k.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij)

theorem circleSign_reverse {m : ℕ} {P : RationalModel (Fin m)} {s : Bool}
    (h : CircleSign P s) : CircleSign P.reverse s := by
  intro i j k l hij hjk hkl
  change HasSign s (weightedCircle (P.D : ℚ) P.x P.y i.rev j.rev k.rev l.rev)
  rw [weightedCircle_reverse (P.D : ℚ) P.x P.y l.rev k.rev j.rev i.rev]
  exact h l.rev k.rev j.rev i.rev
    (Fin.rev_lt_rev.mpr hkl) (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij)

/-- The two uniform signs can always be normalized to `(+,+)`. -/
theorem positive_of_uniform_signs {m : ℕ} (P : RationalModel (Fin m))
    (a b : Bool) (ha : OrientationSign P a) (hb : CircleSign P b) :
    PositiveOrderedCertificate m := by
  cases a <;> cases b
  · exact ⟨P.reflect, orientationSign_reflect ha, circleSign_reflect hb⟩
  · exact ⟨P.reverse, orientationSign_reverse ha, circleSign_reverse hb⟩
  · exact ⟨P.reflect.reverse, orientationSign_reverse (orientationSign_reflect ha),
      circleSign_reverse (circleSign_reflect hb)⟩
  · exact ⟨P, ha, hb⟩

/-- An `(m+1)`-point circle-homogeneous rational model gives a positive ordered
`m`-point certificate.  This is a finite algebraic theorem, not an existence
assumption about any arithmetic obstruction. -/
theorem positive_of_circle_homogeneous {m : ℕ} (P : RationalModel (Fin (m + 1)))
    (s : Bool) (h : CircleSign P s) : PositiveOrderedCertificate m := by
  let f : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
  have hf : ∀ i, f i ≠ 0 := fun i => Fin.succ_ne_zero i
  let Q := P.invertAt 0 f hf
  apply positive_of_uniform_signs Q s (!s)
  · intro i j k hij hjk
    rw [RationalModel.invertAt_orient]
    apply hasSign_div (h 0 (f i) (f j) (f k) (Fin.succ_pos i)
      (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjk))
    exact mul_pos (mul_pos (P.norm_sub_pos (hf i)) (P.norm_sub_pos (hf j)))
      (P.norm_sub_pos (hf k))
  · intro i j k l hij hjk hkl
    rw [RationalModel.invertAt_circle]
    apply hasSign_div ((hasSign_neg s _).mpr
      (h (f i) (f j) (f k) (f l) (Fin.succ_lt_succ_iff.mpr hij)
        (Fin.succ_lt_succ_iff.mpr hjk) (Fin.succ_lt_succ_iff.mpr hkl)))
    exact mul_pos (mul_pos (mul_pos (P.norm_sub_pos (hf i))
      (P.norm_sub_pos (hf j))) (P.norm_sub_pos (hf k))) (P.norm_sub_pos (hf l))

/-- Casting an integer certificate supplies a rational model and strict circle
minors; the reduction does not need to discard the small cardinalities. -/
theorem integerCertificate_rational {n : ℕ} (h : IntegerCertificate n) :
    ∃ P : RationalModel (Fin n), ∀ i j k l,
      i < j → j < k → k < l → weightedCircle (P.D : ℚ) P.x P.y i j k l ≠ 0 := by
  obtain ⟨D, x, y, r, hD, hs, hr, hinj, _ha, hb⟩ := h
  let P : RationalModel (Fin n) :=
    { D := D, x i := (x i : ℚ), y i := (y i : ℚ), r i j := (r i j : ℚ),
      D_pos := hD,
      squares := by intro i j; unfold norm; exact_mod_cast hs i j,
      nonneg := by intro i j; exact_mod_cast hr i j,
      injective := by
        intro i j hij
        apply hinj
        have hxy := Prod.mk.inj hij
        exact Prod.ext (by exact_mod_cast hxy.1) (by exact_mod_cast hxy.2) }
  refine ⟨P, ?_⟩
  intro i j k l hij hjk hkl
  have hn := hb i j k l hij.ne (hij.trans hjk).ne ((hij.trans hjk).trans hkl).ne
    hjk.ne (hjk.trans hkl).ne hkl.ne
  change weightedCircle (D : ℚ) (fun t => (x t : ℚ)) (fun t => (y t : ℚ)) i j k l ≠ 0
  dsimp only [weightedCircle] at hn ⊢
  exact_mod_cast hn

end Support.Inversive
