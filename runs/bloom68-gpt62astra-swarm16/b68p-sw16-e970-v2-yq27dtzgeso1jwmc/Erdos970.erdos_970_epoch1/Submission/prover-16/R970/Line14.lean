import Mathlib

/-!
# Primitive nonvertical lines through integer points

For the geometric-source step of the sampled mesoscopic axes argument. Coordinates
are `(P,t)`, and the integer equation of a line is `b*t = a*P + c`. Only `a/b`,
not necessarily `c/b`, is reduced. The scale `Z` is allowed to be real.
-/
namespace Erdos970.Line14

abbrev Point := ℤ × ℤ

/-- The ordinary embedding of the coordinate pair into the real affine plane. -/
def realPoint (p : Point) : ℝ × ℝ := (p.1, p.2)

/-- `1 ≤ P ≤ 2Z` and `0 ≤ t ≤ P`, including the endpoints. -/
def InBox (Z : ℝ) (p : Point) : Prop :=
  1 ≤ p.1 ∧ (p.1 : ℝ) ≤ 2 * Z ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1

theorem InBox.bounds {Z : ℝ} {p : Point} (h : InBox Z p) :
    (0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Z) ∧ (0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * Z) := by
  obtain ⟨hp, hP, ht, htp⟩ := h
  exact ⟨⟨by exact_mod_cast (show 0 ≤ p.1 by omega), hP⟩,
    ⟨by exact_mod_cast ht, le_trans (by exact_mod_cast htp) hP⟩⟩

/-- Store the canonically reduced rational slope and the integer intercept numerator. -/
@[ext] structure Line where
  slope : ℚ
  c : ℤ
  deriving DecidableEq

namespace Line

def a (L : Line) : ℤ := L.slope.num
def b (L : Line) : ℕ := L.slope.den
def intercept (L : Line) : ℚ := (L.c : ℚ) / L.b
def height (L : Line) : ℕ := max L.b L.a.natAbs
def On (L : Line) (p : Point) : Prop := (L.b : ℤ) * p.2 = L.a * p.1 + L.c

instance (L : Line) (p : Point) : Decidable (L.On p) := decEq _ _

theorem b_pos (L : Line) : 0 < L.b := L.slope.den_pos
theorem reduced (L : Line) : L.a.natAbs.Coprime L.b := L.slope.reduced
theorem slope_eq (L : Line) : L.slope = (L.a : ℚ) / L.b := L.slope.num_div_den.symm
theorem height_pos (L : Line) : 0 < L.height := lt_of_lt_of_le L.b_pos (le_max_left ..)

theorem on_iff_graph (L : Line) (p : Point) :
    L.On p ↔ (p.2 : ℚ) = L.slope * p.1 + L.intercept := by
  rw [L.slope_eq, intercept, div_mul_eq_mul_div, ← add_div,
    eq_div_iff (Nat.cast_ne_zero.mpr L.b_pos.ne')]
  unfold On
  rw [mul_comm (L.b : ℤ)]
  exact_mod_cast Iff.rfl

/-- Computable in either order of the endpoints: `Rat.divInt` reduces the two
signed differences and makes the denominator positive. Use with `p.1 ≠ q.1`. -/
def through (p q : Point) : Line :=
  let s := Rat.divInt (q.2 - p.2) (q.1 - p.1)
  ⟨s, (s.den : ℤ) * p.2 - s.num * p.1⟩

theorem through_left (p q : Point) : (through p q).On p := by
  simp [On, through, a, b]

theorem through_right {p q : Point} (hx : p.1 ≠ q.1) : (through p q).On q := by
  let L := through p q
  have h : L.a * (q.1 - p.1) = (q.2 - p.2) * L.b :=
    (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr L.b_pos.ne')
      (sub_ne_zero.mpr hx.symm)).mp L.slope.num_divInt_den
  have hp : (L.b : ℤ) * p.2 = L.a * p.1 + L.c := through_left p q
  change (L.b : ℤ) * q.2 = L.a * q.1 + L.c
  linear_combination hp - h

theorem sub_eq (L : Line) {p q : Point} (hp : L.On p) (hq : L.On q) :
    (L.b : ℤ) * (q.2 - p.2) = L.a * (q.1 - p.1) := by
  unfold On at hp hq
  linear_combination hq - hp

/-- Uniqueness among lines represented by a reduced slope and this intercept numerator. -/
theorem eq_through (L : Line) {p q : Point} (hx : p.1 ≠ q.1) (hp : L.On p) (hq : L.On q) :
    L = through p q := by
  have hs : L.slope = (through p q).slope := by
    calc
      L.slope = Rat.divInt L.a L.b := L.slope.num_divInt_den.symm
      _ = _ := (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr L.b_pos.ne')
        (sub_ne_zero.mpr hx.symm)).mpr (by linear_combination -(L.sub_eq hp hq))
  apply Line.ext hs
  change L.c = ((through p q).slope.den : ℤ) * p.2 - (through p q).slope.num * p.1
  rw [← hs]
  change L.c = (L.b : ℤ) * p.2 - L.a * p.1
  unfold On at hp
  linear_combination -hp

/-- A determinant test over the integers, in the coordinates used to form the line. -/
theorem through_on_iff_det {p q u : Point} (hx : p.1 ≠ q.1) :
    (through p q).On u ↔ (q.1 - p.1) * (u.2 - p.2) = (q.2 - p.2) * (u.1 - p.1) := by
  let L := through p q
  have hp : L.On p := through_left p q
  have hq := L.sub_eq hp (through_right hx)
  constructor
  · intro hu
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr L.b_pos.ne')
    linear_combination (q.1 - p.1) * (L.sub_eq hp hu) - (u.1 - p.1) * hq
  · intro hd
    change (L.b : ℤ) * u.2 = L.a * u.1 + L.c
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx.symm)
    unfold On at hp
    linear_combination (L.b : ℤ) * hd + (u.1 - p.1) * hq + (q.1 - p.1) * hp

/-- The arithmetic predicate is precisely membership in mathlib's **real affine
line** through the endpoints; this is not restricted to the segment between them. -/
theorem mem_realLine_iff {p q u : Point} (hx : p.1 ≠ q.1) :
    realPoint u ∈ line[ℝ, realPoint p, realPoint q] ↔ (through p q).On u := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq, through_on_iff_det hx]
  constructor
  · rintro ⟨s, hs⟩
    have h₁ := congrArg Prod.fst hs
    have h₂ := congrArg Prod.snd hs
    change s * ((q.1 : ℝ) - p.1) + p.1 = u.1 at h₁
    change s * ((q.2 : ℝ) - p.2) + p.2 = u.2 at h₂
    have hd : ((q.1 : ℝ) - p.1) * ((u.2 : ℝ) - p.2) =
        ((q.2 : ℝ) - p.2) * ((u.1 : ℝ) - p.1) := by
      linear_combination ((q.2 : ℝ) - p.2) * h₁ - ((q.1 : ℝ) - p.1) * h₂
    exact_mod_cast hd
  · intro hd
    have hd' : ((q.1 : ℝ) - p.1) * ((u.2 : ℝ) - p.2) =
        ((q.2 : ℝ) - p.2) * ((u.1 : ℝ) - p.1) := by exact_mod_cast hd
    have hne : (q.1 : ℝ) - p.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.symm)
    let s : ℝ := ((u.1 : ℝ) - p.1) / ((q.1 : ℝ) - p.1)
    have hsx : s * ((q.1 : ℝ) - p.1) = (u.1 : ℝ) - p.1 := div_mul_cancel₀ _ hne
    refine ⟨s, Prod.ext ?_ ?_⟩
    · change s * ((q.1 : ℝ) - p.1) + p.1 = u.1
      linarith only [hsx]
    · change s * ((q.2 : ℝ) - p.2) + p.2 = u.2
      apply mul_left_cancel₀ hne
      linear_combination ((q.2 : ℝ) - p.2) * hsx - hd'

/-- The multiplicative congruence holds even when the denominator is not invertible. -/
theorem point_modEq (L : Line) {p : Point} (hp : L.On p) :
    (L.b : ℤ) * p.2 ≡ L.c [ZMOD p.1] := by
  rw [show (L.b : ℤ) * p.2 = _ from hp, Int.modEq_iff_dvd]
  exact ⟨-L.a, by ring⟩

/-- At a prime abscissa strictly larger than `b`, the denominator is a unit as well. -/
theorem prime_fit (L : Line) {P : ℕ} {t : ℤ} (hP : P.Prime) (hb : L.b < P)
    (h : L.On ((P : ℤ), t)) :
    L.b.Coprime P ∧ (L.b : ℤ) * t ≡ L.c [ZMOD (P : ℤ)] := by
  exact ⟨(hP.coprime_iff_not_dvd.mpr fun d => hb.not_ge (Nat.le_of_dvd L.b_pos d)).symm,
    L.point_modEq h⟩

/-- Interpret a fit literally as the local fraction `c/b` in the prime field. -/
theorem eq_div_of_fit (L : Line) {r : ℕ} [Fact r.Prime] {w : ℤ} (hb : L.b.Coprime r)
    (hw : (L.b : ℤ) * w ≡ L.c [ZMOD (r : ℤ)]) :
    (w : ZMod r) = (L.c : ZMod r) / L.b := by
  have hne : (L.b : ZMod r) ≠ 0 := fun h =>
    (Fact.out : r.Prime).coprime_iff_not_dvd.mp hb.symm ((ZMod.natCast_eq_zero_iff ..).mp h)
  apply (eq_div_iff hne).mpr
  simpa [mul_comm] using (ZMod.intCast_eq_intCast_iff _ _ r).mpr hw

/-- An explicit intercept numerator bound, from just one point in the box. -/
theorem abs_c_le (L : Line) {Z : ℝ} {p : Point} (hp : L.On p) (hbox : InBox Z p) :
    |(L.c : ℝ)| ≤ 2 * Z * (|(L.a : ℝ)| + L.b) := by
  obtain ⟨⟨hP₀, hP⟩, ⟨ht₀, ht⟩⟩ := hbox.bounds
  have he : (L.b : ℝ) * p.2 = (L.a : ℝ) * p.1 + L.c := by
    unfold On at hp
    exact_mod_cast hp
  calc
    |(L.c : ℝ)| = |(L.b : ℝ) * p.2 - (L.a : ℝ) * p.1| := by rw [he]; ring_nf
    _ ≤ |(L.b : ℝ) * p.2| + |(L.a : ℝ) * p.1| := abs_sub _ _
    _ = (L.b : ℝ) * p.2 + |(L.a : ℝ)| * p.1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg ht₀, abs_of_nonneg hP₀]
    _ ≤ (L.b : ℝ) * (2 * Z) + |(L.a : ℝ)| * (2 * Z) := by gcongr
    _ = _ := by ring

/-- The box bound implies the small-source bound of the geometric-source step
(with constant `5` instead of `6`). -/
theorem source_height_le (L : Line) {Z : ℝ} {p : Point} (hp : L.On p) (hbox : InBox Z p) :
    (L.b : ℝ) + |(L.c : ℝ)| / Z ≤ 5 * L.height := by
  have hp₁ : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hbox.1
  have hZ : 0 < Z := by linarith [hbox.2.1]
  have hb : (L.b : ℝ) ≤ L.height := by exact_mod_cast le_max_left L.b L.a.natAbs
  have ha : |(L.a : ℝ)| ≤ L.height := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_right L.b L.a.natAbs
  have hc : |(L.c : ℝ)| / Z ≤ 2 * (|(L.a : ℝ)| + L.b) := (div_le_iff₀ hZ).mpr (by
    calc
      |(L.c : ℝ)| ≤ 2 * Z * (|(L.a : ℝ)| + L.b) := L.abs_c_le hp hbox
      _ = _ := by ring)
  linarith

/-- The reduced slope forces the denominator to divide every horizontal difference. -/
theorem b_dvd_sub (L : Line) {p q : Point} (hp : L.On p) (hq : L.On q) :
    (L.b : ℤ) ∣ q.1 - p.1 := by
  apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := L.a)
  · rw [← L.sub_eq hp hq]
    exact dvd_mul_right ..
  · simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using L.reduced.symm.gcd_eq_one

/-- The signed lattice displacement in units of the primitive vector `(b,a)`. -/
def stepIndex (L : Line) (p q : Point) : ℤ := (q.1 - p.1) / L.b

theorem lattice_step (L : Line) {p q : Point} (hp : L.On p) (hq : L.On q) :
    q.1 - p.1 = (L.b : ℤ) * L.stepIndex p q ∧ q.2 - p.2 = L.a * L.stepIndex p q := by
  have hx : q.1 - p.1 = (L.b : ℤ) * L.stepIndex p q :=
    (Int.mul_ediv_cancel' (L.b_dvd_sub hp hq)).symm
  refine ⟨hx, mul_left_cancel₀ (Int.natCast_ne_zero.mpr L.b_pos.ne') ?_⟩
  rw [L.sub_eq hp hq, hx]
  ring

/-- A displacement of `k` primitive steps uses `height * |k|` space on at
least one of the two axes, regardless of the sign of the slope. -/
theorem height_mul_abs_step_le (L : Line) {Z : ℝ} {p q : Point}
    (hp : L.On p) (hq : L.On q) (hbp : InBox Z p) (hbq : InBox Z q) :
    (L.height : ℝ) * |(L.stepIndex p q : ℝ)| ≤ 2 * Z := by
  have bound {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 2 * Z) (hy : 0 ≤ y ∧ y ≤ 2 * Z) :
      |x - y| ≤ 2 * Z := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ hy.1).trans hx.2, (sub_le_self _ hx.1).trans hy.2⟩
  obtain ⟨hx, hy⟩ := L.lattice_step hp hq
  have hx' : (q.1 : ℝ) - p.1 = (L.b : ℝ) * L.stepIndex p q := by exact_mod_cast hx
  have hy' : (q.2 : ℝ) - p.2 = (L.a : ℝ) * L.stepIndex p q := by exact_mod_cast hy
  rw [height, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, max_mul_of_nonneg _ _ (abs_nonneg _)]
  apply max_le
  · simpa only [hx', abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ L.b from Nat.cast_nonneg _)] using
      bound hbq.bounds.1 hbp.bounds.1
  · simpa only [hy', abs_mul] using bound hbq.bounds.2 hbp.bounds.2

/-- Exact rounded count for any finite collection on the line. No extra
injectivity-of-`P` hypothesis is needed: the line is nonvertical. -/
theorem card_le_floor (L : Line) {Z : ℝ} (S : Finset Point)
    (hon : ∀ p ∈ S, L.On p) (hbox : ∀ p ∈ S, InBox Z p) :
    S.card ≤ 1 + ⌊2 * Z / L.height⌋₊ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨p, hSp, hmin⟩ := S.exists_min_image Prod.fst hS
  let f (q : Point) : ℕ := (L.stepIndex p q).toNat
  have hf {q : Point} (hq : q ∈ S) : (f q : ℤ) = L.stepIndex p q :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr (hmin q hq)) (Int.natCast_nonneg _))
  rw [add_comm, ← Finset.card_range (⌊2 * Z / L.height⌋₊ + 1)]
  apply Finset.card_le_card_of_injOn f
  · intro q hq
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    apply (le_div_iff₀ (show (0 : ℝ) < L.height by exact_mod_cast L.height_pos)).mpr
    have hf' : (f q : ℝ) = (L.stepIndex p q : ℝ) := by exact_mod_cast hf hq
    have hs := L.height_mul_abs_step_le (hon p hSp) (hon q hq) (hbox p hSp) (hbox q hq)
    rwa [← hf', abs_of_nonneg (Nat.cast_nonneg _), mul_comm] at hs
  · intro q hq u hu he
    have he' : L.stepIndex p q = L.stepIndex p u :=
      (hf hq).symm.trans ((congrArg (fun n : ℕ => (n : ℤ)) he).trans (hf hu))
    obtain ⟨hxq, hyq⟩ := L.lattice_step (hon p hSp) (hon q hq)
    obtain ⟨hxu, hyu⟩ := L.lattice_step (hon p hSp) (hon u hu)
    rw [he'] at hxq hyq
    exact Prod.ext (by omega) (by omega)

/-- Real-valued packing bound `1 + 2Z / max(b, |a|)`. -/
theorem card_le (L : Line) {Z : ℝ} (S : Finset Point) (hZ : 0 ≤ Z)
    (hon : ∀ p ∈ S, L.On p) (hbox : ∀ p ∈ S, InBox Z p) :
    (S.card : ℝ) ≤ 1 + 2 * Z / L.height := by
  have h : (S.card : ℝ) ≤ 1 + (⌊2 * Z / L.height⌋₊ : ℝ) := by
    exact_mod_cast L.card_le_floor S hon hbox
  exact h.trans (add_le_add_right (Nat.floor_le (by positivity)) _)

/-- Two matches to a common template `v` force the local rational source to
match at `r`, outside the exact exceptional condition `r ∣ P - P'`. In this
case `b` is automatically invertible mod `r`; no assumption `r > b` is needed. -/
theorem template_fit (L : Line) {p q : Point} {r : ℕ} {w v : ℤ}
    (hr : r.Prime) (hp : L.On p) (hq : L.On q)
    (hm_p : w ≡ p.2 + p.1 * v [ZMOD (r : ℤ)]) (hm_q : w ≡ q.2 + q.1 * v [ZMOD (r : ℤ)])
    (hΔ : ¬ (r : ℤ) ∣ p.1 - q.1) :
    L.b.Coprime r ∧ (L.b : ℤ) * w ≡ L.c [ZMOD (r : ℤ)] := by
  refine ⟨(hr.coprime_iff_not_dvd.mpr (fun d =>
    hΔ ((Int.natCast_dvd_natCast.mpr d).trans (L.b_dvd_sub hq hp)))).symm, ?_⟩
  let m : ℤ := L.a + (L.b : ℤ) * v
  have fit {x : Point} (hx : L.On x) (hm : w ≡ x.2 + x.1 * v [ZMOD (r : ℤ)]) :
      (L.b : ℤ) * w ≡ L.c + x.1 * m [ZMOD (r : ℤ)] := by
    calc
      (L.b : ℤ) * w ≡ (L.b : ℤ) * (x.2 + x.1 * v) [ZMOD (r : ℤ)] := hm.mul_left _
      _ = _ := by dsimp [m]; unfold On at hx; linear_combination hx
  have hf := fit hp hm_p
  have hd : (r : ℤ) ∣ (p.1 - q.1) * m := by
    have he := ((fit hq hm_q).symm.trans hf).dvd
    convert he using 1
    ring
  have hm := ((Nat.prime_iff_prime_int.mp hr).dvd_mul.mp hd).resolve_left hΔ
  exact hf.trans (Int.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right hm _))

end Line
end Erdos970.Line14
