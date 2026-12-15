import Submission.RLargeDef
import Submission.Col

/-!
# Transporting a fibre of `shift`

For `k = D/U` use the real map `x ↦ x / (1 + k*x)`. This is `xU/(U+Dx)`,
but the normalized denominator stays positive even when `U` is negative.
The small parameter `ε` bounds `|k*x|` throughout the block. Keep it
abstract so the length and rounding estimates involve only low degrees.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol.ChangeAux
open Real Finset

/-- The chosen negative remainder makes `shift` exactly a ceiling. -/
lemma shift_ceil (U : ℤ) {r : ℕ} (hr : 0 < r) : shift U r = ⌈(U:ℝ) / r⌉ := by
  have hl := neg_lt_rem U r hr
  have hh := rem_le U r hr
  unfold rem at hl hh
  have hl' : -(r:ℝ) < (U:ℝ) - r * (shift U r:ℝ) := by exact_mod_cast hl
  have hh' : (U:ℝ) - r * (shift U r:ℝ) ≤ 0 := by exact_mod_cast hh
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  symm
  rw [Int.ceil_eq_iff, lt_div_iff₀ hr', div_le_iff₀ hr']
  constructor <;> linarith

/-- For either sign of `U`, the whole interval shares the ceiling at its endpoints. -/
private lemma ceil_between {a b x U : ℝ} {z : ℤ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (hza : ⌈U/a⌉ = z) (hzb : ⌈U/b⌉ = z) : ⌈U/x⌉ = z := by
  have hx := ha.trans_le hax
  have hb := hx.trans_le hxb
  rcases le_total 0 U with h | h
  · exact le_antisymm
      ((Int.ceil_le_ceil (div_le_div_of_nonneg_left h ha hax)).trans hza.le)
      (hzb.ge.trans (Int.ceil_le_ceil (div_le_div_of_nonneg_left h hx hxb)))
  · have h₁ : U/a ≤ U/x := (div_le_div_iff₀ ha hx).mpr (mul_le_mul_of_nonpos_left hax h)
    have h₂ : U/x ≤ U/b := (div_le_div_iff₀ hx hb).mpr (mul_le_mul_of_nonpos_left hxb h)
    exact le_antisymm ((Int.ceil_le_ceil h₂).trans hzb.le) (hza.ge.trans (Int.ceil_le_ceil h₁))

private def move (k x : ℝ) := x / (1 + k*x)

private lemma move_ceil {U D : ℤ} {x : ℝ} (hU : (U:ℝ) ≠ 0) (hx : 0 < x) :
    ⌈(U:ℝ) / move ((D:ℝ)/U) x⌉ = ⌈(U:ℝ)/x⌉ + D := by
  rw [move, div_div_eq_mul_div, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hU,
    add_div, mul_div_cancel_right₀ _ hx.ne', Int.ceil_add_intCast]

/-- The displacement determines how much we need to trim from the block. -/
private lemma displacement {k ε x R : ℝ} (he : ε ≤ 1/10) (hs : |k*x| ≤ ε)
    (hx : 0 ≤ x) (hxR : x ≤ 2*R) : |move k x - x| ≤ 4*(ε*R) := by
  have hd : 1/2 ≤ 1 + k*x := by linarith [(abs_le.mp hs).1]
  have hd' : 0 < 1 + k*x := by linarith
  have h : (move k x - x) * (1 + k*x) = -(k*x)*x := by
    rw [sub_mul, move, div_mul_cancel₀ _ hd'.ne']
    ring
  calc
    _ ≤ |move k x - x| * (1 + k*x) * 2 := by
      linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (move k x - x))]
    _ = |k*x| * x * 2 := by
      rw [← abs_of_pos hd', ← abs_mul, h, abs_mul, abs_neg, abs_of_nonneg hx]
    _ ≤ ε * (2*R) * 2 := by
      have := (abs_nonneg _).trans hs
      gcongr
    _ = _ := by ring

/-- Compare lengths in the direction that gives an upper bound for the old count.
The cross terms cancel exactly, so this works even for very short intervals. -/
private lemma length_bound {k ε u v : ℝ} (he : ε ≤ 1/10)
    (hu : |k*u| ≤ ε) (hv : |k*v| ≤ ε) (huv : u ≤ v) :
    v - u ≤ (1 + 3*ε) * (move k v - move k u) := by
  have he0 := (abs_nonneg _).trans hu
  rw [abs_le] at hu hv
  have hu' : 0 < 1 + k*u := by linarith
  have hv' : 0 < 1 + k*v := by linarith
  have hmono : 0 ≤ move k v - move k u := by
    rw [sub_nonneg, move, move, div_le_div_iff₀ hu' hv']
    linarith
  calc
    _ = ((1 + k*u)*(1 + k*v)) * (move k v - move k u) := by
      rw [move, move, mul_sub, mul_assoc, mul_div_cancel₀ _ hv'.ne',
        mul_comm (1 + k*u) (1 + k*v), mul_assoc, mul_div_cancel₀ _ hu'.ne']
      ring
    _ ≤ (1 + ε)*(1 + ε) * (move k v - move k u) := by gcongr <;> linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hmono

lemma mem_initial {R : ℝ} (hR : 0 < R) {r : ℕ} :
    r ∈ initial R ↔ R < (r:ℝ) ∧ (r:ℝ) ≤ 1.2*R := by
  rw [initial, mem_sdiff, mem_seg, mem_seg]
  constructor
  · rintro ⟨⟨hr, ht⟩, hn⟩
    exact ⟨lt_of_not_ge (fun h ↦ hn ⟨hr, h⟩), ht⟩
  · rintro ⟨hr, ht⟩
    exact ⟨⟨Nat.cast_pos.mp (hR.trans hr), ht⟩, fun h ↦ hr.not_ge h.2⟩

/-- Trim a little more than the maximal displacement to preserve the open left end. -/
def middle (R ε : ℝ) := Icc ⌈R + 5*(ε*R)⌉₊ ⌊1.2*R - 5*(ε*R)⌋₊

private lemma middle_bounds {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) {r : ℕ}
    (hr : r ∈ middle R ε) : R + 5*(ε*R) ≤ (r:ℝ) ∧ (r:ℝ) ≤ 1.2*R - 5*(ε*R) := by
  have hl := Nat.ceil_le.mp (mem_Icc.mp hr).1
  have hr' : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hl
  exact ⟨hl, (Nat.le_floor_iff' (Nat.cast_pos.mp hr').ne').mp (mem_Icc.mp hr).2⟩

lemma middle_subset {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) : middle R ε ⊆ initial R := by
  intro r hr
  have h := middle_bounds hR he hr
  rw [mem_initial hR]
  constructor <;> linarith [mul_pos he hR]

private lemma endpoint {R ε : ℝ} {U D : ℤ} (hR : 0 < R) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hU : (U:ℝ) ≠ 0) (hk : |(D:ℝ)/U| * (2*R) ≤ ε) {r : ℕ} (hr : r ∈ middle R ε) :
    let k := (D:ℝ)/U
    let x := move k r
    |k*r| ≤ ε ∧ R < x ∧ x ≤ 1.2*R ∧ ⌈(U:ℝ)/x⌉ = shift U r + D := by
  obtain ⟨hl, hh⟩ := middle_bounds hR he hr
  have hr0 : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hr2 : (r:ℝ) ≤ 2*R := by linarith [mul_pos he hR]
  have hs : |(D:ℝ)/U*r| ≤ ε := by
    rw [abs_mul, abs_of_pos hr0]
    exact (mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)).trans hk
  have hm := abs_le.mp (displacement he' hs hr0.le hr2)
  refine ⟨hs, by linarith [mul_pos he hR], by linarith [mul_pos he hR], ?_⟩
  rw [shift_ceil U (Nat.cast_pos.mp hr0)]
  exact move_ceil hU hr0

/-- Transport both ends of a fibre, controlling the length and the ceiling at
*every real point* between the new endpoints. -/
private lemma transport {R ε : ℝ} {U D z : ℤ} (hR : 0 < R) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hU : (U:ℝ) ≠ 0) (hk : |(D:ℝ)/U| * (2*R) ≤ ε) {u v : ℕ} (huv : u ≤ v)
    (hu : u ∈ middle R ε) (hv : v ∈ middle R ε) (hzu : shift U u = z) (hzv : shift U v = z) :
    ∃ a b : ℝ, R < a ∧ b ≤ 1.2*R ∧ (v:ℝ) - u ≤ (1 + 3*ε)*(b-a) ∧
      ∀ x : ℝ, a ≤ x → x ≤ b → ⌈(U:ℝ)/x⌉ = z + D := by
  obtain ⟨hsu, hru, _, hcu⟩ := endpoint hR he he' hU hk hu
  obtain ⟨hsv, _, hrv, hcv⟩ := endpoint hR he he' hU hk hv
  rw [hzu] at hcu
  rw [hzv] at hcv
  exact ⟨_, _, hru, hrv, length_bound he' hsu hsv (Nat.cast_le.mpr huv),
    fun _ h₁ h₂ ↦ ceil_between (hR.trans hru) h₁ h₂ hcu hcv⟩

/-- `⌊b⌋ + 1 - ⌈a⌉` gives a lower bound even when the interval is empty:
truncation of the natural subtraction can only increase it. -/
private lemma count_lower {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    b - a - 1 ≤ ((Icc ⌈a⌉₊ ⌊b⌋₊).card:ℝ) := by
  rw [Nat.card_Icc]
  have hn : ⌊b⌋₊ + 1 ≤ ⌊b⌋₊ + 1 - ⌈a⌉₊ + ⌈a⌉₊ := by omega
  have h := (Nat.cast_le (α := ℝ)).mpr hn
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_add] at h
  linarith [Nat.lt_floor_add_one b, Nat.ceil_lt_add_one ha]

private lemma count_upper {s : Finset ℕ} (hs : s.Nonempty) :
    (s.card:ℝ) ≤ (s.max' hs:ℝ) - s.min' hs + 1 := by
  have h : s ⊆ Icc (s.min' hs) (s.max' hs) := fun r hr ↦
    mem_Icc.mpr ⟨s.min'_le _ hr, s.le_max' _ hr⟩
  have ha : s.min' hs ≤ s.max' hs := s.min'_le _ (s.max'_mem hs)
  refine (Nat.cast_le.mpr (card_le_card h)).trans ?_
  rw [Nat.card_Icc, Nat.cast_sub (Nat.le_succ_of_le ha), Nat.cast_succ]
  linarith

lemma initial_bound {R : ℝ} (hR : 0 < R) : ((initial R).card:ℝ) ≤ 1.2*R - R + 1 := by
  rcases (initial R).eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]
    linarith
  have hl := ((mem_initial hR).mp ((initial R).min'_mem h)).1
  have hh := ((mem_initial hR).mp ((initial R).max'_mem h)).2
  linarith [count_upper h]

/-- Cardinality lost in trimming the two ends, including rounding. -/
lemma trim_bound {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ((initial R \ middle R ε).card:ℝ) ≤ 10*(ε*R) + 2 := by
  have hs := middle_subset hR he
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  have hm : 1.2*R - 5*(ε*R) - (R + 5*(ε*R)) - 1 ≤ ((middle R ε).card:ℝ) :=
    count_lower (by positivity) _
  linarith [initial_bound hR]

/-- Take the extrema of the old fibre. Its transported interval supplies a
lower bound for the new fibre; the additive loss is bounded *per fibre*. -/
lemma fibre_count {R ε : ℝ} {U D z : ℤ} (hR : 0 < R) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hU : (U:ℝ) ≠ 0) (hk : |(D:ℝ)/U| * (2*R) ≤ ε) (hz : z ∈ (middle R ε).image (shift U)) :
    (((middle R ε).filter fun r ↦ shift U r = z).card:ℝ) ≤
      (1 + 3*ε) * (((initial R).filter fun r ↦ shift U r - D = z).card:ℝ) + 3 := by
  let S := (middle R ε).filter fun r ↦ shift U r = z
  let T := (initial R).filter fun r ↦ shift U r - D = z
  have h : S.Nonempty := filter_nonempty_iff.mpr (mem_image.mp hz)
  obtain ⟨hu, hzu⟩ := mem_filter.mp (S.min'_mem h)
  obtain ⟨hv, hzv⟩ := mem_filter.mp (S.max'_mem h)
  obtain ⟨a, b, ha, hb, hlen, hc⟩ := transport hR he he' hU hk (S.min'_le _ (S.max'_mem h))
    hu hv hzu hzv
  have hs : Icc ⌈a⌉₊ ⌊b⌋₊ ⊆ T := by
    intro r hr
    have har := Nat.ceil_le.mp (mem_Icc.mp hr).1
    have hr0 := Nat.cast_pos.mp ((hR.trans ha).trans_le har)
    have hrb := (Nat.le_floor_iff' hr0.ne').mp (mem_Icc.mp hr).2
    refine mem_filter.mpr ⟨(mem_initial hR).mpr ⟨ha.trans_le har, hrb.trans hb⟩, ?_⟩
    rw [shift_ceil U hr0, hc r har hrb, add_sub_cancel_right]
  have ht : b - a - 1 ≤ (T.card:ℝ) :=
    (count_lower (hR.trans ha).le b).trans (Nat.cast_le.mpr (card_le_card hs))
  change (S.card:ℝ) ≤ (1 + 3*ε) * (T.card:ℝ) + 3
  have hpos : 0 ≤ 1 + 3*ε := by positivity
  linarith only [he', hlen, count_upper h, mul_le_mul_of_nonneg_left ht hpos]

end E970.RatCol.ChangeAux
