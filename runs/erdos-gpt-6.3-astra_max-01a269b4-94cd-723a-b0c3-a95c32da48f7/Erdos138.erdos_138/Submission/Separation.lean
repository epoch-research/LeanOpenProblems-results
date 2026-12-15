import Submission.Labels
import Submission.Curvature

/-!
# Separation of the labels along a progression

The coarse box in the label has a second purpose, besides controlling the base color:
three terms in one box lift to **collinear** points, even if the intervening terms leave
the box. Indeed, the integer relation expressing collinearity has coefficients smaller
than the grid resolution. The curvature estimate then precludes three nearby labels.
-/

namespace E138
open Finset Real
noncomputable section

/-- Map the first `b^D` positive integers into a torus of dimension `D`.
We take fractional parts later, when lifting a box to Euclidean space. -/
def embed (D b n : ℕ) : Fin D → ℝ := fun i => (n : ℝ) / (b : ℝ) ^ (i.val+1)

lemma embed_add_mul (D b a t h : ℕ) :
    embed D b (a + t*h) = fun i => embed D b a i + (t : ℝ) * embed D b h i := by
  ext i
  simp only [embed, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]

namespace Separation

variable {D b M k L : ℕ}

/-- The distance is measured between the standard lifts, not modulo `1`. -/
def Far (b : ℕ) (y x : Fin D → ℝ) : Prop :=
  ∃ i, 1 ≤ |Int.fract (y i) - Int.fract (x i)| * (b : ℝ)

lemma int_zero {x : ℝ} (hint : ∃ z : ℤ, x = z) (hx : |x| < 1) : x = 0 := by
  obtain ⟨z, rfl⟩ := hint
  have : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hx)
  rw [this, Int.cast_zero]

lemma lift_eq {u v : ℝ} (hb : 0 < b)
    (he : Int.fract (u * b) = Int.fract (v * b))
    (hc : |Int.fract u - Int.fract v| * b < 1) : Int.fract u = Int.fract v := by
  have h : (Int.fract u - Int.fract v) * b = 0 := by
    apply int_zero
    · obtain ⟨m, hm⟩ := Int.fract_mul_natCast u b
      obtain ⟨n, hn⟩ := Int.fract_mul_natCast v b
      refine ⟨m-n, ?_⟩
      rw [Int.cast_sub]
      linarith
    · rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))

/-- Distinct integers in our interval are separated in at least one coordinate:
if the first `j` digits agree and the next coordinate is closer than `1/b`,
then the first `j+1` digits agree. -/
lemma far_embed {u v : ℕ} (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hu' : u ≤ b^D) (hv' : v ≤ b^D) (hne : u ≠ v) : Far b (embed D b u) (embed D b v) := by
  by_contra! he
  unfold Far at he
  push Not at he
  have eq (j : ℕ) (hj : j ≤ D) :
      Int.fract ((u : ℝ) / b^j) = Int.fract ((v : ℝ) / b^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      apply lift_eq hb _ (he ⟨j, hj⟩)
      dsimp only [embed]
      rw [pow_succ, div_mul_eq_div_div, div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity),
        div_mul_cancel₀ _ (by positivity)]
      exact ih (by omega)
  have hdiv : (u : ℝ) / b^D - (v : ℝ) / b^D = 0 := by
    refine int_zero (Int.fract_eq_fract.mp (eq D le_rfl)) ?_
    have hu1 : (u : ℝ) / b^D ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hu')
    have hv1 : (v : ℝ) / b^D ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hv')
    have hu0 : 0 < (u : ℝ) / b^D := by positivity
    have hv0 : 0 < (v : ℝ) / b^D := by positivity
    rw [abs_lt]
    constructor <;> linarith
  apply hne
  exact_mod_cast (div_left_inj' (by positivity : (b : ℝ)^D ≠ 0)).mp (sub_eq_zero.mp hdiv)

/-! ## Lifting a box -/

def liftPt (L : ℕ) (x : Fin D → ℝ) : Fin D → ℝ := fun i => phase L * Int.fract (x i)

lemma liftPt_map (L : ℕ) (x d : Fin D → ℝ) :
    torusMap d (fun i => phase L * x i) = torusMap d (liftPt L x) := by
  apply torusMap_periodic
  intro i
  refine ⟨(L : ℤ) * ⌊x i⌋, ?_⟩
  unfold liftPt phase Int.fract
  push_cast
  ring

lemma box_small {y x : Fin D → ℝ} (h : box M y = box M x) (i : Fin D) :
    |Int.fract (y i) - Int.fract (x i)| * M < 1 := by
  have h' : ⌊(M : ℝ) * Int.fract (y i)⌋ = ⌊(M : ℝ) * Int.fract (x i)⌋ := congr_fun h i
  have := Int.abs_sub_lt_one_of_floor_eq_floor h'
  rwa [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M), mul_comm] at this

lemma liftPt_small {y x : Fin D → ℝ} (hL : 0 < L) (hM : phase L ≤ (M : ℝ))
    (h : box M y = box M x) (i : Fin D) :
    |liftPt L y i - liftPt L x i| ≤ 1 := by
  unfold liftPt
  rw [← mul_sub, abs_mul, abs_of_nonneg (zero_le_one.trans (phase_one hL)), mul_comm]
  exact (mul_le_mul_of_nonneg_left hM (abs_nonneg _)).trans (box_small h i).le

/-- The error in the three-term linear relation is an integer of absolute value `< 1`. -/
lemma liftPt_line {p q : ℕ} (hpq : p + q < M) (x y z : Fin D → ℝ) (L : ℕ)
    (hy : box M y = box M x) (hz : box M z = box M x)
    (he : ∀ i, p * (y i - x i) + q * (z i - x i) = 0) (i : Fin D) :
    p * (liftPt L y i - liftPt L x i) + q * (liftPt L z i - liftPt L x i) = 0 := by
  let a := Int.fract (y i) - Int.fract (x i)
  let c := Int.fract (z i) - Int.fract (x i)
  have h : (p : ℝ) * a + q * c = 0 := by
    apply int_zero
    · refine ⟨(p : ℤ) * (⌊x i⌋ - ⌊y i⌋) + q * (⌊x i⌋ - ⌊z i⌋), ?_⟩
      unfold a c Int.fract
      push_cast
      linarith [he i]
    · have hM : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      apply lt_of_mul_lt_mul_right _ hM.le
      rw [one_mul]
      calc
        _ ≤ (p : ℝ) * (|a| * M) + q * (|c| * M) := by
          have he' := abs_add_le ((p : ℝ) * a) ((q : ℝ) * c)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] at he'
          linarith [mul_le_mul_of_nonneg_right he' hM.le]
        _ ≤ (p : ℝ) * 1 + q * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (box_small hy i).le (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left (box_small hz i).le (Nat.cast_nonneg _))
        _ < M := by simpa using (show (p : ℝ) + q < M by exact_mod_cast hpq)
  unfold liftPt
  unfold a c at h
  linear_combination phase L * h

lemma floor_bound {u v : ℝ} (h : |⌊u⌋ - ⌊v⌋| ≤ (16 : ℤ)) : |u - v| ≤ 17 := by
  have hreal : |(⌊u⌋ : ℝ) - ⌊v⌋| ≤ 16 := by exact_mod_cast h
  rw [abs_le] at hreal ⊢
  constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u,
    Int.floor_le v, Int.lt_floor_add_one v]

lemma liftPt_close {d y x : Fin D → ℝ} (hb : 0 < b)
    (h : Close 16 (label M b L d y) (label M b L d x)) (j : Fin 3) :
    |torusMap d (liftPt L y) j - torusMap d (liftPt L x) j| ≤ 17 / (b : ℝ)^3 := by
  rw [← liftPt_map, ← liftPt_map, le_div_iff₀' (by positivity),
    ← abs_of_pos (show 0 < (b : ℝ)^3 by positivity), ← abs_mul, mul_sub]
  exact floor_bound (h.2 j)

lemma Far.not_small {x y : Fin D → ℝ} {C : ℝ} (h : Far b y x) (hL : 0 < L)
    (hb : 0 < b) (hCb : 17 * C < (b : ℝ)) :
    ¬ ∀ i, (liftPt L y i - liftPt L x i)^2 ≤ C * (17 / (b : ℝ)^3) := by
  intro he
  obtain ⟨i, hi⟩ := h
  have h₁ : 1 ≤ |liftPt L y i - liftPt L x i| * b := by
    unfold liftPt
    rw [← mul_sub, abs_mul, abs_of_nonneg (zero_le_one.trans (phase_one hL)), mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (phase_one hL) hi
  have h₂ := one_le_pow₀ h₁ (n := 2)
  rw [mul_pow, sq_abs] at h₂
  have h₃ := he i
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h₃
  linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) b), h₃, hCb]

/-- No three terms in a path can have nearly coincident labels. -/
lemma no_triple {d : Fin D → ℝ} {C : ℝ} (hc : Curved d C)
    (hL : 0 < L) (hb : 0 < b) (hCb : 17 * C < (b : ℝ)) (hM : phase L ≤ M)
    (x y z : Fin D → ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p+q < M)
    (he : ∀ i, p * (y i - x i) + q * (z i - x i) = 0)
    (hy : Far b y x) (hz : Far b z x)
    (hy' : Close 16 (label M b L d y) (label M b L d x))
    (hz' : Close 16 (label M b L d z) (label M b L d x)) : False := by
  have h := hc (liftPt L x) (liftPt L y) (liftPt L z) p q (17 / (b : ℝ)^3)
    (by positivity) (by positivity) (liftPt_line hpq x y z L hy'.1 hz'.1 he)
    (liftPt_small hL hM hy'.1) (liftPt_small hL hM hz'.1)
    (liftPt_close hb hy') (liftPt_close hb hz')
  exact h.elim (hy.not_small hL hb hCb) (hz.not_small hL hb hCb)

lemma spread_line {d : Fin D → ℝ} {C : ℝ} (hc : Curved d C)
    (hL : 0 < L) (hb : 0 < b) (hCb : 17 * C < (b : ℝ)) (hM : phase L ≤ M)
    (hk : k < M) (x y : Fin D → ℝ)
    (hsep : ∀ i j : Fin k, i ≠ j → Far b (fun t => x t + i.val * y t)
      (fun t => x t + j.val * y t)) :
    Spread (labels M b L k d x y) := by
  intro v s hs
  by_contra! h
  let e := s.orderEmbOfCardLe (k := 3) h
  let i := e 0
  let j := e 1
  let l := e 2
  have hij : i.val < j.val := e.strictMono (by decide : (0 : Fin 3) < 1)
  have hjl : j.val < l.val := e.strictMono (by decide : (1 : Fin 3) < 2)
  have close (t : Fin 3) := hs (e t) (s.orderEmbOfCardLe_mem _ t)
  let X := fun (a : Fin k) (t : Fin D) => x t + a.val * y t
  refine no_triple hc hL hb hCb hM (X j) (X i) (X l)
    (Nat.sub_pos_of_lt hjl) (Nat.sub_pos_of_lt hij) (by omega) ?_
    (hsep i j (Fin.ne_of_lt hij)) (hsep l j (Fin.ne_of_gt hjl))
    ((close 0).trans (close 1).symm) ((close 2).trans (close 1).symm)
  intro t
  unfold X
  rw [Nat.cast_sub hjl.le, Nat.cast_sub hij.le]
  ring

end Separation

open Separation

/-- Every nonconstant ordinary progression in the specified interval has spread labels. -/
theorem spread_embed {D b M k L : ℕ} {d : Fin D → ℝ} {C : ℝ} (hc : Curved d C)
    (hL : 0 < L) (hb : 0 < b) (hCb : 17 * C < (b : ℝ)) (hM : phase L ≤ M)
    (hk : k < M) {a h : ℕ} (ha : 0 < a) (hh : 0 < h)
    (hmax : ∀ i : Fin k, a + i.val*h ≤ b^D) :
    Spread (labels M b L k d (embed D b a) (embed D b h)) := by
  refine spread_line hc hL hb hCb hM hk _ _ ?_
  intro i j hij
  rw [← embed_add_mul, ← embed_add_mul]
  refine far_embed hb (by omega) (by omega) (hmax i) (hmax j) ?_
  intro heq
  exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_right hh (Nat.add_left_cancel heq)))

end
end E138
