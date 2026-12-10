import FormalConjecturesUtil

/-! Lower and upper rational enclosures for the width and radial gap of a single register. -/
namespace Back97.Enclose

structure I where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

def In (a : I) (x : ℝ) := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def neg (a : I) : I := ⟨-a.hi, -a.lo⟩
def add (a b : I) : I := ⟨a.lo + b.lo, a.hi + b.hi⟩
def sub (a b : I) := add a (neg b)
private def mulLo (a b : I) := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
def mul (a b : I) : I := ⟨mulLo a b, -mulLo a (neg b)⟩

theorem in_neg {a : I} {x : ℝ} (h : In a x) : In (neg a) (-x) := by
  rcases h with ⟨h1,h2⟩
  simpa [In, neg] using And.intro h2 h1

theorem in_add {a b : I} {x y : ℝ} (h : In a x) (k : In b y) : In (add a b) (x+y) := by
  rcases h with ⟨h1,h2⟩; rcases k with ⟨k1,k2⟩
  simpa [In, add] using And.intro (add_le_add h1 k1) (add_le_add h2 k2)

theorem in_sub {a b : I} {x y : ℝ} (h : In a x) (k : In b y) : In (sub a b) (x-y) := by
  exact in_add h (in_neg k)

private theorem mulLo_le {a b : I} {x y : ℝ} (h : In a x) (k : In b y) : (mulLo a b : ℝ) ≤ x*y := by
  have h1 := h.1; have h2 := h.2; have k1 := k.1; have k2 := k.2
  simp only [mulLo, Rat.cast_min, Rat.cast_mul]
  by_cases hy : 0 ≤ y
  · apply le_trans ?_ (mul_le_mul_of_nonneg_right h1 hy)
    by_cases ha : 0 ≤ (a.lo:ℝ)
    · exact (min_le_left _ _).trans <| (min_le_left _ _).trans <| mul_le_mul_of_nonneg_left k1 ha
    · exact (min_le_left _ _).trans <| (min_le_right _ _).trans <| mul_le_mul_of_nonpos_left k2 (le_of_not_ge ha)
  · apply le_trans ?_ (mul_le_mul_of_nonpos_right h2 (le_of_not_ge hy))
    by_cases ha : 0 ≤ (a.hi:ℝ)
    · exact (min_le_right _ _).trans <| (min_le_left _ _).trans <| mul_le_mul_of_nonneg_left k1 ha
    · exact (min_le_right _ _).trans <| (min_le_right _ _).trans <| mul_le_mul_of_nonpos_left k2 (le_of_not_ge ha)

theorem in_mul {a b : I} {x y : ℝ} (h : In a x) (k : In b y) : In (mul a b) (x*y) := by
  have h' := mulLo_le h (in_neg k)
  exact ⟨mulLo_le h k, by simpa [mul] using neg_le_neg h'⟩

/-- Bounds for `(1+s*x)*(x-X) + y*(y-Y)`, the radial gap divided by `e²`, where `s=e²`. -/
def Gap (s x y X Y : I) : I := add (mul (add ⟨1,1⟩ (mul s x)) (sub x X)) (mul y (sub y Y))
theorem in_gap {s x y X Y : I} {s' x' y' X' Y' : ℝ} (hs : In s s') (hx : In x x') (hy : In y y')
    (hX : In X X') (hY : In Y Y') : In (Gap s x y X Y) ((1+s'*x')*(x'-X')+y'*(y'-Y')) :=
  in_add (in_mul (in_add (show In ⟨1,1⟩ 1 by norm_num [In]) (in_mul hs hx)) (in_sub hx hX))
    (in_mul hy (in_sub hy hY))

def Width (s x y : I) : I := add (mul s (mul x x)) (mul y y)
theorem in_width {s x y : I} {s' x' y' : ℝ} (hs : In s s') (hx : In x x') (hy : In y y') :
    In (Width s x y) (s'*x'^2+y'^2) := by simpa only [Width, pow_two] using in_add (in_mul hs (in_mul hx hx)) (in_mul hy hy)

/-- The enclosures are independent of the value of `e`; all finite hypotheses are cheap rational tests. -/
theorem local_support {Bx By : Fin 9 → I} {x y : Fin 9 → ℝ} {e : ℝ}
    (he : 0 < e) (hs : In ⟨0,1/100000000⟩ (e^2)) (hx : ∀ a, In (Bx a) (x a)) (hy : ∀ a, In (By a) (y a))
    (hG : ∀ a b, a ≠ b → (1/1000000000 : ℚ) < (Gap ⟨0,1/100000000⟩ (Bx a) (By a) (Bx b) (By b)).lo)
    (hW : ∀ a, (Width ⟨0,1/100000000⟩ (Bx a) (By a)).hi < 4) :
    let z : Fin 9 → ℂ := fun a => ⟨1+e^2*x a, e*y a⟩
    (∀ a, ‖z a - 1‖ < 2*e) ∧ (∀ a b, a ≠ b → e^2/10^9 < (star (z a) * (z a - z b)).re) := by
  intro z
  constructor
  · intro a
    have hw := (in_width hs (hx a) (hy a)).2
    have heq : ‖z a - 1‖^2 = e^2 * (e^2*(x a)^2 + (y a)^2) := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
    have hw' : (e^2*(x a)^2+(y a)^2) < 4 := lt_of_le_of_lt hw (by exact_mod_cast hW a)
    have hp := mul_lt_mul_of_pos_left hw' (sq_pos_of_pos he)
    nlinarith [norm_nonneg (z a - 1)]
  · intro a b hab
    have hg := (in_gap hs (hx a) (hy a) (hx b) (hy b)).1
    have hg' : 1/1000000000 < (1+e^2*x a)*(x a-x b)+y a*(y a-y b) := lt_of_lt_of_le (by simpa using (Rat.cast_lt (K := ℝ)).2 (hG a b hab)) hg
    have eq : (star (z a)*(z a-z b)).re = e^2*((1+e^2*x a)*(x a-x b)+y a*(y a-y b)) := by simp [z, Complex.mul_re]; ring
    rw [eq]; linarith only [mul_lt_mul_of_pos_left hg' (sq_pos_of_pos he)]

/-- Fixed, scale-independent enclosing boxes for the four positive/conjugate pairs. -/
def bx : Fin 9 → I :=
  ![⟨0,0⟩, ⟨-0.5502,-0.55⟩, ⟨-0.5502,-0.55⟩, ⟨-0.238,-0.237⟩, ⟨-0.238,-0.237⟩,
    ⟨-0.319,-0.317⟩, ⟨-0.319,-0.317⟩, ⟨-0.00000096,-0.00000094⟩, ⟨-0.00000096,-0.00000094⟩]
def by' : Fin 9 → I :=
  ![⟨0,0⟩, ⟨1,1⟩, ⟨-1,-1⟩, ⟨1/2,1/2⟩, ⟨-1/2,-1/2⟩, ⟨0.655,0.656⟩, ⟨-0.656,-0.655⟩,
    ⟨-0.001,-0.001⟩, ⟨0.001,0.001⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
lemma boxes_gap : ∀ a b, a ≠ b → (1/1000000000 : ℚ) < (Gap ⟨0,1/100000000⟩ (bx a) (by' a) (bx b) (by' b)).lo := by decide +kernel

set_option maxRecDepth 12000 in
lemma boxes_width : ∀ a, (Width ⟨0,1/100000000⟩ (bx a) (by' a)).hi < 4 := by decide +kernel

end Back97.Enclose
