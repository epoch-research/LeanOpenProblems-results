import Submission.TriCRTFinner

/-! Signed phases in turns, exact cyclic orthogonality, and aggregation of genuine
integer words by their residues. -/
namespace Erdos773.TriCRT
open Finset Complex
open scoped BigOperators ComplexConjugate
noncomputable section

/-- Turns convention. This is `Bias.phase (2*π*t)` with the radian convention. -/
def turn (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*I)
@[simp] theorem turn_zero : turn 0 = 1 := by simp [turn]
@[simp] theorem norm_turn (x : ℝ) : ‖turn x‖ = 1 := norm_exp_ofReal_mul_I _
theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp [turn, mul_add, add_mul, exp_add]
@[simp] theorem conj_turn (x : ℝ) : conj (turn x) = turn (-x) := by
  simp [turn, ← exp_conj, map_ofNat]

theorem turn_int_div (n : ℕ) [NeZero n] (k : ℤ) : turn ((k:ℝ)/n) =
    ZMod.stdAddChar (k : ZMod n) := by
  rw [ZMod.stdAddChar_coe, turn]; congr 1; push_cast; ring

def grid {B : ℕ} (t : ZMod B) : ℝ := (t.val : ℝ)/B

theorem sum_grid (B : ℕ) [NeZero B] (k : ℤ) : (∑ t : ZMod B, turn (grid t * k)) =
    if (B:ℤ) ∣ k then (B:ℂ) else 0 := by
  have H (t : ZMod B) : turn (grid t * k) = ZMod.stdAddChar (t * (k : ZMod B)) := by
    rw [← t.natCast_zmod_val, ← Int.cast_natCast t.val, ← Int.cast_mul, ← turn_int_div]
    simp [grid, div_mul_eq_mul_div]
  simp_rw [H]; rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  by_cases hk : (B:ℤ) ∣ k <;> simp [ZMod.intCast_zmod_eq_zero_iff_dvd, hk]

/-- Quotient detector on a genuine divisible integer; no alias inside one period. -/
theorem detect {s B : ℕ} [NeZero s] [NeZero B] (k : ℤ) (hd : (s:ℤ) ∣ k)
    (hk : k.natAbs < s*B) : (∑ t : ZMod B, turn (-grid t * k / s)) =
      if k=0 then (B:ℂ) else 0 := by
  obtain ⟨z,rfl⟩ := hd
  have hs : (s:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hz (t : ZMod B) : -grid t * (↑((s:ℤ)*z) : ℝ) / s = grid t * (↑(-z) : ℝ) := by
    push_cast; field_simp
  simp_rw [hz]; rw [sum_grid]
  simp only [dvd_neg, mul_eq_zero, Nat.cast_eq_zero, NeZero.ne s, false_or]
  congr 1
  exact propext ⟨fun h => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by
    simpa [Int.natAbs_mul, NeZero.pos s] using hk), fun h => h ▸ dvd_zero _⟩

variable {X Y U V : Type*} [Fintype X] [Fintype U]
/-- Aggregate weights into fibres, without choosing representatives. -/
def collect [DecidableEq Y] (p : X → Y) (f : X → ℂ) (y : Y) := ∑ x, if p x = y then f x else 0

lemma sum_collect [Fintype Y] [DecidableEq Y] (p : X → Y) (f : X → ℂ) (g : Y → ℂ) :
    ∑ y, collect p f y * g y = ∑ x, f x * g (p x) := by
  simp only [collect, sum_mul]; rw [sum_comm]; simp [ite_mul]

lemma collect_prod [DecidableEq Y] [DecidableEq V] (p : X → Y) (q : U → V)
    (f : X → ℂ) (g : U → ℂ) (y : Y) (v : V) :
    collect p f y * collect q g v =
      collect (fun i : X × U => (p i.1,q i.2)) (fun i => f i.1*g i.2) (y,v) := by
  unfold collect
  rw [sum_mul]; simp_rw [mul_sum, Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro u _
  by_cases hx : p x = y <;> by_cases hu : q u = v <;> simp [hx,hu]

/-- Table with the *actual* signed x/s twist, not the quotient of x by s. -/
def table (S : Finset ℤ) (N s : ℕ) (e : ℤˣ) (g : ℤ → ℂ) (θ : ℝ) (r : ZMod s) :=
  (s : ℂ)/N * collect (fun x : S => ((x:ℤ):ZMod s))
    (fun x => g x * turn (-(e:ℤ)*θ*(x:ℤ)/s)) r

def hat (S : Finset ℤ) (N : ℕ) (g : ℤ → ℂ) (ξ : ℝ) := (∑ x ∈ S, g x * turn (-ξ*x)) / N

namespace Row
variable (R : Row)

theorem triangle_full (A : ZMod R.s₁ → ℂ) (B : ZMod R.s₂ → ℂ) (C : ZMod R.s₃ → ℂ) :
    R.triangle A B C = (∑ r : R.Box, (A r.1 * B r.2.1 * C r.2.2) *
      (if R.On r then 1 else 0)) / R.Q := by
  rw [triangle, Fintype.expect_eq_sum_div_card, card_kernel]
  congr 1
  let f (r : R.Box) := A r.1 * B r.2.1 * C r.2.2
  have h := sum_subtype (F := inferInstanceAs (Fintype R.Kernel)) (p := R.On) (univ.filter R.On) (by simp) f
  simpa [sum_filter, f, mul_ite] using h.symm

lemma triangle_scale (A : ZMod R.s₁ → ℂ) (B : ZMod R.s₂ → ℂ) (C : ZMod R.s₃ → ℂ)
    (x y z : ℂ) : R.triangle (fun i => x*A i) (fun i => y*B i) (fun i => z*C i) =
      (x*y*z)*R.triangle A B C := by
  unfold triangle; rw [mul_expect]; apply expect_congr rfl; intros; ring

abbrev Triple (S : Finset ℤ) := S × S × S

def mon {S : Finset ℤ} (f g h : ℤ → ℂ) (x : Triple S) := f x.1*g x.2.1*h x.2.2
abbrev qform {S : Finset ℤ} (p : Triple S) := R.form p.1 p.2.1 p.2.2

theorem triangle_collect (S : Finset ℤ) (f g h : ℤ → ℂ) :
    R.triangle (collect (fun x : S => (↑(x:ℤ) : ZMod R.s₁)) (fun x => f x))
      (collect (fun x : S => (↑(x:ℤ) : ZMod R.s₂)) (fun x => g x))
      (collect (fun x : S => (↑(x:ℤ) : ZMod R.s₃)) (fun x => h x)) =
    (∑ x : Triple S, mon f g h x * (if (R.Q:ℤ) ∣ R.qform x then 1 else 0)) / R.Q := by
  rw [triangle_full]; congr 1
  simp_rw [mul_assoc (collect _ _ _) (collect _ _ _) (collect _ _ _), collect_prod,
    sum_collect, on_intCast, mon, mul_assoc]

end Row
end
end Erdos773.TriCRT
