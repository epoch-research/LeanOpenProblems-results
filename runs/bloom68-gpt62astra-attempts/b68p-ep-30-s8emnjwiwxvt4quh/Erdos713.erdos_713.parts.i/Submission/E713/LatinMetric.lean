import Submission.E713.LatinInput

/-! Uniform averages and the normalized bi-invariant Hamming distance used in Latin rounding. -/
namespace E713.LatinRound
open Finset
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def avg (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

lemma avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g := congrArg avg (funext h)

lemma avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

@[simp] lemma avg_const [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, h, mul_div_cancel_left₀, nsmul_eq_mul]

lemma avg_nonneg {f : X → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f := by
  exact div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

@[simp] lemma avg_add (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]

@[simp] lemma avg_scale (a : ℝ) (f : X → ℝ) : avg (fun x => a * f x) = a * avg f := by
  rw [avg, ← mul_sum, avg, mul_div_assoc]

lemma avg_swap (f : X → Y → ℝ) : avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, ← sum_div, div_div]
  rw [sum_comm, mul_comm (Fintype.card Y : ℝ)]

lemma avg_prod (f : X × Y → ℝ) : avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← sum_div, div_div]
  rw [mul_comm (Fintype.card Y : ℝ)]

@[simp] lemma avg_perm (e : Equiv.Perm X) (f : X → ℝ) : avg (fun i => f (e i)) = avg f := by
  simp only [avg, Equiv.sum_comp e f]

lemma exists_le_avg [Nonempty X] (f : X → ℝ) : ∃ i, f i ≤ avg f := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le (s := (univ : Finset X)) (f := f)
    (g := fun _ => avg f) univ_nonempty (by simp [avg, nsmul_eq_mul]; field_simp; rfl)
  exact ⟨i, hi⟩

open Classical in
/-- Indicator of a bad event, as a real number. -/
def bit (p : Prop) : ℝ := if p then 1 else 0

lemma bit_nonneg (p : Prop) : 0 ≤ bit p := by simp [bit]; positivity
@[simp] lemma bit_false : bit False = 0 := by simp [bit]
@[simp] lemma bit_true : bit True = 1 := by simp [bit]
lemma bit_neg (p : Prop) : bit (¬p) = 1 - bit p := by by_cases p <;> simp [bit, *]
lemma not_of_bit_lt {p : Prop} (h : bit p < 1) : ¬p := fun hp => by simp [bit, hp] at h

lemma avg_bit (p : X → Prop) [DecidablePred p] : avg (fun i => bit (p i)) = ((univ.filter p).card : ℝ) / Fintype.card X := by
  rw [avg, natCast_card_filter]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : p x <;> simp [bit, hx]

/-- Markov's inequality phrased using the indicator of the exceptional set. -/
lemma markov {f : X → ℝ} (hf : ∀ i, 0 ≤ f i) {t : ℝ} (_ht : 0 < t) :
    t * avg (fun i => bit (¬ f i ≤ t)) ≤ avg f := by
  rw [← avg_scale]
  apply avg_mono
  intro i
  by_cases hi : f i ≤ t
  · simpa [bit, hi] using hf i
  · simpa [bit, hi] using (le_of_not_ge hi)

variable {Z : Type*}

def miss (x y : Z) : ℝ := bit (x ≠ y)
lemma miss_nonneg (x y : Z) : 0 ≤ miss x y := bit_nonneg _
@[simp] lemma miss_self (x : Z) : miss x x = 0 := by simp [miss]
lemma miss_symm (x y : Z) : miss x y = miss y x := by simp [miss, ne_comm]
lemma miss_triangle (x y z : Z) : miss x z ≤ miss x y + miss y z := by
  by_cases h : x = y
  · simp [h]
  by_cases h' : y = z
  · simp [h']
  by_cases hx : x = z
  · rw [hx, miss_self]; exact add_nonneg (miss_nonneg ..) (miss_nonneg ..)
  · simp [miss, bit, h, h', hx]
@[simp] lemma miss_perm (e : Equiv.Perm Z) (x y : Z) : miss (e x) (e y) = miss x y := by
  simp [miss]

abbrev P (X : Type*) := Equiv.Perm X

/-- Normalized Hamming distance on permutations. -/
def d (g h : P X) : ℝ := avg fun x => miss (g x) (h x)

lemma d_eq_hammingDist [DecidableEq X] (g h : P X) :
    d g h = (hammingDist (fun x => g x) (fun x => h x) : ℝ) / Fintype.card X :=
  avg_bit (fun x => g x ≠ h x)

lemma d_zero_iff [Nonempty X] (g h : P X) : d g h = 0 ↔ g = h := by
  classical
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [d_eq_hammingDist, div_eq_zero_iff, or_iff_left hn, Nat.cast_eq_zero, hammingDist_eq_zero,
    funext_iff, Equiv.ext_iff]

lemma d_nonneg (g h : P X) : 0 ≤ d g h := avg_nonneg fun _ => miss_nonneg ..
@[simp] lemma d_self [Nonempty X] (g : P X) : d g g = 0 := by simp [d]
lemma d_symm (g h : P X) : d g h = d h g := avg_congr fun _ => miss_symm ..
lemma d_tri (g h k : P X) : d g k ≤ d g h + d h k := by
  unfold d
  rw [← avg_add]
  exact avg_mono fun _ => miss_triangle ..

@[simp] lemma d_left (a b c : P X) : d (a*b) (a*c) = d b c := avg_congr fun x => miss_perm a (b x) (c x)
@[simp] lemma d_right (a b c : P X) : d (a*c) (b*c) = d a b := avg_perm c (fun x => miss (a x) (b x))
lemma d_mul (a b c e : P X) : d (a*b) (c*e) ≤ d a c + d b e := by
  simpa using d_tri (a*b) (c*b) (c*e)

@[simp] lemma d_square (g : P X) : d (g*g) 1 = d g g⁻¹ := by
  simpa only [mul_inv_cancel] using d_left g g g⁻¹

/-- Error in commuting two permutations. -/
def cd (a b : P X) := d (a*b) (b*a)

lemma cd_nonneg (a b : P X) : 0 ≤ cd a b := d_nonneg ..
lemma cd_symm (a b : P X) : cd a b = cd b a := d_symm ..
@[simp] lemma cd_one [Nonempty X] (b : P X) : cd 1 b = 0 := by simp [cd]
lemma cd_mul (a b g : P X) : cd (a*b) g ≤ cd a g + cd b g := by
  have h := d_tri (a*(b*g)) (a*(g*b)) ((g*a)*b)
  rw [d_left, ← mul_assoc a g b, d_right] at h
  simpa only [cd, mul_assoc, add_comm] using h
@[simp] lemma cd_inv (a b : P X) : cd a⁻¹ b = cd a b := by
  have h := d_left a (a⁻¹*b) (b*a⁻¹)
  rw [mul_inv_cancel_left, ← mul_assoc a b a⁻¹] at h
  have h' := d_right b (a*b*a⁻¹) a
  rw [inv_mul_cancel_right] at h'
  rw [cd, ← h, ← h', d_symm]
  rfl

lemma cd_bound (a b : P X) :
    cd a b ≤ d a a⁻¹ + d (a⁻¹*b) (a⁻¹*b)⁻¹ + d b b⁻¹ := by
  have h := d_tri (a*b) (a⁻¹*b) (b*a)
  have h' := d_tri (a⁻¹*b) (a⁻¹*b)⁻¹ (b*a)
  rw [d_right] at h
  simp only [mul_inv_rev, inv_inv, d_right] at h'
  rw [d_symm b⁻¹ b] at h'
  simp only [cd, mul_inv_rev, inv_inv]
  linarith

lemma square_bound (g a b : P X) :
    d (g*g) 1 ≤ d a a⁻¹ + cd g a + 2 * d (g*a) b + d b b⁻¹ := by
  have h₁ := d_tri (g*g) ((g*g)*(a*a)) ((g*a)*(g*a))
  have h₂ : d (g*g) ((g*g)*(a*a)) = d a a⁻¹ := by
    simpa [d_symm (1 : P X)] using d_left (g*g) 1 (a*a)
  have h₃ : d ((g*g)*(a*a)) ((g*a)*(g*a)) = cd g a := by
    simpa only [cd, mul_assoc] using (d_left g ((g*a)*a) ((a*g)*a)).trans (d_right _ _ _)
  have h₄ := d_tri (g*g) ((g*a)*(g*a)) (b*b)
  have h₅ := d_tri (g*g) (b*b) 1
  rw [d_square b] at h₅
  linarith [d_mul (g*a) (g*a) b b]

end
end E713.LatinRound
