import FormalConjecturesUtil

/-! # Exact recovery of digit midpoints and bounded transformed differences

A numeral is treated linearly as an integer-weighted sum of a finite array of integer digits.
The no-carry uniqueness statement applies also to signed digits. The midpoint and difference
lemmas compare *two pairs* of digit arrays, as used in the number-field digit hue construction.
-/

namespace Erdos66.DigitLift
open Finset

/-- Linear evaluation of a possibly signed digit word, least significant digit first. -/
def val (B : ℤ) {L : ℕ} (c : Fin L → ℤ) : ℤ := ∑ i : Fin L, B ^ (i : ℕ) * c i

@[simp] theorem val_zero (B : ℤ) {L : ℕ} : val B (fun _ : Fin L ↦ 0) = 0 := by simp [val]

theorem val_add (B : ℤ) {L : ℕ} (x y : Fin L → ℤ) :
    val B (fun i ↦ x i + y i) = val B x + val B y := by simp [val, mul_add, sum_add_distrib]

theorem val_sub (B : ℤ) {L : ℕ} (x y : Fin L → ℤ) :
    val B (fun i ↦ x i - y i) = val B x - val B y := by simp [val, mul_sub, sum_sub_distrib]

theorem val_const_mul (B : ℤ) {L : ℕ} (a : ℤ) (x : Fin L → ℤ) :
    val B (fun i ↦ a * x i) = a * val B x := by
  simp [val, Finset.mul_sum, mul_left_comm]

theorem val_succ (B : ℤ) {L : ℕ} (x : Fin (L+1) → ℤ) :
    val B x = x 0 + B * val B (fun i ↦ x i.succ) := by
  rw [val, Fin.sum_univ_succ]
  simp [val, Finset.mul_sum, pow_succ, mul_left_comm, mul_assoc]

/-- A signed digit word with every coefficient strictly between `−B` and `B` cannot evaluate
to zero unless each digit is zero. -/
theorem all_zero_of_val_zero {B : ℤ} (hB : 0 < B) {L : ℕ} (x : Fin L → ℤ)
    (h : ∀ i, |x i| < B) (hx : val B x = 0) : ∀ i, x i = 0 := by
  induction L with
  | zero => exact fun i ↦ i.elim0
  | succ l ih =>
    rw [val_succ] at hx
    have hd : B ∣ x 0 := ⟨-val B (fun i ↦ x i.succ), by linarith⟩
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (h 0)
    have ht : val B (fun i ↦ x i.succ) = 0 := by
      rw [h0, zero_add] at hx
      exact (mul_eq_zero.mp hx).resolve_left (ne_of_gt hB)
    exact Fin.cases h0 (ih (fun i ↦ x i.succ) (fun i ↦ h i.succ) ht)

/-- Signed digits in matching intervals of width `B` are recovered from their values. -/
theorem eq_of_val_eq {B : ℤ} (hB : 0 < B) {L : ℕ} {x y : Fin L → ℤ}
    (h : ∀ i, |x i - y i| < B) (heq : val B x = val B y) : x = y := by
  have h' : val B (fun i ↦ x i - y i) = 0 := by rw [val_sub, heq, sub_self]
  funext i; exact sub_eq_zero.mp (all_zero_of_val_zero hB _ h h' i)

/-- The `n`-th usual natural base-`B` digit of `x`, with zeros above its length. -/
def digit (B x n : ℕ) : ℕ := x / B^n % B

theorem digit_lt {B : ℕ} (hB : 0 < B) (x n : ℕ) : digit B x n < B := Nat.mod_lt _ hB

theorem digit_succ (B x n : ℕ) : digit B x (n+1) = digit B (x/B) n := by
  simp [digit, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

/-- Base expansion for ordinary digits, with a specified padded width `L`. -/
theorem val_digit {B : ℕ} (hB : 0 < B) (L x : ℕ) (hx : x < B^L) :
    val (B:ℤ) (fun i : Fin L ↦ (digit B x (i:ℕ) : ℤ)) = x := by
  induction L generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [val, this]
  | succ l ih =>
    rw [val_succ]
    have hx' : x / B < B^l := (Nat.div_lt_iff_lt_mul hB).2 (by simpa [pow_succ] using hx)
    simp_rw [Fin.val_succ, digit_succ, ih _ hx']
    simp [digit]; exact_mod_cast Nat.mod_add_div x B

/-- For two endpoint pairs whose ordinary digits have equal parity within each pair,
equality of the pairwise sums implies exact equality of all digitwise midpoint sums. -/
theorem digit_sums_eq {B : ℤ} (hB : 0 < B) {L : ℕ} {x y z t : Fin L → ℤ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < B) (hy : ∀ i, 0 ≤ y i ∧ y i < B)
    (hz : ∀ i, 0 ≤ z i ∧ z i < B) (ht : ∀ i, 0 ≤ t i ∧ t i < B)
    (hxy : ∀ i, x i % 2 = y i % 2) (hzt : ∀ i, z i % 2 = t i % 2)
    (hs : val B x + val B y = val B z + val B t) : ∀ i, x i + y i = z i + t i := by
  let M := fun i ↦ (x i + y i)/2
  let N := fun i ↦ (z i + t i)/2
  have hm (i) : 2 * M i = x i + y i := by dsimp [M]; have := hxy i; omega
  have hn (i) : 2 * N i = z i + t i := by dsimp [N]; have := hzt i; omega
  have hs' : val B M = val B N := by
    rw [← val_add, ← val_add, ← funext hm, ← funext hn, val_const_mul, val_const_mul] at hs
    linarith
  have hmn : M = N := eq_of_val_eq hB (fun i ↦ by
    rw [abs_lt]; dsimp [M,N]; have := hx i; have := hy i; have := hz i; have := ht i; omega) hs'
  intro i; rw [← hm, ← hn, hmn]

/-- Points of the same width-`W` floor bin differ by strictly less than `W`. -/
theorem abs_sub_lt_of_ediv_eq {W a b : ℤ} (hW : 0 < W) (h : a / W = b / W) : |a-b| < W := by
  have ha := Int.mul_ediv_add_emod a W
  have hb := Int.mul_ediv_add_emod b W
  rw [h] at ha
  rw [abs_lt]; constructor <;> linarith [Int.emod_lt_of_pos a hW, Int.emod_lt_of_pos b hW,
    Int.emod_nonneg a (ne_of_gt hW), Int.emod_nonneg b (ne_of_gt hW)]

variable {I J : Type*} [Fintype I]

/-- Row application commutes with evaluation of a vector of digit words. -/
theorem val_row {L : ℕ} (B : ℤ) (row : I → ℤ) (x : I → Fin L → ℤ) :
    val B (fun j ↦ ∑ i, row i * x i j) = ∑ i, row i * val B (x i) := by
  unfold val; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `ℓ¹` row control on a dot product of a digit difference. -/
theorem abs_row_sub_le {W : ℤ} (hW : 0 < W) (row x y : I → ℤ)
    (hw : ∀ i, x i / W = y i / W) : |∑ i, row i * (x i-y i)| ≤ (∑ i, |row i|) * W := by
  calc
    _ ≤ ∑ i, |row i * (x i-y i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |row i| * W := by
      apply sum_le_sum; intro i _; rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_lt_of_ediv_eq hW (hw i)).le (abs_nonneg _)
    _ = _ := by rw [sum_mul]

/-- Row transforms of two endpoint differences agree on every digit once their overall
values agree, if the within-pair bin bounds and row norms preclude interdigit carries. -/
theorem digit_rows_eq {L : ℕ} {B W : ℤ} (hB : 0 < B) (hW : 0 < W)
    (a b : I → ℤ) (x y z t : I → Fin L → ℤ)
    (hsmall : ((∑ i, |a i|) + ∑ i, |b i|)*W < B)
    (hxy : ∀ i j, x i j / W = y i j / W) (hzt : ∀ i j, z i j / W = t i j / W)
    (heq : ∑ i, a i * (val B (x i) - val B (y i)) = ∑ i, b i * (val B (z i) - val B (t i))) :
    ∀ j, ∑ i, a i * (x i j - y i j) = ∑ i, b i * (z i j - t i j) := by
  have hv : val B (fun j ↦ ∑ i, a i * (x i j - y i j)) =
      val B (fun j ↦ ∑ i, b i * (z i j - t i j)) := by
    rw [val_row, val_row]; simp_rw [val_sub]; exact heq
  apply congrFun (eq_of_val_eq hB _ hv)
  intro j
  rw [add_mul] at hsmall
  refine (abs_sub _ _).trans_lt (lt_of_le_of_lt (add_le_add ?_ ?_) hsmall)
  · exact abs_row_sub_le hW a (fun i ↦ x i j) (fun i ↦ y i j) (fun i ↦ hxy i j)
  · exact abs_row_sub_le hW b (fun i ↦ z i j) (fun i ↦ t i j) (fun i ↦ hzt i j)

/-- A coordinate of the coarse+parity hue, for base bounded by `W*K` and bin width `W`. -/
def littleHue {K W : ℕ} (hW : 0 < W) (a : ℕ) (ha : a < K*W) : Fin 2 × Fin K :=
  (⟨a % 2, Nat.mod_lt _ (by decide)⟩, ⟨a/W, (Nat.div_lt_iff_lt_mul hW).2 ha⟩)

/-- The hue of a full `I`-indexed array of (shifted) nonnegative integers. The auxiliary
part of the full hue based on finite-field norms is separate. -/
def digitHue (I : Type*) {K W B : ℕ} (hW : 0 < W) (hB : 0 < B) (hBW : B ≤ K*W)
    (L : ℕ) (a : I → ℕ) : I → Fin L → Fin 2 × Fin K := fun i j ↦
  littleHue hW (digit B (a i) (j:ℕ)) ((digit_lt hB _ _).trans_le hBW)

/-- The palette has at most this many words, independent of the sizes of the represented
integers. -/
theorem card_digitHue [DecidableEq I] (K L : ℕ) : Fintype.card (I → Fin L → Fin 2 × Fin K) =
    (2*K)^(L * Fintype.card I) := by simp [pow_mul]

omit [Fintype I] in
/-- Equal digit hues give both within-pair parities and within-pair coarse bins. -/
theorem hue_eq_data {K W B L : ℕ} {hW : 0 < W} {hB : 0 < B} {hBW : B ≤ K*W}
    {x y : I → ℕ} (hxy : digitHue I hW hB hBW L x = digitHue I hW hB hBW L y) (i : I) (j : Fin L) :
    (digit B (x i) (j:ℕ) : ℤ) % 2 = (digit B (y i) (j:ℕ) : ℤ) % 2 ∧
    (digit B (x i) (j:ℕ) : ℤ) / W = (digit B (y i) (j:ℕ) : ℤ) / W := by
  have he := congrFun (congrFun hxy i) j
  constructor
  · exact_mod_cast congrArg (fun h : Fin 2 × Fin K ↦ h.1.val) he
  · exact_mod_cast congrArg (fun h : Fin 2 × Fin K ↦ h.2.val) he

/-- Exact digitwise lifting of simultaneous common midpoint and common scaled-direction
relations, for two colliding hue pairs. The arrays are shifted to be nonnegative; a common
shift preserves both midpoint *equalities* and pair differences. The integer-valued row
matrices `a,b` can represent denominator-cleared division by `2 lam` in a number-field basis.
The directional hypotheses are on the full encoded vectors, the conclusions hold slotwise. -/
theorem hue_digit_lift {K W B L : ℕ} (hW : 0 < W) (hB : 0 < B) (hBW : B ≤ K*W)
    (a b : J → I → ℤ) (x y z t : I → ℕ)
    (hx : ∀ i, x i < B^L) (hy : ∀ i, y i < B^L) (hz : ∀ i, z i < B^L) (ht : ∀ i, t i < B^L)
    (small : ∀ v, ((∑ i, |a v i|) + ∑ i, |b v i|)*(W:ℤ) < B)
    (hxy : digitHue I hW hB hBW L x = digitHue I hW hB hBW L y)
    (hzt : digitHue I hW hB hBW L z = digitHue I hW hB hBW L t)
    (hm : ∀ i, x i + y i = z i + t i)
    (hd : ∀ v, ∑ i, a v i * ((x i:ℤ) - y i) = ∑ i, b v i * ((z i:ℤ)-t i)) :
    (∀ i (j : Fin L), digit B (x i) j + digit B (y i) j = digit B (z i) j + digit B (t i) j) ∧
    ∀ v (j : Fin L), ∑ i, a v i * ((digit B (x i) j:ℤ) - digit B (y i) j) =
      ∑ i, b v i * ((digit B (z i) j:ℤ) - digit B (t i) j) := by
  let D := fun (u : I → ℕ) (i : I) (j : Fin L) ↦ (digit B (u i) (j:ℕ) : ℤ)
  have hpos : (0:ℤ) < B := by exact_mod_cast hB
  have hposW : (0:ℤ) < W := by exact_mod_cast hW
  have hbounded (u i j) : 0 ≤ D u i j ∧ D u i j < B := by
    exact ⟨Int.natCast_nonneg _, by dsimp only [D]; exact_mod_cast (digit_lt hB (u i) (j:ℕ))⟩
  have hdv (u : I → ℕ) (hu : ∀ i, u i < B^L) (i) : val (B:ℤ) (D u i) = (u i:ℤ) :=
    val_digit hB L (u i) (hu i)
  constructor
  · intro i j
    have H := digit_sums_eq hpos (hbounded x i) (hbounded y i) (hbounded z i) (hbounded t i)
      (fun j ↦ (hue_eq_data hxy i j).1) (fun j ↦ (hue_eq_data hzt i j).1)
      (by simpa [hdv x hx, hdv y hy, hdv z hz, hdv t ht] using (show (x i:ℤ)+y i = z i+t i by exact_mod_cast hm i)) j
    dsimp [D] at H; exact_mod_cast H
  · intro v j
    exact digit_rows_eq hpos hposW _ _ (D x) (D y) (D z) (D t) (small v)
      (fun i j ↦ (hue_eq_data hxy i j).2) (fun i j ↦ (hue_eq_data hzt i j).2)
      (by simpa [hdv x hx, hdv y hy, hdv z hz, hdv t ht] using hd v) j

/-- A residue-field evaluation of an integral coordinate vector. No injectivity is assumed
for a single such evaluation. -/
def embedVec (F : Type*) [Field F] (basis : I → F) (u : I → ℤ) : F := ∑ i, (u i : F) * basis i

theorem embedVec_add {F : Type*} [Field F] (e : I → F) (x y : I → ℤ) :
    embedVec F e (fun i ↦ x i + y i) = embedVec F e x + embedVec F e y := by
  simp [embedVec, add_mul, sum_add_distrib]

theorem embedVec_sub {F : Type*} [Field F] (e : I → F) (x y : I → ℤ) :
    embedVec F e (fun i ↦ x i - y i) = embedVec F e x - embedVec F e y := by
  simp [embedVec, sub_mul, sum_sub_distrib]

/-- Convert equality of midpoint sums and scaled integral differences to simultaneous
affine-line parametrizations in a residue field. Hypotheses `ha,hb` express how the
integer transforms act after coordinate evaluation. This is the line used for the hue-
separation argument over the auxiliary finite field. -/
theorem common_line {F : Type*} [Field F] [NeZero (2:F)] (e : I → F)
    (A B : I → (I → ℤ) → ℤ) (d lam μ : F) (hd : d ≠ 0) (hl : lam ≠ 0) (hu : μ ≠ 0)
    (ha : ∀ f, embedVec F e (fun i ↦ A i f) = (d / lam) * embedVec F e f)
    (hb : ∀ f, embedVec F e (fun i ↦ B i f) = (d / μ) * embedVec F e f)
    (x y z t : I → ℤ) (hm : ∀ i, x i + y i = z i + t i)
    (hg : ∀ i, A i (fun r ↦ x r-y r) = B i (fun r ↦ z r-t r)) :
    let w := (embedVec F e x + embedVec F e y)/2
    let g := (embedVec F e x - embedVec F e y)/(2*lam)
    embedVec F e x = w+lam*g ∧ embedVec F e y = w-lam*g ∧
      embedVec F e z = w+μ*g ∧ embedVec F e t = w-μ*g := by
  dsimp only
  have hm' := congrArg (embedVec F e) (funext hm)
  rw [embedVec_add, embedVec_add] at hm'
  have hg' := congrArg (embedVec F e) (funext hg)
  rw [ha, hb, embedVec_sub, embedVec_sub] at hg'
  have hg'' : μ * (embedVec F e x - embedVec F e y) = lam * (embedVec F e z - embedVec F e t) := by
    field_simp at hg'
    linear_combination hg'
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  constructor
  · field_simp; linear_combination -lam * hm' - hg''
  · field_simp; linear_combination -lam * hm' + hg''

end Erdos66.DigitLift
