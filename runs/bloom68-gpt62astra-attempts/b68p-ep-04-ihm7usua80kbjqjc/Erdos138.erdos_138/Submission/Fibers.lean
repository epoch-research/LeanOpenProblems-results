import Mathlib

/-!
# Geometry of digit-residue fibers on a finite integer progression

Times are `Fin k` and coordinates are `Fin r`, least significant digit first.
`AP` uses canonical digits; `AP.y_unique` identifies them with any supplied
bounded digit representation (or use `AP.ofDigits`). All divisions and slope
comparisons below are in `ℤ`; we never divide by a time gap.

* `Pair.scale`: the slope agrees across **all** repeated pairs.
* `Row.time_eq`, `Row.fiber_iff`, `Row.digits_eq`: exact AP enumeration and
  affine digits, for `R : Row A` built from just `z` and `2 ≤ (A.fiber z).card`.
* `Row.Q_eq`, `Row.coefficient_scale`, `Row.coefficient_mod_ne_zero`: the
  local quadratic and its leading coefficient, using one common witness pair.
* `AP.joint_card_le_two`, `AP.joint_mod_card_le_two`: multiplicity over `ℤ`
  and over `ZMod ell` at any good prime, respectively.
-/

namespace E138Fibers

variable {k r : ℕ}

/-- The integer represented by a vector (not necessarily of bounded digits). -/
def encode (b : ℤ) (v : Fin r → ℤ) : ℤ := ∑ i, b ^ i.val * v i

/-- Euclidean base-`b` digit, defined also for indices above the chosen width. -/
def digit (b x : ℤ) (i : ℕ) : ℤ := x / b ^ i % b

private theorem digit_sub (b x : ℤ) (hb : 0 < b) (i : ℕ) :
    digit b x i = x / b ^ i - b * (x / b ^ (i+1)) := by
  have he := Int.emod_add_mul_ediv (x / b ^ i) b
  rw [Int.ediv_ediv_of_nonneg (pow_nonneg hb.le i), ← pow_succ] at he
  unfold digit
  linarith

private theorem telescope (b x : ℤ) (hb : 0 < b) (n : ℕ) :
    encode b (fun i : Fin n => digit b x i.val) = x - b ^ n * (x / b ^ n) := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    unfold encode at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, digit_sub b x hb n, pow_succ]
    ring

private theorem encode_succ (b : ℤ) (v : Fin (r+1) → ℤ) :
    encode b v = v 0 + b * encode b (fun i => v i.succ) := by
  simp only [encode, Fin.sum_univ_succ (fun i : Fin (r+1) => b ^ i.val * v i),
    Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Uniqueness of bounded base-`b` representations. -/
theorem encode_inj {b : ℤ} (hb : 0 < b) {v w : Fin r → ℤ}
    (hv : ∀ i, 0 ≤ v i ∧ v i < b) (hw : ∀ i, 0 ≤ w i ∧ w i < b)
    (he : encode b v = encode b w) : v = w := by
  induction r with
  | zero => exact Subsingleton.elim _ _
  | succ r ih =>
    rw [encode_succ b v, encode_succ b w] at he
    have h0 := congrArg (· % b) he
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (hv 0).1 (hv 0).2, Int.emod_eq_of_lt (hw 0).1 (hw 0).2] at h0
    have ht : (fun i : Fin r => v i.succ) = fun i => w i.succ := by
      apply ih (fun i => hv i.succ) (fun i => hw i.succ)
      rw [h0] at he
      exact mul_left_cancel₀ hb.ne' (add_left_cancel he)
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

/-- Input data. For a nonempty encoded progression `ha` is forced by the
nonnegative digits at time zero. No assumptions `r > 0` or `k ≥ 2` are needed. -/
structure AP (k r : ℕ) where
  a : ℤ
  d : ℤ
  b : ℤ
  P : ℤ
  ha : 0 < k → 0 ≤ a
  hd : 0 < d
  hb : 2 ≤ b
  hP : 2 * (k : ℤ) < P
  dvd_base : P ∣ b
  top : a + ((k : ℤ) - 1) * d < b ^ r

namespace AP
variable (A : AP k r)

/-- Value at integer time `t`. -/
def x (t : Fin k) : ℤ := A.a + (t.val : ℤ) * A.d

/-- Canonical vector of length `r`. -/
def y (t : Fin k) (i : Fin r) : ℤ := digit A.b (A.x t) i.val

def F (t : Fin k) (i : Fin r) : ℤ := A.y t i % A.P

def Q (t : Fin k) : ℤ := ∑ i, (A.y t i) ^ 2

theorem base_pos : 0 < A.b := by linarith [A.hb]

theorem x_bounds (t : Fin k) : 0 ≤ A.x t ∧ A.x t < A.b ^ r := by
  have htime : (t.val : ℤ) ≤ (k : ℤ) - 1 := by omega
  exact ⟨add_nonneg (A.ha (Nat.zero_lt_of_lt t.isLt)) (mul_nonneg (by positivity) A.hd.le),
    lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right htime A.hd.le) _) A.top⟩

theorem y_bounds (t : Fin k) (i : Fin r) : 0 ≤ A.y t i ∧ A.y t i < A.b :=
  ⟨Int.emod_nonneg _ A.base_pos.ne', Int.emod_lt_of_pos _ A.base_pos⟩

theorem encode_y (t : Fin k) : encode A.b (A.y t) = A.x t := by
  unfold y
  rw [telescope A.b _ A.base_pos, Int.ediv_eq_zero_of_lt (A.x_bounds t).1 (A.x_bounds t).2]
  simp

theorem y_unique (t : Fin k) {v : Fin r → ℤ} (hv : ∀ i, 0 ≤ v i ∧ v i < A.b)
    (he : encode A.b v = A.x t) : v = A.y t :=
  encode_inj A.base_pos hv (A.y_bounds t) (he.trans (A.encode_y t).symm)

/-- Adapter for externally supplied digits. The start bound is deduced, not
assumed. The `ha` field of `AP` is vacuous for an empty time interval. -/
def ofDigits {a d b P : ℤ} (v : Fin k → Fin r → ℤ)
    (hd : 0 < d) (hb : 2 ≤ b) (hp : 2 * (k : ℤ) < P) (hdiv : P ∣ b)
    (htop : a + ((k : ℤ) - 1) * d < b ^ r)
    (hv : ∀ t i, 0 ≤ v t i ∧ v t i < b)
    (he : ∀ t, encode b (v t) = a + (t.val : ℤ) * d) : AP k r where
  a := a
  d := d
  b := b
  P := P
  ha hk := by
    let t : Fin k := ⟨0,hk⟩
    have h₀ : 0 ≤ encode b (v t) := Finset.sum_nonneg fun i _ =>
      mul_nonneg (pow_nonneg (by omega : 0 ≤ b) _) (hv t i).1
    simpa [he t, t] using h₀
  hd := hd
  hb := hb
  hP := hp
  dvd_base := hdiv
  top := htop

/-- Transport the entire geometry to a supplied digit family by rewriting. -/
theorem eq_y_of_encoded {v : Fin k → Fin r → ℤ}
    (hv : ∀ t i, 0 ≤ v t i ∧ v t i < A.b) (he : ∀ t, encode A.b (v t) = A.x t) :
    v = A.y := funext fun t => A.y_unique t (hv t) (he t)

/-- Incoming carry into column `i`, including the possibly truncated column `r`. -/
def carry (t : Fin k) (i : ℕ) : ℤ :=
  (A.a % A.b ^ i + (t.val : ℤ) * (A.d % A.b ^ i)) / A.b ^ i

/-- Prefix quotient starting at column `i`. -/
def quot (t : Fin k) (i : ℕ) : ℤ := A.x t / A.b ^ i

theorem quot_carry (t : Fin k) (i : ℕ) : A.quot t i =
    A.a / A.b ^ i + (t.val : ℤ) * (A.d / A.b ^ i) + A.carry t i := by
  let B := A.b ^ i
  have hB : 0 < B := pow_pos A.base_pos i
  have hx : A.x t = (A.a % B + t.val * (A.d % B)) + B * (A.a / B + t.val * (A.d / B)) := by
    unfold x
    linear_combination -(Int.emod_add_mul_ediv A.a B) - (t.val : ℤ) * (Int.emod_add_mul_ediv A.d B)
  change A.x t / B = A.a / B + t.val * (A.d / B) + (A.a % B + t.val * (A.d % B)) / B
  rw [hx, Int.add_mul_ediv_left _ _ hB.ne', add_comm]

theorem y_sub (t : Fin k) (i : Fin r) :
    A.y t i = A.quot t i.val - A.b * A.quot t (i.val+1) :=
  digit_sub _ _ A.base_pos _

/-- The canonical digit formula with incoming and outgoing carries. -/
theorem y_carry (t : Fin k) (i : Fin r) : A.y t i =
    digit A.b A.a i.val + (t.val : ℤ) * digit A.b A.d i.val + A.carry t i.val -
      A.b * A.carry t (i.val+1) := by
  rw [A.y_sub, A.quot_carry, A.quot_carry, digit_sub _ _ A.base_pos, digit_sub _ _ A.base_pos]
  ring

theorem quot_top (t : Fin k) : A.quot t r = 0 :=
  Int.ediv_eq_zero_of_lt (A.x_bounds t).1 (A.x_bounds t).2

end AP

/-- Any oriented pair in one residue fiber (not necessarily consecutive). -/
structure Pair {k r : ℕ} (A : AP k r) where
  lo : Fin k
  hi : Fin k
  lt : lo < hi
  same : A.F lo = A.F hi

namespace Pair
variable {A : AP k r} (p q : Pair A)

/-- Time gap. -/
def h : ℤ := (p.hi.val : ℤ) - p.lo.val

/-- Digit displacement. -/
def V (i : Fin r) : ℤ := A.y p.hi i - A.y p.lo i

theorem h_pos : 0 < p.h := by
  have := Fin.lt_def.mp p.lt
  unfold h
  omega

theorem h_lt : p.h < (k : ℤ) := by
  unfold h
  have := p.hi.isLt
  omega

theorem dvd_V (i : Fin r) : A.P ∣ p.V i := Int.modEq_iff_dvd.mp (congrFun p.same i)

theorem V_ne_zero : p.V ≠ 0 := by
  intro hv
  have hyy : A.y p.hi = A.y p.lo := by
    funext i
    exact sub_eq_zero.mp (congrFun hv i)
  have hxx := congrArg (encode A.b) hyy
  rw [A.encode_y, A.encode_y] at hxx
  have hh := mul_pos p.h_pos A.hd
  unfold h at hh
  unfold AP.x at hxx
  linarith only [hxx, hh]

private def D (i : ℕ) := A.quot p.hi i - A.quot p.lo i
private def E (i : ℕ) := A.carry p.hi i - A.carry p.lo i

private theorem D_carry (i : ℕ) : p.D i = p.h * (A.d / A.b ^ i) + p.E i := by
  simp only [D, A.quot_carry, E, h]
  ring

private theorem dvd_D (i : Fin r) : A.P ∣ p.D i.val := by
  have he : p.D i.val = p.V i + A.b * p.D (i.val+1) := by
    unfold D V
    rw [A.y_sub, A.y_sub]
    ring
  rw [he]
  exact dvd_add (p.dvd_V i) (dvd_mul_of_dvd_left A.dvd_base _)

/-- Error of a carry increment relative to its unrounded slope, scaled by `b^i`. -/
private def err (i : ℕ) := A.b ^ i * p.E i - p.h * (A.d % A.b ^ i)

private theorem abs_err_lt (i : ℕ) : |p.err i| < A.b ^ i := by
  let B := A.b ^ i
  have hB : 0 < B := pow_pos A.base_pos _
  let N (t : Fin k) := A.a % B + (t.val : ℤ) * (A.d % B)
  have he : p.err i = N p.lo % B - N p.hi % B := by
    change B * (N p.hi / B - N p.lo / B) - ((p.hi.val : ℤ) - p.lo.val) * (A.d % B) = _
    linear_combination (norm := (dsimp [N]; ring))
      (Int.emod_add_mul_ediv (N p.hi) B) - (Int.emod_add_mul_ediv (N p.lo) B)
  rw [he, abs_lt]
  have hrem (t : Fin k) : 0 ≤ N t % B ∧ N t % B < B :=
    ⟨Int.emod_nonneg _ hB.ne', Int.emod_lt_of_pos _ hB⟩
  change -B < _ ∧ _ < B
  constructor <;> linarith [(hrem p.lo).1, (hrem p.lo).2, (hrem p.hi).1, (hrem p.hi).2]

/-- Clearing the denominator of the two rounding errors leaves a determinant
strictly smaller than the sum of the gaps. -/
private theorem small_det (i : ℕ) : |p.h * q.E i - q.h * p.E i| < p.h + q.h := by
  let B := A.b ^ i
  have hB : 0 < B := pow_pos A.base_pos _
  apply (mul_lt_mul_iff_left₀ hB).mp
  calc
    |p.h * q.E i - q.h * p.E i| * B = |p.h * q.err i - q.h * p.err i| := by
      rw [← abs_of_pos hB, ← abs_mul]
      congr 1
      dsimp [err, B]
      ring
    _ ≤ |p.h * q.err i| + |q.h * p.err i| := abs_sub _ _
    _ = p.h * |q.err i| + q.h * |p.err i| := by
      rw [abs_mul, abs_mul, abs_of_pos p.h_pos, abs_of_pos q.h_pos]
    _ < p.h * B + q.h * B := add_lt_add
      (mul_lt_mul_of_pos_left (q.abs_err_lt i) p.h_pos)
      (mul_lt_mul_of_pos_left (p.abs_err_lt i) q.h_pos)
    _ = (p.h + q.h) * B := by ring

/-- The determinant for quotient increments is the same as for carries. It
vanishes since it is divisible by `P` and smaller than `P` in absolute value.
At the missing top coordinate there is no congruence to use: `quot_top` suffices. -/
private theorem quot_scale (i : ℕ) (hi : i ≤ r) : p.h * q.D i = q.h * p.D i := by
  rcases lt_or_eq_of_le hi with hi | rfl
  · let det := p.h * q.D i - q.h * p.D i
    have hdvd : A.P ∣ det := dvd_sub
      (dvd_mul_of_dvd_right (q.dvd_D ⟨i,hi⟩) _) (dvd_mul_of_dvd_right (p.dvd_D ⟨i,hi⟩) _)
    have he : det = p.h * q.E i - q.h * p.E i := by
      dsimp [det]
      rw [p.D_carry, q.D_carry]
      ring
    have hlt : |det| < A.P := by
      rw [he]
      exact (p.small_det q i).trans (by linarith [p.h_lt, q.h_lt, A.hP])
    exact sub_eq_zero.mp (abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg det)
      hlt ((dvd_abs _ _).mpr hdvd)))
  · simp [D, A.quot_top]

/-- Rigidity: *any two* oriented repeated pairs, even in different fibers, have
exactly the same rational digit slope, expressed without division. -/
theorem scale (i : Fin r) : p.h * q.V i = q.h * p.V i := by
  have hv (w : Pair A) : w.V i = w.D i.val - A.b * w.D (i.val+1) := by
    simp only [V, D, A.y_sub]
    ring
  rw [hv p, hv q]
  linear_combination (p.quot_scale q i.val i.isLt.le) - A.b * (p.quot_scale q (i.val+1) i.isLt)

/-- Interpolation inside one digit box: the indicated integer displacement
lands strictly before the second endpoint and is still a valid digit. -/
private theorem blend_bounds {a c b v h s : ℤ} (ha : 0 ≤ a ∧ a < b)
    (hc : 0 ≤ c ∧ c < b) (hs : 0 < s) (hsh : s < h) (he : h * v = s * (c-a)) :
    0 ≤ a + v ∧ a + v < b := by
  have hh := hs.trans hsh
  have hb : h * (a+v) = (h-s)*a + s*c := by linear_combination he
  constructor
  · apply (mul_nonneg_iff_of_pos_left hh).mp
    rw [hb]
    exact add_nonneg (mul_nonneg (sub_pos.mpr hsh).le ha.1) (mul_nonneg hs.le hc.1)
  · apply (mul_lt_mul_iff_right₀ hh).mp
    calc h * (a+v) = _ := hb
         _ < (h-s)*b + s*b := add_lt_add (mul_lt_mul_of_pos_left ha.2 (sub_pos.mpr hsh))
           (mul_lt_mul_of_pos_left hc.2 hs)
         _ = h*b := by ring

/-- Translate the smaller pair's displacement into the larger pair's fiber.
Boundedness comes from interpolation; exact representation rules out spurious digits. -/
theorem insert_inside (hlt : p.h < q.h) :
    ∃ t : Fin k, q.lo < t ∧ t < q.hi ∧ A.F t = A.F q.lo := by
  have hp := Fin.lt_def.mp p.lt
  have hg := hlt
  unfold h at hg
  let t : Fin k := ⟨q.lo.val + (p.hi.val - p.lo.val), by have := q.hi.isLt; omega⟩
  have ht : (t.val : ℤ) = q.lo.val + p.h := by dsimp [t, h]; omega
  let w (i : Fin r) := A.y q.lo i + p.V i
  have hw (i) : 0 ≤ w i ∧ w i < A.b :=
    blend_bounds (A.y_bounds q.lo i) (A.y_bounds q.hi i) p.h_pos hlt (p.scale q i).symm
  have he : encode A.b w = A.x t := by
    calc
      encode A.b w = encode A.b (A.y q.lo) + (encode A.b (A.y p.hi) - encode A.b (A.y p.lo)) := by
        simp only [w, encode, V, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = A.x t := by simp only [A.encode_y, AP.x, ht, h]; ring
  have hy := A.y_unique t hw he
  refine ⟨t, Fin.lt_def.mpr (by dsimp [t]; omega), Fin.lt_def.mpr (by dsimp [t]; omega), ?_⟩
  funext i
  change A.y t i % A.P = A.y q.lo i % A.P
  rw [← hy]
  symm
  apply Int.modEq_iff_dvd.mpr
  simpa only [w, add_sub_cancel_left] using p.dvd_V i

/-- Consecutive *in the fiber*, not necessarily consecutive integer times. -/
def Consecutive : Prop := ∀ t, p.lo < t → t < p.hi → A.F t ≠ A.F p.lo

theorem h_le_of_consecutive (hp : p.Consecutive) : p.h ≤ q.h := by
  by_contra! hlt
  obtain ⟨t, h₁, h₂, h₃⟩ := q.insert_inside p hlt
  exact hp t h₁ h₂ h₃

theorem h_eq_of_consecutive (hp : p.Consecutive) (hq : q.Consecutive) : p.h = q.h :=
  le_antisymm (p.h_le_of_consecutive q hp) (q.h_le_of_consecutive p hq)

theorem V_eq_of_h_eq (he : p.h = q.h) : p.V = q.V := by
  funext i
  apply mul_left_cancel₀ p.h_pos.ne'
  simpa only [← he] using (p.scale q i).symm

end Pair

namespace AP
variable (A : AP k r)

def fiber (z : Fin r → ℤ) : Finset (Fin k) := Finset.univ.filter fun t => A.F t = z

@[simp] theorem mem_fiber (z : Fin r → ℤ) (t : Fin k) : t ∈ A.fiber z ↔ A.F t = z := by
  simp [fiber]

/-- Increasing enumeration, with its exact length (including for empty fibers). -/
def enumeration (z : Fin r → ℤ) : Fin (A.fiber z).card ↪o Fin k := (A.fiber z).orderEmbOfFin rfl

theorem F_enumeration (z : Fin r → ℤ) (j : Fin (A.fiber z).card) :
    A.F (A.enumeration z j) = z :=
  (A.mem_fiber z _).mp ((A.fiber z).orderEmbOfFin_mem rfl j)

theorem F_eq_iff_enumeration (z : Fin r → ℤ) (t : Fin k) :
    A.F t = z ↔ ∃ j : Fin (A.fiber z).card, A.enumeration z j = t := by
  constructor
  · intro ht
    change t ∈ Set.range (A.enumeration z)
    rw [enumeration, Finset.range_orderEmbOfFin]
    exact (A.mem_fiber z t).mpr ht
  · rintro ⟨j, rfl⟩
    exact A.F_enumeration z j

end AP

/-- A row is just a residue vector with a fiber of cardinality at least two.
It contains no assumed enumeration or affine data. -/
structure Row {k r : ℕ} (A : AP k r) where
  z : Fin r → ℤ
  repeated : 2 ≤ (A.fiber z).card

namespace Row
variable {A : AP k r} (R : Row A)

abbrev n : ℕ := (A.fiber R.z).card
abbrev time : Fin R.n ↪o Fin k := A.enumeration R.z

theorem n_le_k : R.n ≤ k := by simpa using (A.fiber R.z).card_le_univ

/-- The `j`th pair of successive occurrences in this row. -/
def adj (j : ℕ) (hj : j+1 < R.n) : Pair A where
  lo := R.time ⟨j, by omega⟩
  hi := R.time ⟨j+1,hj⟩
  lt := R.time.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j))
  same := (A.F_enumeration R.z _).trans (A.F_enumeration R.z _).symm

theorem adj_consecutive (j : ℕ) (hj : j+1 < R.n) : (R.adj j hj).Consecutive := by
  intro t h₁ h₂ hf
  obtain ⟨u, rfl⟩ := (A.F_eq_iff_enumeration R.z t).mp (hf.trans (A.F_enumeration R.z _))
  have hl : (⟨j, by omega⟩ : Fin R.n) < u := R.time.lt_iff_lt.mp h₁
  have hr : u < (⟨j+1,hj⟩ : Fin R.n) := R.time.lt_iff_lt.mp h₂
  change j < u.val at hl
  change u.val < j+1 at hr
  omega

def first : Pair A := R.adj 0 R.repeated
abbrev t0 : Fin k := R.first.lo
abbrev s : ℤ := R.first.h
abbrev V : Fin r → ℤ := R.first.V

theorem s_bounds : 1 ≤ R.s ∧ R.s < (k : ℤ) := ⟨R.first.h_pos, R.first.h_lt⟩

theorem V_ne_zero : R.V ≠ 0 := R.first.V_ne_zero

theorem adj_h (j : ℕ) (hj : j+1 < R.n) : (R.adj j hj).h = R.s :=
  (R.adj j hj).h_eq_of_consecutive R.first (R.adj_consecutive j hj) (R.adj_consecutive 0 _)

theorem adj_V (j : ℕ) (hj : j+1 < R.n) : (R.adj j hj).V = R.V :=
  (R.adj j hj).V_eq_of_h_eq R.first (R.adj_h j hj)

private theorem affine_of_adj {m : ℕ} (f : Fin m → ℤ) (hm : 0 < m) (s : ℤ)
    (hs : ∀ j (hj : j+1 < m), f ⟨j+1,hj⟩ - f ⟨j, by omega⟩ = s) (l : Fin m) :
    f l = f ⟨0,hm⟩ + s * (l.val : ℤ) := by
  obtain ⟨j,hj⟩ := l
  induction j with
  | zero => simp
  | succ j ih =>
    have hi := ih (Nat.lt_of_succ_lt hj)
    have he := hs j hj
    simp only [Nat.cast_succ] at *
    linarith

/-- The actual sorted occurrences form an arithmetic progression, without holes. -/
theorem time_eq (j : Fin R.n) :
    ((R.time j).val : ℤ) = R.t0.val + R.s * j.val :=
  affine_of_adj (fun l => ((R.time l).val : ℤ)) (lt_of_lt_of_le (by decide : 0 < 2) R.repeated)
    R.s R.adj_h j

theorem digits_eq (j : Fin R.n) (i : Fin r) :
    A.y (R.time j) i = A.y R.t0 i + (j.val : ℤ) * R.V i := by
  rw [mul_comm (j.val : ℤ)]
  exact affine_of_adj (fun l => A.y (R.time l) i) (lt_of_lt_of_le (by decide : 0 < 2) R.repeated)
    (R.V i) (fun u hu => congrFun (R.adj_V u hu) i) j

theorem fiber_iff (t : Fin k) : A.F t = R.z ↔
    ∃ j : Fin R.n, (t.val : ℤ) = R.t0.val + R.s * j.val := by
  rw [A.F_eq_iff_enumeration]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, R.time_eq j⟩
  · rintro ⟨j,hj⟩
    exact ⟨j, Fin.ext (by exact_mod_cast (R.time_eq j).trans hj.symm)⟩

theorem time_bounds (j : Fin R.n) :
    0 ≤ (R.t0.val : ℤ) + R.s * j.val ∧ (R.t0.val : ℤ) + R.s * j.val < k := by
  rw [← R.time_eq]
  exact ⟨by positivity, by exact_mod_cast (R.time j).isLt⟩

/-- In fact the adjacent gap and its digit displacement agree across repeated rows. -/
theorem s_eq (S : Row A) : R.s = S.s :=
  R.first.h_eq_of_consecutive S.first (R.adj_consecutive 0 _) (S.adj_consecutive 0 _)

theorem V_eq (S : Row A) : R.V = S.V := R.first.V_eq_of_h_eq S.first (R.s_eq S)

end Row

namespace Pair
variable {A : AP k r} (p q : Pair A)

/-- Squared length of one observed digit displacement. -/
def C : ℤ := ∑ i, (p.V i) ^ 2

theorem C_pos : 0 < p.C := by
  have h : ∃ i, p.V i ≠ 0 := by
    by_contra! hz
    exact p.V_ne_zero (funext hz)
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun j _ => sq_nonneg (p.V j))
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

theorem C_bounds : 1 ≤ p.C ∧ p.C ≤ (r : ℤ) * A.b ^ 2 := by
  refine ⟨p.C_pos, ?_⟩
  calc
    p.C ≤ ∑ _i : Fin r, A.b ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hl,hl'⟩ := A.y_bounds p.lo i
      obtain ⟨hu,hu'⟩ := A.y_bounds p.hi i
      exact (sq_lt_sq' (by unfold V; linarith) (by unfold V; linarith)).le
    _ = (r : ℤ) * A.b ^ 2 := by simp

theorem C_scale : q.C * p.h ^ 2 = p.C * q.h ^ 2 := by
  unfold C
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  calc (q.V i) ^ 2 * p.h ^ 2 = (p.h * q.V i) ^ 2 := by ring
       _ = (q.h * p.V i) ^ 2 := congrArg (· ^ 2) (p.scale q i)
       _ = (p.V i) ^ 2 * q.h ^ 2 := by ring

theorem not_dvd_C {ell : ℕ} (hp : ell.Prime) (hk : k < ell) (hC : ¬ (ell : ℤ) ∣ p.C) :
    ¬ (ell : ℤ) ∣ q.C := by
  intro hbad
  have hprod : (ell : ℤ) ∣ p.C * q.h ^ 2 := by
    rw [← p.C_scale q]
    exact dvd_mul_of_dvd_left hbad _
  have hp' := Nat.prime_iff_prime_int.mp hp
  rcases hp'.dvd_or_dvd hprod with h | h
  · exact hC h
  · exact q.h_pos.ne' (Int.eq_zero_of_dvd_of_nonneg_of_lt q.h_pos.le
      (q.h_lt.trans (by exact_mod_cast hk)) (hp'.dvd_of_dvd_pow h))

end Pair

namespace Row
variable {A : AP k r} (R : Row A)

/-- Leading and linear coefficients for the local index `j` (not the absolute time). -/
abbrev C : ℤ := R.first.C

def linear : ℤ := ∑ i, 2 * A.y R.t0 i * R.V i

theorem Q_eq (j : Fin R.n) : A.Q (R.time j) =
    R.C * (j.val : ℤ) ^ 2 + R.linear * j.val + A.Q R.t0 := by
  change (∑ i, (A.y (R.time j) i) ^ 2) =
    (∑ i, (R.V i) ^ 2) * _ + (∑ i, 2 * A.y R.t0 i * R.V i) * _ + ∑ i, (A.y R.t0 i) ^ 2
  simp_rw [R.digits_eq j]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem C_eq (S : Row A) : R.C = S.C := by
  change (∑ i, (R.V i) ^ 2) = ∑ i, (S.V i) ^ 2
  rw [R.V_eq S]

theorem coefficient_scale (p : Pair A) : R.C * p.h ^ 2 = p.C * R.s ^ 2 := p.C_scale R.first

theorem coefficient_mod_ne_zero (p : Pair A) {ell : ℕ} (hp : ell.Prime) (hk : k < ell)
    (hC : ¬ (ell : ℤ) ∣ p.C) : (R.C : ZMod ell) ≠ 0 :=
  fun he => p.not_dvd_C R.first hp hk hC ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)

end Row

namespace AP
variable (A : AP k r)

/-- Choose one pair *once*; its gap and squared digit displacement work for all
repeated rows. Alternatively, `Row.coefficient_scale` accepts a pair of one's choice. -/
theorem common_coefficient (hw : Nonempty (Pair A)) :
    ∃ p : Pair A, (1 ≤ p.h ∧ p.h < (k : ℤ)) ∧ (1 ≤ p.C ∧ p.C ≤ (r : ℤ) * A.b ^ 2) ∧
      ∀ R : Row A, R.C * p.h ^ 2 = p.C * R.s ^ 2 := by
  obtain ⟨p⟩ := hw
  exact ⟨p, ⟨p.h_pos,p.h_lt⟩, p.C_bounds, fun R => R.coefficient_scale p⟩

private theorem no_three {K : Type*} [CommRing K] [IsDomain K] {c b a x y z : K}
    (hc : c ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h₁ : c*x^2+b*x+a = c*y^2+b*y+a) (h₂ : c*x^2+b*x+a = c*z^2+b*z+a) : False := by
  have factor (u v : K) (hn : u ≠ v) (he : c*u^2+b*u+a = c*v^2+b*v+a) : c*(u+v)+b = 0 := by
    have hh : (u-v)*(c*(u+v)+b) = 0 := by linear_combination he
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hn)
  have hh : c*(y-z) = 0 := by linear_combination (factor x y hxy h₁) - (factor x z hxz h₂)
  exact sub_ne_zero.mpr hyz ((mul_eq_zero.mp hh).resolve_left hc)

/-- Count joint occurrences by passing to their *distinct local indices*.
This works both over the integers and after reduction at a good prime. -/
private theorem count_in_domain {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (z : Fin r → ℤ) (q : K) (hc : ∀ R : Row A, (R.C : K) ≠ 0)
    (hinj : ∀ R : Row A, Function.Injective fun j : Fin R.n => (j.val : K)) :
    ((A.fiber z).filter fun t => (A.Q t : K) = q).card ≤ 2 := by
  by_contra! hm
  let R : Row A := ⟨z, hm.le.trans (Finset.card_filter_le _ _)⟩
  obtain ⟨t,u,v,ht,hu,hv,htu,htv,huv⟩ := Finset.two_lt_card_iff.mp hm
  have index {w : Fin k} (hw : w ∈ (A.fiber z).filter fun i => (A.Q i : K) = q) :
      ∃ j : Fin R.n, R.time j = w ∧
        (R.C : K) * (j.val : K) ^ 2 + (R.linear : K) * j.val + (A.Q R.t0 : K) = q := by
    obtain ⟨hmem,hq⟩ := Finset.mem_filter.mp hw
    obtain ⟨j,rfl⟩ := (A.F_eq_iff_enumeration z w).mp ((A.mem_fiber z w).mp hmem)
    refine ⟨j,rfl,?_⟩
    change (A.Q (R.time j) : K) = q at hq
    rw [R.Q_eq] at hq
    push_cast at hq
    exact hq
  obtain ⟨i,rfl,hi⟩ := index ht
  obtain ⟨j,rfl,hj⟩ := index hu
  obtain ⟨l,rfl,hl⟩ := index hv
  have hne {i j : Fin R.n} (hij : R.time i ≠ R.time j) : (i.val : K) ≠ j.val :=
    fun he => hij (congrArg R.time (hinj R he))
  exact no_three (hc R) (hne htu) (hne htv) (hne huv) (hi.trans hj.symm) (hi.trans hl.symm)

/-- Every joint integer `(F,Q)` occurs at most twice, unconditionally. -/
theorem joint_card_le_two (z : Fin r → ℤ) (q : ℤ) :
    ((A.fiber z).filter fun t => A.Q t = q).card ≤ 2 :=
  A.count_in_domain z q (fun R => R.first.C_pos.ne')
    (fun _ _ _ he => Fin.ext (Nat.cast_injective he))

/-- Also true for `(F,Q mod ell)` when the single witness `p` certifies `ell` is good. -/
theorem joint_mod_card_le_two (p : Pair A) {ell : ℕ} (hp : ell.Prime) (hk : k < ell)
    (hC : ¬ (ell : ℤ) ∣ p.C) (z : Fin r → ℤ) (q : ZMod ell) :
    ((A.fiber z).filter fun t => (A.Q t : ZMod ell) = q).card ≤ 2 := by
  let : Fact ell.Prime := ⟨hp⟩
  apply A.count_in_domain z q (fun R => R.coefficient_mod_ne_zero p hp hk hC)
  intro R i j he
  exact Fin.ext (((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt
    ((i.isLt.trans_le R.n_le_k).trans hk) ((j.isLt.trans_le R.n_le_k).trans hk))

end AP

end E138Fibers
