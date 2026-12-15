import Mathlib

/-! # Scale bookkeeping
We use one ultrafilter throughout. Only real-valued size estimates need a quotient:
the combinatorial objects themselves are ordinary sequences. `Mild` means bounded by
*every* positive power of the parameter, `Tiny` by *some* negative power.
-/

noncomputable section
open Filter
namespace E773

abbrev U : Filter ℕ := ↑(hyperfilter ℕ)
abbrev H := Germ U ℝ
abbrev val (f : ℕ → ℝ) : H := Germ.ofFun f
abbrev vc (f : ℕ → ℂ) := val fun i => ‖f i‖
abbrev vn (f : ℕ → ℕ) := val fun i => (f i : ℝ)
abbrev vz (f : ℕ → ℤ) := val fun i => (f i : ℝ)
abbrev sz {α : Type*} (f : ℕ → Finset α) := vn fun i => (f i).card
abbrev rc (c : ℝ) : H := val fun _ => c

theorem vle {f g : ℕ → ℝ} : val f ≤ val g ↔ ∀ᶠ i in U, f i ≤ g i := Iff.rfl
theorem vlt {f g : ℕ → ℝ} : val f < val g ↔ ∀ᶠ i in U, f i < g i := Germ.coe_lt
theorem veq {f g : ℕ → ℝ} : val f = val g ↔ ∀ᶠ i in U, f i = g i := Germ.coe_eq
theorem vn_nonneg (f : ℕ → ℕ) : 0 ≤ vn f := vle.mpr <| .of_forall fun _ => Nat.cast_nonneg _
theorem vc_nonneg (f : ℕ → ℂ) : 0 ≤ vc f := vle.mpr <| .of_forall fun _ => norm_nonneg _
theorem sz_nonneg {α : Type*} (f : ℕ → Finset α) : 0 ≤ sz f := vn_nonneg _

theorem ev_not {P : ℕ → Prop} : (∀ᶠ i in U, ¬ P i) ↔ ¬∀ᶠ i in U, P i := by
  rw [← Ultrafilter.frequently_iff_eventually (p := fun i => ¬P i)]
  simp only [Filter.Frequently, not_not, U]
theorem ev_or {P Q : ℕ → Prop} :
    (∀ᶠ i in U, P i ∨ Q i) ↔ (∀ᶠ i in U, P i) ∨ ∀ᶠ i in U, Q i := Ultrafilter.eventually_or

theorem ev_cases (P : ℕ → Prop) : (∀ᶠ i in U, P i) ∨ ∀ᶠ i in U, ¬P i := by rw [ev_not]; exact Classical.em _

theorem ev_ex {α : Type*} [Nonempty α] {P : ℕ → α → Prop} :
    (∀ᶠ i in U, ∃ x, P i x) ↔ ∃ f : ℕ → α, ∀ᶠ i in U, P i (f i) := by
  constructor
  · intro h
    have ha (i : ℕ) : ∃ x, (∃ y, P i y) → P i x := by
      by_cases hi : ∃ y, P i y
      · exact ⟨hi.choose, fun _ => hi.choose_spec⟩
      · exact ⟨Classical.arbitrary _, fun q => (hi q).elim⟩
    choose f hf using ha
    exact ⟨f, h.mono hf⟩
  · rintro ⟨f, hf⟩
    exact hf.mono fun i h => ⟨_, h⟩

theorem ev_all {α : Type*} [Nonempty α] {P : ℕ → α → Prop} :
    (∀ᶠ i in U, ∀ x, P i x) ↔ ∀ f : ℕ → α, ∀ᶠ i in U, P i (f i) := by
  refine ⟨fun h f => h.mono fun i hi => hi _, fun h => ?_⟩
  by_contra h'
  obtain ⟨f, hf⟩ := ev_ex.mp ((ev_not.mpr h').mono fun i => not_forall.mp)
  exact ev_not.mp hf (h f)

theorem ev_choice {α : ℕ → Type*} [∀ i, Nonempty (α i)] {P : ∀ i, α i → Prop}
    (h : ∀ᶠ i in U, ∃ x, P i x) : ∃ f : ∀ i, α i, ∀ᶠ i in U, P i (f i) := by
  have ha (i : ℕ) : ∃ x, (∃ y, P i y) → P i x := by
    by_cases hi : ∃ y, P i y
    · exact ⟨hi.choose, fun _ => hi.choose_spec⟩
    · exact ⟨Classical.arbitrary _, fun q => (hi q).elim⟩
  choose f hf using ha
  exact ⟨f, h.mono hf⟩

/-- Parameters; `D` is large, but *standard*, in the digit argument. -/
class Scale where
  r : ℕ → ℕ
  grow : Tendsto r U atTop
  D : ℕ
  high : 100000 ≤ D

variable [Scale]

abbrev R : ℕ → ℕ := Scale.r
abbrev D : ℕ := Scale.D
def Q (i : ℕ) := R i ^ 2
def N (i : ℕ) := Q i ^ D
def M (i : ℕ) := Q i ^ (D-1)

abbrev rH := vn R
abbrev qH := vn Q
abbrev nH := vn N
abbrev mH := vn M

theorem R_grows : Tendsto R U atTop := Scale.grow
theorem R_atTop (a : ℕ) : ∀ᶠ i in U, a ≤ R i := R_grows.eventually (eventually_ge_atTop a)
theorem R_pos : ∀ᶠ i in U, 0 < R i := R_atTop 1
theorem D_big : 100000 ≤ D := Scale.high
theorem D_pos : 0 < D := lt_of_lt_of_le (by decide : 0 < 100000) D_big
theorem N_eq (i : ℕ) : N i = Q i * M i := by
  unfold N M
  rw [← pow_succ', Nat.sub_add_cancel D_pos]
theorem Q_pos : ∀ᶠ i in U, 0 < Q i := R_pos.mono fun _ hi => pow_pos hi _
theorem N_pos : ∀ᶠ i in U, 0 < N i := Q_pos.mono fun _ hi => pow_pos hi _
theorem M_pos : ∀ᶠ i in U, 0 < M i := Q_pos.mono fun _ hi => pow_pos hi _
theorem rH_gt (c : ℝ) : rc c < rH := vlt.mpr <|
  (tendsto_natCast_atTop_atTop.comp R_grows).eventually (eventually_gt_atTop c)
theorem rH_gt_one : 1 < rH := rH_gt 1
theorem rH_pos : 0 < rH := rH_gt 0
theorem qH_pos : 0 < qH := vlt.mpr <| Q_pos.mono fun _ hi => Nat.cast_pos.mpr hi
theorem nH_pos : 0 < nH := vlt.mpr <| N_pos.mono fun _ hi => Nat.cast_pos.mpr hi
theorem mH_pos : 0 < mH := vlt.mpr <| M_pos.mono fun _ hi => Nat.cast_pos.mpr hi
theorem qH_eq : qH = rH ^ 2 := veq.mpr <| .of_forall fun _ => Nat.cast_pow _ _
theorem nH_eq : nH = qH ^ D := veq.mpr <| .of_forall fun _ => Nat.cast_pow _ _
theorem mH_eq : mH = qH ^ (D-1) := veq.mpr <| .of_forall fun _ => Nat.cast_pow _ _
theorem nH_mul : nH = qH * mH := veq.mpr <| .of_forall fun i => by
  change (N i : ℝ) = (Q i : ℝ) * (M i : ℝ)
  rw [N_eq, Nat.cast_mul]

def Mild (x : H) : Prop := ∀ k : ℕ, |x|^k ≤ rH

def Tiny (x : H) : Prop := ∃ k : ℕ, rH * |x|^k ≤ 1

def SLe (x y : H) : Prop := ∃ b : H, Mild b ∧ |x| ≤ b * |y|
scoped infix:50 " ≪ₛ " => E773.SLe

variable {x y z w : H}

theorem mild_const (c : ℝ) : Mild (rc c) := fun k => (rH_gt (|c|^k)).le
theorem mild_zero : Mild 0 := mild_const 0
theorem mild_one : Mild 1 := mild_const 1
theorem mild_nat (k : ℕ) : Mild (k : H) := mild_const k
theorem mild_int (k : ℤ) : Mild (k : H) := mild_const k
theorem mild_num (k : ℕ) [k.AtLeastTwo] : Mild (ofNat(k) : H) := mild_nat k

theorem Mild.mono_abs (hy : Mild y) (h : |x| ≤ |y|) : Mild x :=
  fun k => (pow_le_pow_left₀ (abs_nonneg x) h k).trans (hy k)
theorem Mild.mono (hy : Mild y) (hx : 0 ≤ x) (h : x ≤ y) : Mild x :=
  hy.mono_abs (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans h)])
theorem Mild.abs (h : Mild x) : Mild |x| := h.mono_abs (abs_abs x).le
theorem Mild.neg (h : Mild x) : Mild (-x) := h.mono_abs (abs_neg x).le
theorem Mild.mul (hx : Mild x) (hy : Mild y) : Mild (x*y) := by
  intro k
  apply (sq_le_sq₀ (by positivity) rH_pos.le).mp
  rw [abs_mul, mul_pow, mul_pow]
  rw [← pow_mul, ← pow_mul, sq rH]
  exact mul_le_mul (hx _) (hy _) (by positivity) rH_pos.le

theorem Mild.max (hx : Mild x) (hy : Mild y) : Mild (max x y) := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem Mild.add (hx : Mild x) (hy : Mild y) : Mild (x+y) := by
  apply ((mild_num 2).mul (hx.abs.max hy.abs)).mono_abs
  exact (abs_add_le x y).trans <| le_trans (by rw [two_mul]; gcongr <;> simp)
    (le_abs_self _)
theorem Mild.sub (hx : Mild x) (hy : Mild y) : Mild (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem Mild.pow (hx : Mild x) (n : ℕ) : Mild (x^n) := by
  intro k
  rw [abs_pow, ← pow_mul]; apply hx

theorem Mild.of_pow {k : ℕ} (h : Mild (x^k)) (hk : k ≠ 0) : Mild x := by
  intro j
  by_cases hx : |x| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg _) hx).trans rH_gt_one.le
  exact (pow_le_pow_right₀ (le_of_not_ge hx) (Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hk))).trans
    (by simpa only [abs_pow, pow_mul] using h j)

theorem tiny_zero : Tiny 0 := ⟨1, by simp⟩
theorem Tiny.of_mono_abs (hy : Tiny y) (h : |x| ≤ |y|) : Tiny x := by
  obtain ⟨k,hk⟩ := hy
  exact ⟨k,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) rH_pos.le).trans hk⟩
theorem Tiny.mono (hy : Tiny y) (hx : 0 ≤ x) (h : x ≤ y) : Tiny x :=
  hy.of_mono_abs (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans h)])
theorem Tiny.lt_one (hx : Tiny x) : |x| < 1 := by
  obtain ⟨k,hk⟩ := hx
  by_contra! hh
  exact (not_lt_of_ge hk) (rH_gt_one.trans_le (le_mul_of_one_le_right rH_pos.le (one_le_pow₀ hh)))
theorem Tiny.mild (hx : Tiny x) : Mild x := mild_one.mono_abs (by rw [abs_one]; exact hx.lt_one.le)
theorem Tiny.abs (hx : Tiny x) : Tiny |x| := hx.of_mono_abs (abs_abs x).le
theorem Tiny.neg (hx : Tiny x) : Tiny (-x) := hx.of_mono_abs (abs_neg x).le

theorem not_tiny_one : ¬Tiny 1 := fun h => (by simpa using h.lt_one : False)

theorem tiny_iff_not_mild_inv (hx : x ≠ 0) : Tiny x ↔ ¬ Mild x⁻¹ := by
  constructor
  · rintro ⟨k,hk⟩ hh
    have hm := hh (k*2)
    rw [abs_inv, inv_pow, ← one_div, div_le_iff₀ (by positivity : 0 < |x|^(k*2)), pow_mul] at hm
    have ha := mul_le_mul_of_nonneg_left hm rH_pos.le
    rw [mul_one, ← mul_assoc, ← sq, ← mul_pow] at ha
    exact rH_gt_one.not_ge (ha.trans (pow_le_one₀ (mul_nonneg rH_pos.le (by positivity)) hk))
  · intro hh
    unfold Mild at hh
    push Not at hh
    obtain ⟨k,hk⟩ := hh
    rw [abs_inv, inv_pow, ← one_div] at hk
    exact ⟨k, ((lt_div_iff₀ (by positivity)).mp hk).le⟩

theorem mild_inv (h : ¬ Tiny x) : Mild x⁻¹ :=
  of_not_not fun hh => h ((tiny_iff_not_mild_inv (by rintro rfl; exact h tiny_zero)).mpr hh)

theorem not_tiny_of_inv (h : Mild x⁻¹) (hx : x ≠ 0) : ¬Tiny x :=
  fun ht => (tiny_iff_not_mild_inv hx).mp ht h

theorem Mild.div (hx : Mild x) (hy : ¬ Tiny y) : Mild (x/y) := by
  rw [div_eq_mul_inv]; exact hx.mul (mild_inv hy)

theorem Tiny.mul (hx : Tiny x) (hy : Mild y) : Tiny (x*y) := by
  by_contra h
  have hn : x*y ≠ 0 := by intro he; exact h (he ▸ tiny_zero)
  have hm := hy.mul (mild_inv h)
  have hp := right_ne_zero_of_mul hn
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hp, one_mul] at hm
  exact not_tiny_of_inv hm (left_ne_zero_of_mul hn) hx

theorem Mild.mul_tiny (hx : Mild x) (hy : Tiny y) : Tiny (x*y) := mul_comm x y ▸ hy.mul hx
theorem Tiny.div (hx : Tiny x) (hy : ¬ Tiny y) : Tiny (x/y) := by
  rw [div_eq_mul_inv]; exact hx.mul (mild_inv hy)
theorem Tiny.add (hx : Tiny x) (hy : Tiny y) : Tiny (x+y) := by
  have hm : Tiny (max |x| |y|) := by
    rcases le_total |x| |y| with h|h
    · rw [max_eq_right h]; exact hy.abs
    · rw [max_eq_left h]; exact hx.abs
  apply ((mild_num 2).mul_tiny hm).of_mono_abs
  exact (abs_add_le x y).trans <| le_trans (by rw [two_mul]; gcongr <;> simp)
    (le_abs_self _)

theorem Tiny.sub (hx : Tiny x) (hy : Tiny y) : Tiny (x-y) := sub_eq_add_neg x y ▸ hx.add hy.neg

theorem Tiny.of_pow {n : ℕ} (h : Tiny (x^n)) : Tiny x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨n*k, by simpa only [abs_pow, pow_mul] using hk⟩

theorem Tiny.pow (hx : Tiny x) {n : ℕ} (hn : 0 < n) : Tiny (x^n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ']; exact hx.mul (hx.mild.pow _)

theorem tiny_inv_rH : Tiny rH⁻¹ := ⟨1, by
  rw [abs_of_pos (inv_pos.mpr rH_pos), pow_one, mul_inv_cancel₀ rH_pos.ne']⟩
theorem not_tiny_rH : ¬ Tiny rH := fun h => by
  have hl := h.lt_one
  rw [abs_of_pos rH_pos] at hl
  exact hl.not_ge rH_gt_one.le


theorem Tiny.of_big (hx : ¬ Mild x) : Tiny x⁻¹ := by
  rw [tiny_iff_not_mild_inv (inv_ne_zero <| show x ≠ 0 by rintro rfl; exact hx mild_zero), inv_inv]
  exact hx

theorem not_tiny_mul (h : ¬Tiny x) (h' : ¬Tiny y) : ¬Tiny (x*y) := by
  have hx : x ≠ 0 := by rintro rfl; exact h tiny_zero
  have hy : y ≠ 0 := by rintro rfl; exact h' tiny_zero
  apply not_tiny_of_inv _ (mul_ne_zero hx hy)
  rw [mul_inv]; exact (mild_inv h).mul (mild_inv h')

theorem not_tiny_pow (h : ¬Tiny x) (n : ℕ) : ¬Tiny (x^n) := fun q => h q.of_pow

theorem one_lt_of_not_mild (h : ¬Mild x) : 1 < |x| := by
  by_contra! hh
  exact h <| mild_one.mono_abs (by simpa only [abs_one])

theorem Mild.lt_of_big (hx : Mild x) (hy : ¬ Mild y) : |x| < |y| :=
  lt_of_not_ge (fun h => hy (hx.mono_abs h))

theorem Tiny.lt (hx : Tiny x) (hy : ¬Tiny y) : |x| < |y| :=
  lt_of_not_ge (fun h => hy (hx.of_mono_abs h))

theorem Tiny.lt_pos (hx : Tiny x) (hy : ¬ Tiny y) (hy' : 0 ≤ y) : x < y :=
  (le_abs_self x).trans_lt <| (hx.lt hy).trans_eq (abs_of_nonneg hy')

theorem Mild.div_rH (h : Mild x) : Tiny (x/rH) := by
  rw [div_eq_mul_inv]; exact h.mul_tiny tiny_inv_rH

theorem not_tiny_of_le (h : x ≤ y) (hx : ¬ Tiny x) (hp : 0 ≤ x) : ¬ Tiny y :=
  fun hy => hx (hy.mono hp h)

theorem Tiny.of_mul (h : Tiny (x*y)) (hx : ¬Tiny x) : Tiny y :=
  of_not_not fun hn => not_tiny_mul hx hn h

theorem not_tiny_rc {c : ℝ} (h : c ≠ 0) : ¬Tiny (rc c) :=
  not_tiny_of_inv (mild_const c⁻¹) (by
    intro e; exact h ((veq.mp e).exists.choose_spec))

theorem not_tiny_qH : ¬Tiny qH := qH_eq.symm ▸ not_tiny_pow not_tiny_rH _
theorem not_tiny_nH : ¬Tiny nH := nH_eq.symm ▸ not_tiny_pow not_tiny_qH _
theorem not_tiny_mH : ¬Tiny mH := mH_eq.symm ▸ not_tiny_pow not_tiny_qH _

/- The soft order. -/
namespace SLe

theorem intro (hy : Mild z) (hx : 0 ≤ x) (h : x ≤ z*y) : x ≪ₛ y := by
  refine ⟨_,hy.abs,?_⟩
  rw [abs_of_nonneg hx, ← abs_mul]
  exact h.trans <| le_abs_self _

theorem of_abs_le (h : |x| ≤ |y|) : x ≪ₛ y := ⟨1, mild_one, by simpa only [one_mul]⟩
theorem of_le (hp : 0 ≤ x) (h : x ≤ y) : x ≪ₛ y :=
  of_abs_le <| by rw [abs_of_nonneg hp]; exact h.trans (le_abs_self _)
@[refl] theorem refl (x : H) : x ≪ₛ x := of_abs_le le_rfl
theorem _root_.E773.Mild.sle (hx : Mild x) : x ≪ₛ 1 := ⟨_,hx.abs, by simp⟩

theorem abs (h : x ≪ₛ y) : |x| ≪ₛ y := by rwa [SLe, abs_abs]
theorem neg (h : x ≪ₛ y) : -x ≪ₛ y := by rwa [SLe, abs_neg]
theorem unabs (h : |x| ≪ₛ y) : x ≪ₛ y := by rwa [SLe, abs_abs] at h

theorem bound (h : x ≪ₛ y) : ∃ k : H, Mild k ∧ 0 ≤ k ∧ |x| ≤ k*|y| := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨_,hk.abs, abs_nonneg _, h.trans (by gcongr; exact le_abs_self _)⟩

theorem trans (h : x ≪ₛ y) (h' : y ≪ₛ z) : x ≪ₛ z := by
  obtain ⟨k,hk,hp,h⟩ := bound h
  obtain ⟨l,hl,h'⟩ := h'
  exact ⟨_, hk.mul hl, by rw [mul_assoc]; exact h.trans (by gcongr)⟩

instance : Trans SLe SLe SLe where trans := trans

theorem mul (h : x ≪ₛ y) (h' : z ≪ₛ w) : x*z ≪ₛ y*w := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨l,hl,h'⟩ := h'
  refine ⟨_, hk.mul hl, ?_⟩
  rw [abs_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

theorem pow (h : x ≪ₛ y) (n : ℕ) : x^n ≪ₛ y^n := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨_, hk.pow n, by rw [abs_pow, abs_pow, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h _⟩

theorem add (h : x ≪ₛ z) (h' : y ≪ₛ z) : x+y ≪ₛ z := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨l,hl,h'⟩ := h'
  exact ⟨_, hk.add hl, by rw [add_mul]; exact (abs_add_le x y).trans (add_le_add h h')⟩

theorem sub (h : x ≪ₛ z) (h' : y ≪ₛ z) : x-y ≪ₛ z := sub_eq_add_neg x y ▸ h.add h'.neg

theorem mul_left (k : H) (h : x ≪ₛ y) : k*x ≪ₛ k*y := (refl _).mul h
theorem mul_right (k : H) (h : x ≪ₛ y) : x*k ≪ₛ y*k := h.mul (refl _)
theorem div_right (k : H) (h : x ≪ₛ y) : x/k ≪ₛ y/k := by
  simp only [div_eq_mul_inv]; exact h.mul_right _

theorem smul (m : Mild z) (h : x ≪ₛ y) : z*x ≪ₛ y := by simpa using m.sle.mul h
theorem mul_mild (h : x ≪ₛ y) (m : Mild z) : x*z ≪ₛ y := by simpa using h.mul m.sle

theorem mild (h : x ≪ₛ y) (hy : Mild y) : Mild x := by
  obtain ⟨_,hk,h⟩ := h
  exact (hk.mul hy.abs).mono_abs (h.trans (le_abs_self _))
theorem tiny (h : x ≪ₛ y) (hy : Tiny y) : Tiny x := by
  obtain ⟨_,hk,h⟩ := h
  exact (hk.mul_tiny hy.abs).of_mono_abs (h.trans (le_abs_self _))
theorem not_tiny (h : x ≪ₛ y) (hx : ¬Tiny x) : ¬Tiny y := fun hy => hx (h.tiny hy)

theorem mild_div (h : x ≪ₛ y) : Mild (x/y) := by
  obtain ⟨k,hk,h⟩ := h
  by_cases hy : y = 0
  · simpa [hy] using mild_zero
  apply hk.mono_abs
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hy)]
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))

theorem of_mild_div (h : Mild (x/y)) (hy : y ≠ 0) : x ≪ₛ y := by
  refine ⟨_, h.abs, ?_⟩
  rw [← abs_mul, div_mul_cancel₀ _ hy]

theorem inv (h : x ≪ₛ y) (hx : x ≠ 0) : y⁻¹ ≪ₛ x⁻¹ := by
  apply of_mild_div _ (inv_ne_zero hx)
  simpa only [inv_div_inv] using h.mild_div

theorem div (h : x ≪ₛ y) (h' : w ≪ₛ z) (hw : w ≠ 0) : x/z ≪ₛ y/w := by
  simp only [div_eq_mul_inv]; exact h.mul (h'.inv hw)

theorem of_not_tiny_div (h : ¬Tiny (y/x)) : x ≪ₛ y := by
  apply of_mild_div
  · simpa only [inv_div] using mild_inv h
  · rintro rfl; exact h (by simpa using tiny_zero)

end SLe

theorem Tiny.of_sle (h : Tiny y) (h' : x ≪ₛ y) : Tiny x := h'.tiny h
theorem Mild.of_sle (h : Mild y) (h' : x ≪ₛ y) : Mild x := h'.mild h

theorem tiny_of_rH (h : x * rH ≪ₛ 1) : Tiny x := by
  have ht := (h.mild mild_one).div_rH
  rwa [mul_div_cancel_right₀ x rH_pos.ne'] at ht

theorem tiny_rH_div {a b : ℕ} (h : a < b) : Tiny (rH ^ a / rH ^ b) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  have hx : rH ^ a / rH ^ (a.succ + c) = (rH⁻¹) ^ (c+1) := by
    rw [show a.succ + c = a + (c+1) by omega, pow_add, inv_pow]
    have hp := rH_pos
    field_simp
  rw [hx]
  exact tiny_inv_rH.pow (Nat.succ_pos _)

theorem tiny_rH_div_nH {a : ℕ} (h : a ≤ 190000) : Tiny (rH ^ a / nH) := by
  rw [nH_eq, qH_eq, ← pow_mul]
  apply tiny_rH_div
  have := D_big
  omega

theorem tiny_inv_nH : Tiny nH⁻¹ := by simpa using tiny_rH_div_nH (a:=0) (by decide)

end E773
