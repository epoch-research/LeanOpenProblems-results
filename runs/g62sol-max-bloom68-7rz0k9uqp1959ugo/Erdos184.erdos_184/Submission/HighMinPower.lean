import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Exact power bounds for the high minimum degree reduction

The budgets are valid eventually on the natural numbers. A positive gap
between two real exponents makes the smaller power dominated even after
multiplication by any fixed positive constant.
-/

namespace Erdos184.HighMinScale

open Filter

/-- The real power of a natural order, with no rounding of the exponent. -/
noncomputable def power (n : ℕ) (a : ℝ) : ℝ := (n : ℝ) ^ a

lemma power_nonneg (n : ℕ) (a : ℝ) : 0 ≤ power n a :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma power_pos {n : ℕ} (hn : 1 ≤ n) (a : ℝ) : 0 < power n a :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _

lemma power_mono {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (h : a ≤ b) : power n a ≤ power n b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h

@[simp] lemma power_zero (n : ℕ) : power n 0 = 1 := Real.rpow_zero _

@[simp] lemma power_one (n : ℕ) : power n 1 = n := Real.rpow_one _

lemma power_add {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    power n (a + b) = power n a * power n b :=
  Real.rpow_add (by exact_mod_cast (show 0 < n by omega)) _ _

lemma power_sub {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    power n (a - b) = power n a / power n b :=
  Real.rpow_sub (by exact_mod_cast (show 0 < n by omega)) _ _

lemma power_rpow (n : ℕ) (a b : ℝ) : (power n a) ^ b = power n (a * b) :=
  (Real.rpow_mul (Nat.cast_nonneg _) _ _).symm

lemma power_pow (n : ℕ) (a : ℝ) (j : ℕ) : (power n a) ^ j = power n (a * j) := by
  rw [← Real.rpow_natCast, power_rpow]

lemma power_tendsto_atTop {a : ℝ} (ha : 0 < a) : Tendsto (fun n : ℕ ↦ power n a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

/-- A nonnegative function bounded above by a positive constant times a power. -/
def Upper (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ C * power n a

/-- A function bounded below by a positive constant times a power. -/
def Lower (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, C * power n a ≤ f n

lemma Upper.of_power (a : ℝ) : Upper (fun n ↦ power n a) a :=
  ⟨1, one_pos, Eventually.of_forall fun n ↦ ⟨power_nonneg n a, by rw [one_mul]⟩⟩

lemma Lower.of_power (a : ℝ) : Lower (fun n ↦ power n a) a :=
  ⟨1, one_pos, Eventually.of_forall fun _ ↦ by rw [one_mul]⟩

lemma Upper.of_le {f g : ℕ → ℝ} {a : ℝ} (h : Upper g a)
    (hle : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ g n) : Upper f a := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, (h.and hle).mono fun _ ⟨hg, hf⟩ ↦ ⟨hf.1, hf.2.trans hg.2⟩⟩

lemma Lower.of_le {f g : ℕ → ℝ} {a : ℝ} (h : Lower f a)
    (hle : ∀ᶠ n in atTop, f n ≤ g n) : Lower g a := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, (h.and hle).mono fun _ ⟨hf, hg⟩ ↦ hf.trans hg⟩

lemma Upper.cast_order : Upper (fun n : ℕ ↦ (n : ℝ)) 1 := by simpa using Upper.of_power 1

lemma Lower.cast_order : Lower (fun n : ℕ ↦ (n : ℝ)) 1 := by simpa using Lower.of_power 1

lemma Upper.const {C : ℝ} (hC : 0 ≤ C) : Upper (fun _ ↦ C) 0 :=
  ⟨C + 1, by positivity, Eventually.of_forall fun n ↦ ⟨hC, by simp⟩⟩

lemma Lower.const {C : ℝ} (hC : 0 < C) : Lower (fun _ ↦ C) 0 :=
  ⟨C, hC, Eventually.of_forall fun _ ↦ by simp⟩

lemma Upper.weaken {f : ℕ → ℝ} {a b : ℝ} (h : Upper f a) (hab : a ≤ b) : Upper f b := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hf hn
  exact ⟨hf.1, hf.2.trans (mul_le_mul_of_nonneg_left (power_mono hn hab) hC.le)⟩

lemma Upper.add {f g : ℕ → ℝ} {a b : ℝ} (hf : Upper f a) (hg : Upper g b) :
    Upper (fun n ↦ f n + g n) (max a b) := by
  obtain ⟨C, hC, hf⟩ := hf.weaken (le_max_left a b)
  obtain ⟨D, hD, hg⟩ := hg.weaken (le_max_right a b)
  refine ⟨C + D, add_pos hC hD, ?_⟩
  filter_upwards [hf, hg] with n hf hg
  exact ⟨add_nonneg hf.1 hg.1, by rw [add_mul]; exact add_le_add hf.2 hg.2⟩

lemma Upper.mul {f g : ℕ → ℝ} {a b : ℝ} (hf : Upper f a) (hg : Upper g b) :
    Upper (fun n ↦ f n * g n) (a + b) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  filter_upwards [hf, hg, eventually_ge_atTop (1 : ℕ)] with n hf hg hn
  refine ⟨mul_nonneg hf.1 hg.1, ?_⟩
  rw [power_add hn, mul_mul_mul_comm]
  exact mul_le_mul hf.2 hg.2 hg.1 (by positivity [power_nonneg n a])

lemma Lower.mul {f g : ℕ → ℝ} {a b : ℝ} (hf : Lower f a) (hg : Lower g b) :
    Lower (fun n ↦ f n * g n) (a + b) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  filter_upwards [hf, hg, eventually_ge_atTop (1 : ℕ)] with n hf hg hn
  rw [power_add hn, mul_mul_mul_comm]
  exact mul_le_mul hf hg (by positivity [power_nonneg n b])
    ((mul_pos hC (power_pos hn a)).le.trans hf)

lemma Upper.div {f g : ℕ → ℝ} {a b : ℝ} (hf : Upper f a) (hg : Lower g b) :
    Upper (fun n ↦ f n / g n) (a - b) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C / D, div_pos hC hD, ?_⟩
  filter_upwards [hf, hg, eventually_ge_atTop (1 : ℕ)] with n hf hg hn
  have hDb := mul_pos hD (power_pos hn b)
  have hgn := hDb.trans_le hg
  refine ⟨div_nonneg hf.1 hgn.le, ?_⟩
  rw [power_sub hn, div_mul_div_comm]
  exact div_le_div₀ (by positivity [power_nonneg n a]) hf.2 hDb hg

lemma Lower.div {f g : ℕ → ℝ} {a b : ℝ} (hf : Lower f a) (hg : Upper g b)
    (hgpos : ∀ᶠ n in atTop, 0 < g n) : Lower (fun n ↦ f n / g n) (a - b) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C / D, div_pos hC hD, ?_⟩
  filter_upwards [hf, hg, hgpos, eventually_ge_atTop (1 : ℕ)] with n hf hg hgn hn
  rw [power_sub hn, div_mul_div_comm]
  exact div_le_div₀ ((mul_nonneg hC.le (power_nonneg n a)).trans hf) hf hgn hg.2

lemma Upper.rpow {f : ℕ → ℝ} {a b : ℝ} (hf : Upper f a) (hb : 0 ≤ b) :
    Upper (fun n ↦ f n ^ b) (a * b) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C ^ b, Real.rpow_pos_of_pos hC _, hf.mono fun n hfn ↦ ⟨Real.rpow_nonneg hfn.1 _, ?_⟩⟩
  rw [← power_rpow, ← Real.mul_rpow hC.le (power_nonneg n a)]
  exact Real.rpow_le_rpow hfn.1 hfn.2 hb

lemma Upper.pow {f : ℕ → ℝ} {a : ℝ} (hf : Upper f a) (k : ℕ) :
    Upper (fun n ↦ f n ^ k) (a * k) := by
  simpa only [Real.rpow_natCast] using hf.rpow (Nat.cast_nonneg (α := ℝ) k)

lemma Upper.ceil {f : ℕ → ℝ} {a : ℝ} (hf : Upper f a) (ha : 0 ≤ a) :
    Upper (fun n ↦ (⌈f n⌉₊ : ℝ)) a := by
  have ⟨_, _, hf₀⟩ := hf
  refine ((hf.add (Upper.const zero_le_one)).weaken (max_le le_rfl ha)).of_le ?_
  exact hf₀.mono fun n h ↦ ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one h.1).le⟩

lemma Lower.ceil {f : ℕ → ℝ} {a : ℝ} (hf : Lower f a) :
    Lower (fun n ↦ (⌈f n⌉₊ : ℝ)) a :=
  hf.of_le (Eventually.of_forall fun _ ↦ Nat.le_ceil _)

lemma Upper.floor {f : ℕ → ℝ} {a : ℝ} (hf : Upper f a) :
    Upper (fun n ↦ (⌊f n⌋₊ : ℝ)) a := by
  have ⟨_, _, hf'⟩ := hf
  exact hf.of_le (hf'.mono fun _ h ↦ ⟨Nat.cast_nonneg _, Nat.floor_le h.1⟩)

lemma Lower.floor {f : ℕ → ℝ} {a : ℝ} (hf : Lower f a) (ha : 0 < a) :
    Lower (fun n ↦ (⌊f n⌋₊ : ℝ)) a := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C / 2, div_pos hC (by norm_num), ?_⟩
  filter_upwards [hf, (power_tendsto_atTop ha).eventually_ge_atTop (2 / C)] with n h hn
  have hb : 2 ≤ C * power n a := by
    rw [mul_comm]; exact (div_le_iff₀ hC).mp hn
  linarith only [hb, h, Nat.lt_floor_add_one (f n)]

/-- The strict eventual comparison between powers with different exponents. -/
lemma Upper.lt_lower {f g : ℕ → ℝ} {a b : ℝ} (hf : Upper f a) (hg : Lower g b) (hab : a < b) :
    ∀ᶠ n in atTop, f n < g n := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  filter_upwards [hf, hg, eventually_ge_atTop (1 : ℕ),
    (power_tendsto_atTop (sub_pos.mpr hab)).eventually_gt_atTop (C / D)] with n hf hg hn h
  have h' : C < D * power n (b - a) := by
    rw [mul_comm]; exact (div_lt_iff₀ hD).mp h
  refine hf.2.trans_lt (lt_of_lt_of_le ?_ hg)
  calc
    C * power n a < (D * power n (b - a)) * power n a :=
      mul_lt_mul_of_pos_right h' (power_pos hn a)
    _ = D * power n b := by rw [mul_assoc, ← power_add hn, sub_add_cancel]

/-- A polynomially growing positive budget eventually exceeds the logarithm of
another polynomially bounded quantity. -/
lemma Upper.log_lt_lower {f g : ℕ → ℝ} {a b ε : ℝ} (hf : Upper f a) (hg : Lower g b)
    (hε : 0 < ε) (he : a * ε < b) : ∀ᶠ n in atTop, Real.log (f n) < g n := by
  have h := ((hf.rpow hε.le).div (Lower.const hε)).lt_lower hg (by simpa using he)
  obtain ⟨C, hC, hf⟩ := hf
  filter_upwards [h, hf] with n hn hf
  exact (Real.log_le_rpow_div hf.1 hε).trans_lt hn

end Erdos184.HighMinScale
