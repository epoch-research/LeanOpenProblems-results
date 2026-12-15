import Submission.VdcSums

/-! Smooth phases and how differencing changes their size parameter. -/

noncomputable section
namespace ET.Vdc
open Finset ComplexConjugate

/-- `F 0` is the phase and `F j` supplies its `j`th derivative on `[0,R]`.
The size of the `j`th derivative for `j ≥ 1` is comparable to `T/M^j`. -/
structure Smooth (M T R : ℝ) (L U : ℕ → ℝ) (F : ℕ → ℝ → ℝ) : Prop where
  deriv : ∀ j x, 0 ≤ x → x ≤ R → HasDerivAt (F j) (F (j+1) x) x
  size : ∀ j x, 0 ≤ x → x ≤ R →
    L j * T / M^(j+1) ≤ |F (j+1) x| ∧ |F (j+1) x| ≤ U j * T / M^(j+1)

/-- Difference of translates, at each derivative order. -/
def diff (F : ℕ → ℝ → ℝ) (a b : ℝ) (j : ℕ) (x : ℝ) := F j (x+b) - F j (x+a)

def sample (z : ℂ) (F : ℕ → ℝ → ℝ) (i : ℕ) := z^i * wave (F 0 i)

def block (N : ℕ) (z : ℂ) (F : ℕ → ℝ → ℝ) := ∑ i ∈ range N, sample z F i

variable {M T R : ℝ} {L U : ℕ → ℝ} {F : ℕ → ℝ → ℝ}

private lemma Smooth.increment (h : Smooth M T R L U F) (j : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ R) :
    L j * T / M^(j+1) * (y-x) ≤ |F j y - F j x| ∧
      |F j y - F j x| ≤ U j * T / M^(j+1) * (y-x) := by
  have hd (z : ℝ) (hz : z ∈ Set.Icc x y) := h.deriv j z (hx.trans hz.1) (hz.2.trans hy)
  obtain ⟨z, hz, eq⟩ := exists_hasDerivAt_eq_slope (F j) (F (j+1)) hxy
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Set.Ioo_subset_Icc_self hz))
  have hp := sub_pos.mpr hxy
  rw [← (eq_div_iff hp.ne').mp eq, abs_mul, abs_of_pos hp]
  have hs := h.size j z (hx.trans hz.1.le) (hz.2.le.trans hy)
  exact ⟨mul_le_mul_of_nonneg_right hs.1 hp.le, mul_le_mul_of_nonneg_right hs.2 hp.le⟩

/-- Mean value applied separately at each derivative order gives a new smooth phase. -/
theorem Smooth.difference (h : Smooth M T R L U F) {a b R' : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : R' + b ≤ R) :
    Smooth M (T * (b-a) / M) R' (fun j => L (j+1)) (fun j => U (j+1)) (diff F a b) := by
  constructor
  · intro j x hx hx'
    have h₁ := h.deriv j (x+b) (add_nonneg hx (ha.trans hab.le)) (by linarith)
    have h₂ := h.deriv j (x+a) (add_nonneg hx ha) (by linarith)
    exact (h₁.comp_add_const x b).sub (h₂.comp_add_const x a)
  · intro j x hx hx'
    have hi := h.increment (j+1) (add_nonneg hx ha) (add_lt_add_right hab x) (by linarith)
    have scale (c : ℝ) : c * (T * (b-a) / M) / M^(j+1) =
        c * T / M^(j+1+1) * (b-a) := by rw [pow_succ M (j+1)]; ring
    rw [add_sub_add_left_eq_sub] at hi
    rw [scale, scale]
    exact hi

private lemma Smooth.unit (h : Smooth M T R L U F) {x : ℝ} (hx : 0 ≤ x) (hx' : x+1 ≤ R) :
    L 0 * T / M ≤ |F 0 (x+1) - F 0 x| ∧ |F 0 (x+1) - F 0 x| ≤ U 0 * T / M := by
  simpa using h.increment 0 hx (by linarith : x < x+1) hx'

/-- Threshold for estimating a phase with `P² ≤ T ≤ M/P`. -/
def cutoff (L U : ℕ → ℝ) := max (U 0) (4 / L 0 + 8 * U 1 / (L 0)^2)

theorem Smooth.slow {P : ℝ} {N : ℕ} (h : Smooth M T R L U F)
    (hL : 0 < L 0) (hU : 0 < U 1) (hM : 1 ≤ M) (hR : 3*M ≤ R)
    (hP : 0 < P) (hC : cutoff L U ≤ P) (ht : P^2 ≤ T) (ht' : T ≤ M/P)
    (hN : (N : ℝ) ≤ 2*M) : ‖block N 1 F‖ ≤ M/P := by
  have hm : 0 < M := by linarith
  have hT : 0 < T := (by positivity : 0 < P^2).trans_le ht
  obtain ⟨hU₀, hC'⟩ := max_le_iff.mp hC
  have h₁ (i : ℕ) (hi : i ≤ N) :
      L 0 * T / M ≤ |F 0 (i+1 : ℕ) - F 0 i| ∧ |F 0 (i+1 : ℕ) - F 0 i| ≤ 1 := by
    have hu := h.unit (Nat.cast_nonneg i) (by linarith [Nat.cast_le (α := ℝ) |>.mpr hi])
    rw [Nat.cast_add_one]
    refine ⟨hu.1, hu.2.trans ?_⟩
    rw [div_le_iff₀ hm, one_mul]
    calc U 0 * T ≤ P * T := by gcongr
         _ = T * P := mul_comm _ _
         _ ≤ M := (le_div_iff₀ hP).mp ht'
  have hd := h.difference (a := 0) (b := 1) (R' := R-1) le_rfl zero_lt_one (by linarith)
  have h₂ (i : ℕ) (hi : i < N) :
      |(F 0 (i+1+1 : ℕ) - F 0 (i+1 : ℕ)) - (F 0 (i+1 : ℕ) - F 0 i)| ≤ U 1 * (T/M) / M := by
    have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have hu := (hd.unit (Nat.cast_nonneg i) (by linarith)).2
    simpa only [diff, add_zero, sub_zero, mul_one, Nat.cast_add_one] using hu
  calc
    ‖block N 1 F‖ = ‖∑ i ∈ range N, wave (F 0 i)‖ := by simp [block, sample]
    _ ≤ 2 * (2 / (L 0*T/M)) + N * (2 / (L 0*T/M) * (U 1 * (T/M) / M) *
          (2 / (L 0*T/M))) :=
      firstDiscrete (f := fun i => F 0 i) (by positivity) h₁ h₂
    _ ≤ 2 * (2 / (L 0*T/M)) + (2*M) * (2 / (L 0*T/M) * (U 1 * (T/M) / M) *
          (2 / (L 0*T/M))) := by gcongr
    _ = (4 / L 0 + 8 * U 1 / (L 0)^2) * M / T := by field_simp; ring
    _ ≤ P * M / (P^2) := by gcongr
    _ = M/P := by field_simp

private lemma wave_sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg, wave_add]
  simp [wave, ← Complex.exp_conj]

/-- The modulation `z^i` drops out after one step. -/
theorem correlation {z : ℂ} (hz : ‖z‖ = 1) (N j k : ℕ) :
    ‖∑ i ∈ range N, sample z F (i+j) * conj (sample z F (i+k))‖ =
    ‖block N 1 (diff F k j)‖ := by
  have e (i : ℕ) : sample z F (i+j) * conj (sample z F (i+k)) =
      (z^j * conj (z^k)) * sample 1 (diff F k j) i := by
    have hz' : z^i * conj (z^i) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz]; simp
    calc
      _ = (z^i * conj (z^i)) * ((z^j * conj (z^k)) * sample 1 (diff F k j) i) := by
        simp only [sample, pow_add, Nat.cast_add, diff, wave_sub, map_mul, one_pow, one_mul]
        ring
      _ = _ := by rw [hz', one_mul]
  simp_rw [e, ← mul_sum]
  simp [block, hz]

end ET.Vdc
