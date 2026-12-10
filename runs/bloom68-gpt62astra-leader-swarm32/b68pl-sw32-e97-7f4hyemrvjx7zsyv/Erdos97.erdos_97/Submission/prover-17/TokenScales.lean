import Mathlib

/-! # Two-scale parameter choices for a six-stage configuration

The two low components are determined by the sum and weighted second moment.
The last lemma combines a finite coarse separation with a fine strict quadratic
inequality inside each coarse cell.
-/

namespace TokenScales
open Filter Set Topology
open scoped BigOperators

noncomputable section

/-- Sum of signed high components before scaling. -/
def G (B : Fin 4 → ℝ) : ℝ := B 0 + B 1 - B 2 - B 3

/-- Magnitude squared of the four-component high vector. -/
def E (B : Fin 4 → ℝ) : ℝ := ∑ l, B l ^ 2

/-- Discriminant in the low-component pair. -/
def rad (D : ℝ) (B : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  2*D - (1-t^2)*E B - t^2*(G B)^2

def low (D : ℝ) (B : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (-t * G B + Real.sqrt (rad D B t)) / 2

def low' (D : ℝ) (B : Fin 4 → ℝ) (t : ℝ) : ℝ := -low D B t - t * G B

/-- Stage-order: low, U, V, low', -W, -X. -/
def delta (D : ℝ) (B : Fin 4 → ℝ) (t : ℝ) : Fin 6 → ℝ :=
  ![low D B t, t*B 0, t*B 1, low' D B t, -(t*B 2), -(t*B 3)]

/-- Low curvature `t²` and high curvature `(1−t²)/2`. -/
def kap (t : ℝ) : Fin 6 → ℝ :=
  ![t^2, (1-t^2)/2, (1-t^2)/2, t^2, (1-t^2)/2, (1-t^2)/2]

lemma continuous_rad (D : ℝ) (B : Fin 4 → ℝ) : Continuous (rad D B) := by
  unfold rad
  fun_prop

lemma continuous_low (D : ℝ) (B : Fin 4 → ℝ) : Continuous (low D B) := by
  unfold low rad
  fun_prop

@[simp] lemma rad_zero (D : ℝ) (B : Fin 4 → ℝ) : rad D B 0 = 2*D - E B := by
  simp [rad]

@[simp] lemma low_zero (D : ℝ) (B : Fin 4 → ℝ) :
    low D B 0 = Real.sqrt ((D - E B / 2) / 2) := by
  unfold low
  simp only [rad_zero, neg_zero, zero_mul, zero_add]
  rw [show (D - E B / 2) / 2 = (2*D - E B) / 4 by ring,
    Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
  congr 1
  norm_num

lemma tendsto_low (D : ℝ) (B : Fin 4 → ℝ) :
    Tendsto (low D B) (𝓝[>] 0) (𝓝 (Real.sqrt ((D - E B / 2) / 2))) := by
  simpa only [low_zero] using ((continuous_low D B).continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto

lemma eventually_rad_pos (D : ℝ) (B : Fin 4 → ℝ) (hD : E B < 2*D) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < rad D B t := by
  have hi : Tendsto (rad D B) (𝓝[>] 0) (𝓝 (2 * D - E B)) := by
    simpa only [rad_zero] using ((continuous_rad D B).continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  exact hi.eventually_const_lt (sub_pos.mpr hD)

lemma low'_lt_low {D : ℝ} {B : Fin 4 → ℝ} {t : ℝ} (h : 0 < rad D B t) :
    low' D B t < low D B t := by
  unfold low' low
  linarith [Real.sqrt_pos.2 h]

lemma sum_delta (D : ℝ) (B : Fin 4 → ℝ) (t : ℝ) : (∑ l, delta D B t l) = 0 := by
  simp [Fin.sum_univ_succ, delta, low', G]; ring

lemma low_energy {D : ℝ} {B : Fin 4 → ℝ} {t : ℝ} (h : 0 ≤ rad D B t) :
    (low D B t)^2 + (low' D B t)^2 + ((1-t^2)/2)*E B = D := by
  have hs := Real.sq_sqrt h
  unfold low' low
  calc _ = ((Real.sqrt (rad D B t))^2 +t^2*(G B)^2+(1-t^2)*E B)/2 := by ring
       _ = D := by rw [hs]; unfold rad; ring

lemma sum_energy {D : ℝ} {B : Fin 4 → ℝ} {t : ℝ} (h : 0 ≤ rad D B t) :
    (∑ l, kap t l * (delta D B t l)^2) = t^2 * D := by
  conv_rhs => rw [← low_energy h]
  simp [Fin.sum_univ_succ, delta, kap, E]; ring

lemma finite_rad_pos {ι : Type*} [Finite ι] (D : ℝ) (B : ι → Fin 4 → ℝ)
    (h : ∀ i, E (B i) < 2*D) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 < rad D (B i) t := by
  exact eventually_all.2 <| fun i => eventually_rad_pos D _ (h i)

/-- For a fixed macro site, two distinct coarse cells separate already at order
zero. Within one coarse cell a strict estimate on the fine flags suffices. `H`
may include arbitrary offsets shared inside a cell. -/
theorem eventually_separated {ι α β : Type*} [Finite ι]
    (site : ι → α) (cell : ι → β) (coarse : β → ℝ) (fine : ι → ℝ)
    (T H h : ℝ → ι → ℝ)
    (ht : ∀ i, Tendsto (fun t => T t i) (𝓝[>] 0) (𝓝 (coarse (cell i))))
    (hh : ∀ i, Tendsto (fun t => H t i) (𝓝[>] 0) (𝓝 0))
    (distinct : ∀ i j, site i = site j → cell i ≠ cell j → coarse (cell i) ≠ coarse (cell j))
    (within : ∀ i j, i ≠ j → site i = site j → cell i = cell j →
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        T t j - T t i = t*(fine j - fine i) ∧
        H t j - H t i = t^2*(h t j - h t i) ∧
        |h t j - h t i| < (fine j - fine i)^2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → site i = site j →
      |H t j - H t i| < (T t j - T t i)^2 := by
  classical
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h _ => (h hij).elim
  by_cases hs : site i = site j
  · by_cases hc : cell i = cell j
    · filter_upwards [within i j hij hs hc, self_mem_nhdsWithin (α := ℝ) (a := 0) (s := Ioi 0)] with t hw hp
      intro _ _
      rw [hw.1, hw.2.1, abs_mul, abs_of_nonneg (sq_nonneg t), mul_pow]
      exact mul_lt_mul_of_pos_left hw.2.2 (sq_pos_of_pos hp)
    · have ht' := ((ht j).sub (ht i)).pow 2
      have hh' := ((hh j).sub (hh i)).abs
      have hd := (distinct i j hs hc).symm
      have hpos : |(0:ℝ)-0| < (coarse (cell j)-coarse (cell i))^2 := by
        simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr hd)
      filter_upwards [hh'.eventually_lt ht' hpos] with t hgood
      exact fun _ _ => hgood
  · exact Eventually.of_forall fun _ _ h => (hs h).elim

end
end TokenScales
