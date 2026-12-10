import Submission.Proof.CoreWeights

/-! Explicit constant arithmetic, independent of graphs and family cardinality. -/
namespace TripleCore

/-- Good-vertex threshold implies the hypothesis of the dominant-triple theorem. -/
theorem good_energy_threshold {μ d E r m : ℝ} (hμ : 0 < μ) (hr : 3 ≤ r) (hm : 1 ≤ m)
    (hd : 7 * μ / 8 ≤ d) (hE : E ≤ μ^2 / (24 * r * m^2)) :
    E ≤ d^2 / (16 * r * m^2) := by
  have hp : 0 < r * m^2 := by positivity
  apply hE.trans
  have hh : 16 * μ^2 ≤ 24 * d^2 := by nlinarith [sq_nonneg (d - 7 * μ / 8)]
  apply (div_le_div_iff₀ (by positivity : 0 < 24 * r * m^2)
    (by positivity : 0 < 16 * r * m^2)).mpr
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hh)]

/-- Near-regular division costs at most the useful integral factor five. -/
theorem deficit_five {μ d E m a : ℝ} (hμ : 0 < μ) (hm : 0 ≤ m) (hE : 0 ≤ E)
    (hd : 7 * μ / 8 ≤ d) (hb : d - a ≤ 4 * m * E / d) :
    d - a ≤ 5 * m * E / μ := by
  have hdpos : 0 < d := by linarith
  apply hb.trans
  apply (div_le_div_iff₀ hdpos hμ).mpr
  have hp : 0 ≤ m * E := mul_nonneg hm hE
  nlinarith [mul_nonneg hp (show 0 ≤ 5 * d - 4 * μ by linarith)]

/-- Good cores carry at least 3μ/4; both R≥3 and M≥1 are explicit. -/
theorem good_core_heavy {μ d E r m a : ℝ} (hμ : 0 < μ) (hr : 3 ≤ r) (hm : 1 ≤ m)
    (hd : 7 * μ / 8 ≤ d) (hE0 : 0 ≤ E) (hE : E ≤ μ^2 / (24 * r * m^2))
    (hb : d - a ≤ 4 * m * E / d) : 3 * μ / 4 ≤ a := by
  have hb5 := deficit_five hμ (by linarith : 0 ≤ m) hE0 hd hb
  have he : E * (24 * r * m^2) ≤ μ^2 :=
    (le_div_iff₀ (by positivity : 0 < 24 * r * m^2)).mp hE
  have hrm : 3 ≤ r * m := by nlinarith
  have hEm : 0 ≤ E * m := mul_nonneg hE0 (by linarith)
  have hc : 40 * m * E ≤ μ^2 := by
    nlinarith [mul_nonneg hEm (show 0 ≤ 24 * r * m - 40 by nlinarith)]
  have hf : 5 * m * E / μ ≤ μ / 8 := (div_le_iff₀ hμ).mpr (by nlinarith)
  linarith

/-- Two heavy cores overlapping at a good vertex have incompatible local energy. -/
theorem good_overlap_contradiction {μ d E a b c r m : ℝ}
    (hμ : 0 < μ) (hr : 3 ≤ r) (hm : 1 ≤ m)
    (hd : d ≤ 9 * μ / 8) (ha : 3 * μ / 4 ≤ a) (hb : 3 * μ / 4 ≤ b)
    (hc : a + b ≤ d + c) (hcsq : c^2 ≤ E)
    (hE : E ≤ μ^2 / (24 * r * m^2)) : False := by
  have hcm : 3 * μ / 8 ≤ c := by linarith
  have hrm : 72 ≤ 24 * r * m^2 := by nlinarith [sq_nonneg (m - 1)]
  have hE' : E ≤ μ^2 / 72 := hE.trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hrm)
  nlinarith [sq_nonneg (c - 3 * μ / 8)]

/-- The exact degree-exception inequality, valid outside the near-regular interval. -/
theorem degree_exception {μ d : ℝ} (hμ : 0 < μ)
    (h : d < 7 * μ / 8 ∨ 9 * μ / 8 < d) : d * μ ≤ 72 * (d - μ)^2 := by
  rcases h with h | h
  · have h1 : 0 ≤ 9 * μ / 8 - d := by linarith
    have h2 : 0 ≤ 8 * μ / 9 - d := by linarith
    nlinarith [mul_nonneg h1 h2]
  · have h1 : 0 ≤ d - 9 * μ / 8 := by linarith
    have h2 : 0 ≤ d - 8 * μ / 9 := by linarith
    nlinarith [mul_nonneg h1 h2]

/-- Energy exceptions are paid using their actual load and the fixed rank threshold. -/
theorem energy_exception {μ d E r m : ℝ} (hμ : 0 < μ) (hr : 3 ≤ r) (hm : 1 ≤ m)
    (hd : d ≤ 9 * μ / 8) (hE : μ^2 / (24 * r * m^2) < E) :
    d * μ ≤ 27 * r * m^2 * E := by
  have he := (div_lt_iff₀ (by positivity : 0 < 24 * r * m^2)).mp hE
  nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hd)]

/-- Constants of the uniform incidence modulus. -/
noncomputable def incidenceA (R : ℕ) : ℝ := 72 * (1 + 3 * (R : ℝ) / 2)
noncomputable def incidenceB (R : ℕ) : ℝ :=
  27 * (R : ℝ)^2 * (multiplicity R : ℝ)^2 * (1 + 3 * (R : ℝ) / 2) + 5 * R * multiplicity R
noncomputable def repairModulus (R : ℕ) : ℝ := 8 * incidenceB R

end TripleCore
