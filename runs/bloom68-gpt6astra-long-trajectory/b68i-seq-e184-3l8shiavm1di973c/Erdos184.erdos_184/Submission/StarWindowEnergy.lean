import FormalConjecturesUtil

/-!
# Finite graph energy and neighbor averaging for local star windows

This independent foundation uses the actual simple graph, not an assumed
spectral or routing certificate. Energy counts each undirected edge once.
The main estimate `residual_energy_le` is the quadratic-form version of
`L D⁻¹ L ≤ 2 L`. It also handles isolated vertices (division by zero is zero).
No probability, concentration, or consumer theorem is assumed here.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators

noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Directed edge energy, zero off the actual adjacency relation. -/
def edgeEnergy (f : V → ℝ) (v w : V) : ℝ :=
  if G.Adj v w then (f v - f w) ^ 2 else 0

/-- Energy of the full original star at one label. -/
def starEnergy (f : V → ℝ) (v : V) : ℝ :=
  ∑ w, edgeEnergy G f v w

/-- Ordinary unnormalized Laplacian energy; an undirected edge is counted once. -/
def energy (f : V → ℝ) : ℝ := (∑ v, starEnergy G f v) / 2

/-- Original-reference neighbor average. -/
def average (f : V → ℝ) (v : V) : ℝ :=
  (∑ w ∈ G.neighborFinset v, f w) / (G.degree v : ℝ)

/-- The normalized Laplacian applied to a function. -/
def residual (f : V → ℝ) (v : V) : ℝ := f v - average G f v

/-- Sum of physical star energies, so edges internal to the mask are counted twice. -/
def starMask (Z : Finset V) (f : V → ℝ) : ℝ := ∑ v ∈ Z, starEnergy G f v

/-- The full smoothed-star quadratic form, including any forbidden interiors in `Z`. -/
def smoothedMask (Z : Finset V) (f : V → ℝ) : ℝ := starMask G Z (average G f)

lemma edgeEnergy_nonneg (f : V → ℝ) (v w : V) : 0 ≤ edgeEnergy G f v w := by
  unfold edgeEnergy
  split_ifs <;> positivity

lemma edgeEnergy_symm (f : V → ℝ) (v w : V) :
    edgeEnergy G f v w = edgeEnergy G f w v := by
  by_cases h : G.Adj v w
  · simp only [edgeEnergy, h, G.adj_comm w v, if_true]
    ring
  · simp [edgeEnergy, h, G.adj_comm w v]

lemma starEnergy_nonneg (f : V → ℝ) (v : V) : 0 ≤ starEnergy G f v :=
  Finset.sum_nonneg fun w _ => edgeEnergy_nonneg G f v w

lemma energy_nonneg (f : V → ℝ) : 0 ≤ energy G f := by
  exact div_nonneg (Finset.sum_nonneg fun v _ => starEnergy_nonneg G f v) (by norm_num)

lemma starMask_nonneg (Z : Finset V) (f : V → ℝ) : 0 ≤ starMask G Z f :=
  Finset.sum_nonneg fun v _ => starEnergy_nonneg G f v

lemma starEnergy_eq_sum_neighbors (f : V → ℝ) (v : V) :
    starEnergy G f v = ∑ w ∈ G.neighborFinset v, (f v - f w) ^ 2 := by
  simp only [starEnergy, edgeEnergy, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]

lemma sum_starEnergy (f : V → ℝ) : ∑ v, starEnergy G f v = 2 * energy G f := by
  unfold energy
  ring

/-- The finite-sum energy is exactly Mathlib's Laplacian quadratic form. -/
lemma energy_eq_lapMatrix (f : V → ℝ) :
    energy G f = Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) f f := by
  rw [SimpleGraph.lapMatrix_toLinearMap₂']
  rfl

lemma degree_mul_residual (f : V → ℝ) (v : V) :
    (G.degree v : ℝ) * residual G f v =
      ∑ w ∈ G.neighborFinset v, (f v - f w) := by
  by_cases hd : G.degree v = 0
  · have he : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp (by simpa using hd)
    simp [hd, he]
  · have hd' : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast hd
    simp only [residual, average, Finset.sum_sub_distrib, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    field_simp

/-- Pointwise Cauchy--Schwarz for the actual neighbor row. No lower degree is needed. -/
lemma degree_mul_residual_sq_le_star (f : V → ℝ) (v : V) :
    (G.degree v : ℝ) * residual G f v ^ 2 ≤ starEnergy G f v := by
  by_cases hd : G.degree v = 0
  · simpa [hd] using starEnergy_nonneg G f v
  · have hp : (0 : ℝ) < G.degree v := by exact_mod_cast Nat.pos_of_ne_zero hd
    have hcs := (sq_sum_le_card_mul_sum_sq
      (s := G.neighborFinset v) (f := fun w => f v - f w) :
      (∑ w ∈ G.neighborFinset v, (f v - f w)) ^ 2 ≤
        ((G.neighborFinset v).card : ℝ) *
          ∑ w ∈ G.neighborFinset v, (f v - f w) ^ 2)
    rw [SimpleGraph.card_neighborFinset_eq_degree, ← starEnergy_eq_sum_neighbors,
      ← degree_mul_residual] at hcs
    have hmul : (G.degree v : ℝ) *
        ((G.degree v : ℝ) * residual G f v ^ 2) ≤
          (G.degree v : ℝ) * starEnergy G f v := by nlinarith [hcs]
    exact (mul_le_mul_iff_right₀ hp).mp hmul

/-- `L D⁻¹ L ≤ 2 L`, without spectral theory and without excluding isolates. -/
theorem residual_energy_le (f : V → ℝ) :
    (∑ v, (G.degree v : ℝ) * residual G f v ^ 2) ≤ 2 * energy G f := by
  rw [← sum_starEnergy]
  exact Finset.sum_le_sum fun v _ => degree_mul_residual_sq_le_star G f v

/-- Uniform positive minimum degree converts the weighted residual estimate to Euclidean energy. -/
theorem sum_residual_sq_le (f : V → ℝ) {d : ℝ} (hd : 0 < d)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) :
    (∑ v, residual G f v ^ 2) ≤ (2 / d) * energy G f := by
  have h := calc
    d * (∑ v, residual G f v ^ 2) = ∑ v, d * residual G f v ^ 2 := Finset.mul_sum ..
    _ ≤ ∑ v, (G.degree v : ℝ) * residual G f v ^ 2 := by
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hdegree v) (sq_nonneg _)
    _ ≤ 2 * energy G f := residual_energy_le G f
  apply (le_of_mul_le_mul_left ?_ hd)
  calc
    d * (∑ v, residual G f v ^ 2) ≤ 2 * energy G f := h
    _ = d * ((2 / d) * energy G f) := by field_simp

/-- Monotonicity refers to actual edge inclusion, with the vertex labels fixed. -/
theorem energy_mono {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G)
    (f : V → ℝ) : energy H f ≤ energy G f := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro w _
  by_cases h : H.Adj v w
  · simp [edgeEnergy, h, hHG h]
  · simpa [edgeEnergy, h] using edgeEnergy_nonneg G f v w

/-- Pointwise connection between the combinatorial normalized operator and Mathlib's matrix. -/
lemma lapMatrix_mulVec_eq_degree_residual (f : V → ℝ) (v : V) :
    ((G.lapMatrix ℝ).mulVec f) v = (G.degree v : ℝ) * residual G f v := by
  rw [degree_mul_residual, SimpleGraph.lapMatrix_mulVec_apply]
  simp [Finset.sum_sub_distrib]

lemma energy_eq_dotProduct (f : V → ℝ) :
    energy G f = dotProduct f ((G.lapMatrix ℝ).mulVec f) := by
  rw [energy_eq_lapMatrix, Matrix.toLinearMap₂'_apply']

lemma laplacian_bilinear_symm (f g : V → ℝ) :
    dotProduct f ((G.lapMatrix ℝ).mulVec g) =
      dotProduct g ((G.lapMatrix ℝ).mulVec f) := by
  simpa only [(G.isSymm_lapMatrix (R := ℝ)).eq] using
    Matrix.dotProduct_transpose_mulVec (G.lapMatrix ℝ) f g

lemma energy_add (f g : V → ℝ) :
    energy G (f + g) = energy G f +
      2 * dotProduct g ((G.lapMatrix ℝ).mulVec f) + energy G g := by
  simp only [energy_eq_dotProduct, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [laplacian_bilinear_symm G f g]
  ring

/-- Adding an arbitrary constant changes no graph energy. -/
lemma energy_sub_const (f : V → ℝ) (c : ℝ) :
    energy G (fun v => f v - c) = energy G f := by
  unfold energy starEnergy edgeEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  ring

/-- Coordinate-vector testing recovers the ACTUAL degree, with no spectral convention. -/
lemma energy_single (v : V) : energy G (Pi.single v (1 : ℝ)) = (G.degree v : ℝ) := by
  rw [energy_eq_dotProduct, single_dotProduct, one_mul, SimpleGraph.lapMatrix_mulVec_apply]
  have hz : (∑ w ∈ G.neighborFinset v, Pi.single v (1 : ℝ) w) = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    have hne : w ≠ v := by
      intro he
      subst w
      exact G.irrefl ((G.mem_neighborFinset v v).mp hw)
    simp [hne]
  simp [hz]

/-- A quadratic committed-edge budget bounds each actual committed degree. -/
theorem degree_le_of_energy_le (J : SimpleGraph V) [DecidableRel J.Adj] {θ : ℝ}
    (h : ∀ f : V → ℝ, energy J f ≤ θ * energy G f) (v : V) :
    (J.degree v : ℝ) ≤ θ * (G.degree v : ℝ) := by
  simpa only [energy_single] using h (Pi.single v (1 : ℝ))

end StarWindow

