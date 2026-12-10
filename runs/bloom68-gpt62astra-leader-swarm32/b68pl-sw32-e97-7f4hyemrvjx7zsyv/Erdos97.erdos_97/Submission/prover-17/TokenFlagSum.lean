import FormalConjecturesUtil

/-! The signed prefix sum of a six-stage loop splits into a half-cell term and four flags. -/

open scoped BigOperators
namespace TokenFlagSum

abbrev Color := Fin 6
abbrev Rank := Fin 4

/-- The forward half between the low-curvature stages. -/
def positive (l : Color) : Prop := l = 1 ∨ l = 2 ∨ l = 3

/-- The four flags `U,V,W,X` revealed by the stage. -/
def marked (l : Color) (k : Rank) : Prop :=
  (k = 0 ∧ (l = 2 ∨ l = 3)) ∨ (k = 1 ∧ l = 3) ∨
  (k = 2 ∧ l = 4) ∨ (k = 3 ∧ (l = 4 ∨ l = 5))

instance (c : Color) : Decidable (positive c) := by unfold positive; infer_instance
instance (c : Color) (k : Rank) : Decidable (marked c k) := by unfold marked; infer_instance

/-- Sum of stages before `l`, as used in logarithmic coordinates for the product. -/
def pre (d : Color → ℝ) (l : Color) : ℝ := ∑ k : Color, if k < l then d k else 0

/-- Interpreting the last two high stages in reverse. -/
def signedHigh (d : Color → ℝ) : Rank → ℝ := ![d 1, d 2, -d 4, -d 5]

private theorem pre_split (d : Color → ℝ) (l : Color) (hz : ∑ k, d k = 0) :
    pre d l = (if positive l then d 0 else 0) +
      ∑ k : Rank, if marked l k then signedHigh d k else 0 := by
  classical
  simp only [Fin.sum_univ_six] at hz
  fin_cases l <;> simp (config := {decide := true}) [pre, marked, signedHigh,
    Fin.sum_univ_six, Fin.sum_univ_four, Matrix.cons_val] <;> linarith

/-- Add a token's prefixes, the log-product chart for a whole label. -/
def moment {ι : Type*} [Fintype ι] (a : ι → Color) (d : ι → Color → ℝ) : ℝ :=
  ∑ j, pre (d j) (a j)

/-- Generic finite-sum identity, independent of the label multiplicities or asymptotics.
The external half and flag sets need only satisfy the indicated membership criteria. -/
theorem sum_split {ι : Type*} [Fintype ι] (a : ι → Color) (d : ι → Color → ℝ)
    (half : Finset ι) (flag : Finset (ι × Rank))
    (hhalf : ∀ j, j ∈ half ↔ positive (a j))
    (hflag : ∀ q : ι × Rank, q ∈ flag ↔ marked (a q.1) q.2)
    (hz : ∀ j, ∑ k, d j k = 0) :
    moment a d = ∑ j ∈ half, d j 0 + ∑ q ∈ flag, signedHigh (d q.1) q.2 := by
  classical
  have hp : half = Finset.univ.filter (fun j => positive (a j)) := by
    ext j
    simp [hhalf]
  have hq : flag = Finset.univ.filter (fun q : ι × Rank => marked (a q.1) q.2) := by
    ext q
    simp [hflag]
  dsimp [moment]
  simp_rw [fun j => pre_split (d j) (a j) (hz j)]
  rw [hp, hq, Finset.sum_add_distrib]
  simp [Finset.sum_filter, Fintype.sum_prod_type]

/-- Scaled high increments permit one common factor to be taken outside the flag sum. -/
theorem scaled {ι : Type*} [Fintype ι] (a : ι → Color) (d : ι → Color → ℝ)
    (half : Finset ι) (flag : Finset (ι × Rank)) (s : ℝ) (w : ι × Rank → ℝ)
    (hhalf : ∀ j, j ∈ half ↔ positive (a j))
    (hflag : ∀ q : ι × Rank, q ∈ flag ↔ marked (a q.1) q.2)
    (hz : ∀ j, ∑ k, d j k = 0)
    (hw : ∀ q : ι × Rank, signedHigh (d q.1) q.2 = s * w q) :
    moment a d = ∑ j ∈ half, d j 0 + s * ∑ q ∈ flag, w q := by
  rw [sum_split _ _ _ _ hhalf hflag hz, Finset.mul_sum]
  simp_rw [hw]

/-- The packed hypothesis in `scaled` reduces to four uncoupled stage equalities. -/
theorem scaled_slots {ι : Type*} [Fintype ι] (a : ι → Color) (d : ι → Color → ℝ)
    (half : Finset ι) (flag : Finset (ι × Rank)) (s : ℝ) (w : ι × Rank → ℝ)
    (hhalf : ∀ j, j ∈ half ↔ positive (a j))
    (hflag : ∀ q : ι × Rank, q ∈ flag ↔ marked (a q.1) q.2)
    (hz : ∀ j, ∑ k, d j k = 0)
    (h1 : ∀ j, d j 1 = s * w (j,0)) (h2 : ∀ j, d j 2 = s * w (j,1))
    (h4 : ∀ j, -d j 4 = s * w (j,2)) (h5 : ∀ j, -d j 5 = s * w (j,3)) :
    moment a d = ∑ j ∈ half, d j 0 + s * ∑ q ∈ flag, w q := by
  apply scaled a d half flag s w hhalf hflag hz
  rintro ⟨j, k⟩
  fin_cases k
  · exact h1 j
  · exact h2 j
  · exact h4 j
  · exact h5 j

theorem pre_eq_sum_Iio (d : Color → ℝ) (l : Color) : pre d l = ∑ k ∈ Finset.Iio l, d k := by
  classical
  have h : Finset.Iio l = Finset.univ.filter (· < l) := by ext; simp
  simp [pre, h, Finset.sum_filter]

/-- The two exact coarse/fine moments used in the tangent-plane separation test. `w` holds the
positive lexicographic flag magnitudes `U,V,W,X`, and `c` holds the signed height coefficients. -/
theorem moment_chart {ι : Type*} [Fintype ι] (a : ι → Color) (d h : ι → Color → ℝ)
    (half : Finset ι) (flag : Finset (ι × Rank)) (t : ℝ) (w : ι × Rank → ℝ) (c : Rank → ℝ)
    (hhalf : ∀ j, j ∈ half ↔ positive (a j))
    (hflag : ∀ q : ι × Rank, q ∈ flag ↔ marked (a q.1) q.2)
    (hdz : ∀ j, ∑ k, d j k = 0) (hhz : ∀ j, ∑ k, h j k = 0)
    (hd1 : ∀ j, d j 1 = t * w (j,0)) (hd2 : ∀ j, d j 2 = t * w (j,1))
    (hd4 : ∀ j, d j 4 = -(t * w (j,2))) (hd5 : ∀ j, d j 5 = -(t * w (j,3)))
    (hh1 : ∀ j, h j 1 = t^2 * (c 0 * w (j,0)^2)) (hh2 : ∀ j, h j 2 = t^2 * (c 1 * w (j,1)^2))
    (hh4 : ∀ j, h j 4 = -(t^2 * (c 2 * w (j,2)^2)))
    (hh5 : ∀ j, h j 5 = -(t^2 * (c 3 * w (j,3)^2))) :
    moment a d = ∑ j ∈ half, d j 0 + t * ∑ q ∈ flag, w q ∧
    moment a h = ∑ j ∈ half, h j 0 + t^2 * ∑ q ∈ flag, c q.2 * w q^2 := by
  constructor
  · apply scaled_slots a d half flag t w hhalf hflag hdz hd1 hd2 <;> simp [hd4, hd5]
  · apply scaled_slots a h half flag (t^2) (fun q => c q.2 * w q^2) hhalf hflag hhz hh1 hh2 <;>
      simp [hh4, hh5]

end TokenFlagSum
