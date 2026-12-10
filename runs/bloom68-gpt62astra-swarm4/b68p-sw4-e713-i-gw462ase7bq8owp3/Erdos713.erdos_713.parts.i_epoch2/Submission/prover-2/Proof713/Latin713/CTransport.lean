import Submission.Proof713.Latin713.CColumns

/-! Propagating agreement from an anchor column by near commutation. -/

namespace Erdos713.Latin.RowClosure.Columns
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X : Type*} [Fintype X] [Nonempty X] {θ : ℝ} {R : RowSystem X θ} (C : Columns R)

/-- Failure of a row to transport the completed column at `x` to the column at `p x`.
The testing variable in this Hamming distance is the label of another row. -/
def fault (p : Equiv.Perm X) (x : X) : ℝ := hd (p * C.col x) (C.col (p x))

lemma fault_avg (hθ0 : 0 ≤ θ) (p : Equiv.Perm X) (hp : p ∈ R.S) :
    (𝔼 x, C.fault p x) ≤ 5 * θ := by
  let B (x i : X) := flag ((p * C.perm i) x ≠ (C.perm i * p) x)
  have point (x i : X) : flag ((p * C.col x) i ≠ C.col (p x) i) ≤
      C.hole x i + B x i + C.hole (p x) i := by
    apply flag_le_three
    simp only [not_not, Equiv.Perm.mul_apply]
    intro h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have hB : (𝔼 x, 𝔼 i, B x i) ≤ θ := by
    rw [expect_comm]
    apply avg_le
    intro i
    calc (𝔼 x, B x i) = hd (p * C.perm i) (C.perm i * p) := (hd_eq_avg _ _).symm
         _ ≤ θ := R.commute p hp (C.perm i) (C.row i).property
  have hreindex : (𝔼 x, 𝔼 i, C.hole (p x) i) = 𝔼 x, 𝔼 i, C.hole x i :=
    avg_perm p (fun x => 𝔼 i, C.hole x i)
  calc
    (𝔼 x, C.fault p x) = 𝔼 x, 𝔼 i, flag ((p * C.col x) i ≠ C.col (p x) i) := by
      simp only [fault, hd_eq_avg]
    _ ≤ 𝔼 x, 𝔼 i, (C.hole x i + B x i + C.hole (p x) i) :=
      avg_mono fun x => avg_mono (point x)
    _ = (𝔼 x, 𝔼 i, C.hole x i) + (𝔼 x, 𝔼 i, B x i) + (𝔼 x, 𝔼 i, C.hole (p x) i) := by
      simp only [expect_add_distrib]
    _ ≤ 5 * θ := by rw [hreindex]; linarith only [C.hole_avg hθ0, hB]

/-- For fixed anchor `x` and left factor `p`, this relabeling gives the candidate
output row. Crucially it is a *permutation* as the right factor label varies. -/
def relabel (p : Equiv.Perm X) (x : X) : Equiv.Perm X :=
  ((C.col x).trans p).trans (C.col x).symm

omit [Nonempty X] in
lemma col_relabel (p : Equiv.Perm X) (x i : X) :
    C.col x (C.relabel p x i) = p (C.col x i) := by simp [relabel]

lemma col_dist (x y : X) : hd (C.col x) (C.col y) ≤ flag (x ≠ y) := by
  by_cases h : x = y
  · simp [h, flag]
  · simpa only [flag, if_pos h] using hd_le_one (C.col x) (C.col y)

/-- Compare the product and the candidate on a whole completed column. One
transport by each row and two possible holes at the anchor suffice. -/
lemma compare_at (p : Equiv.Perm X) (x i : X) :
    hd (p * C.perm i) (C.perm (C.relabel p x i)) ≤
      C.fault (C.perm i) x + C.fault p (C.perm i x) +
      (C.hole x i + C.hole x (C.relabel p x i)) + C.fault (C.perm (C.relabel p x i)) x := by
  let k := C.relabel p x i
  let r := C.perm i
  let g := C.perm k
  have mid : hd (C.col (p (r x))) (C.col (g x)) ≤ C.hole x i + C.hole x k := by
    apply (C.col_dist _ _).trans
    apply flag_le_two
    simp only [not_not]
    intro hi hk
    exact (congrArg p hi).symm.trans ((C.col_relabel p x i).symm.trans hk)
  have first := hd_triangle (p * (r * C.col x)) (p * C.col (r x)) (C.col (p (r x)))
  rw [hd_mul_left] at first
  have second := hd_triangle (p * (r * C.col x)) (C.col (p (r x))) (C.col (g x))
  have last := hd_triangle (p * (r * C.col x)) (C.col (g x)) (g * C.col x)
  have cancel : hd (p * (r * C.col x)) (g * C.col x) = hd (p * r) g := by
    rw [← mul_assoc, hd_mul_right]
  rw [cancel, hd_comm (C.col (g x)) (g * C.col x)] at last
  change hd (p * r) g ≤ C.fault r x + C.fault p (r x) +
    (C.hole x i + C.hole x k) + C.fault g x
  unfold fault
  linarith only [first, second, last, mid]

/-- Mean approximation cost, uniform in the fixed left factor `p`. Reindexing
by `relabel p x` keeps the candidate's holes and commutation errors unbiased. -/
lemma mean_match (hθ0 : 0 ≤ θ) (p : Equiv.Perm X) (hp : p ∈ R.S) :
    (𝔼 x, 𝔼 i, hd (p * C.perm i) (C.perm (C.relabel p x i))) ≤ 19 * θ := by
  have hr : (𝔼 x, 𝔼 i, C.fault (C.perm i) x) ≤ 5 * θ := by
    rw [expect_comm]
    exact avg_le fun i => C.fault_avg hθ0 _ (C.row i).property
  have hp' : (𝔼 x, 𝔼 i, C.fault p (C.perm i x)) ≤ 5 * θ := by
    rw [expect_comm]
    apply avg_le; intro i
    rw [avg_perm (C.perm i) (C.fault p)]
    exact C.fault_avg hθ0 p hp
  have hh : (𝔼 x, 𝔼 i, C.hole x (C.relabel p x i)) = 𝔼 x, 𝔼 i, C.hole x i := by
    apply expect_congr rfl; intro x _
    exact avg_perm (C.relabel p x) (C.hole x)
  have hg : (𝔼 x, 𝔼 i, C.fault (C.perm (C.relabel p x i)) x) =
      𝔼 x, 𝔼 i, C.fault (C.perm i) x := by
    apply expect_congr rfl; intro x _
    exact avg_perm (C.relabel p x) (fun j => C.fault (C.perm j) x)
  have h := avg_mono (fun x => avg_mono (C.compare_at p x))
  simp only [expect_add_distrib, hh, hg] at h
  linarith only [h, hr, hp', C.hole_avg hθ0]

end
end Erdos713.Latin.RowClosure.Columns
