import Submission.Weights11

/-! # Assembly of the four neighboring-stage intervals in the central convolution -/

open Filter Finset
open scoped Topology

namespace Erdos66.ArchWeights

/-- The two bits record the sides of the common epoch boundary at which the summands lie. -/
def epochLabel (t n i : ℕ) : Bool × Bool := (decide (t ≤ i), decide (t ≤ n-i))

/-- First summands in a central pair of given epoch types. -/
def slice (m t n : ℕ) (uv : Bool × Bool) : Finset ℕ :=
    (Ico (m+1) (n-m)).filter (fun i ↦ epochLabel t n i = uv)

/-- Every slice is one ordinary consecutive interval, even for a cut or threshold beyond `n`. -/
lemma slice_eq_Ico (m t n : ℕ) (uv : Bool × Bool) :
    slice m t n uv = Ico (max (m+1) (max (if uv.1 then t else 0) (if uv.2 then 0 else n+1-t)))
                         (min (n-m) (min (if uv.1 then n+1 else t) (if uv.2 then n+1-t else n+1))) := by
  rcases uv with ⟨u,v⟩
  cases u <;> cases v <;> ext i <;> simp [slice, epochLabel] <;> omega

lemma slice_mem {m t n i : ℕ} {uv : Bool × Bool} (hi : i ∈ slice m t n uv) :
    m < i ∧ m < n-i ∧ epochLabel t n i = uv := by
  simp only [slice, mem_filter, mem_Ico] at hi
  exact ⟨by omega, by omega, hi.2⟩

lemma sum_slice (m t n : ℕ) (f : ℕ → ℝ) :
    ∑ uv : Bool × Bool, ∑ i ∈ slice m t n uv, f i = ∑ i ∈ Ico (m+1) (n-m), f i :=
  sum_fiberwise _ (epochLabel t n) f

/-- Convert a central sum on the antidiagonal to an ordinary interval. -/
lemma sum_center (m n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ center m n, f p.1 p.2 = ∑ i ∈ Ico (m+1) (n-m), f i (n-i) := by
  unfold center
  rw [sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  rw [← sum_filter]
  congr 1
  ext i; simp only [mem_filter, mem_range, mem_Ico]; omega

noncomputable def sliceMass (m t n : ℕ) (uv : Bool × Bool) :=
    ∑ i ∈ slice m t n uv, weight i * weight (n-i)

open scoped Classical in
noncomputable def sliceCount (A : Set ℕ) (m t n : ℕ) (uv : Bool × Bool) : ℝ :=
    ∑ i ∈ slice m t n uv, if i ∈ A ∧ n-i ∈ A then 1 else 0

lemma sliceMass_total (m t n : ℕ) : ∑ uv, sliceMass m t n uv = mass (center m n) := by
  simp only [sliceMass, mass, sum_slice]
  exact (sum_center m n fun i j ↦ weight i * weight j).symm

lemma sliceCount_total (A : Set ℕ) (m t n : ℕ) : ∑ uv, sliceCount A m t n uv = realCount A (center m n) := by
  classical
  simp only [sliceCount, realCount, sum_slice]
  exact (sum_center m n fun i j ↦ if i ∈ A ∧ j ∈ A then 1 else 0).symm

/-- Uniform relative error against the deterministic test mass, with a fixed boundary
cost per epoch pair. The total cost contains only four boundary errors, not one for
every macro cell or for every geometric slab. -/
lemma four_slice_bound (A : Set ℕ) (m t n : ℕ) {ρ E : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ uv, |sliceCount A m t n uv - sliceMass m t n uv| ≤ ρ*sliceMass m t n uv + E) :
    |realCount A (center m n) - mass (center m n)| ≤ ρ*conv weight weight n + 4*E := by
  have hcent : mass (center m n) ≤ conv weight weight n := by linarith [mass_split m n, mass_nonneg (remote m n)]
  calc _ = |∑ uv, (sliceCount A m t n uv - sliceMass m t n uv)| := by
             rw [sum_sub_distrib, sliceCount_total, sliceMass_total]
       _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ uv : Bool × Bool, (ρ*sliceMass m t n uv + E) := sum_le_sum (fun uv _ ↦ h uv)
       _ = ρ*mass (center m n)+4*E := by simp [sum_add_distrib, ← mul_sum, sliceMass_total]
       _ ≤ _ := by gcongr

/-- Near masks may be compared to their deterministic mean first and to the actual random
counts second; both errors combine by the triangle inequality, then invoke this reduction. -/
theorem tendsto_of_four_slices (A : Set ℕ) (cut thr : ℕ → ℕ) (ρ ε : ℕ → ℝ)
    (hm : ∀ᶠ n in atTop, cut n ≤ n)
    (ho : Tendsto (fun n ↦ (cut n:ℝ)/n) atTop (𝓝 0))
    (hρ : Tendsto ρ atTop (𝓝 0)) (hρn : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, ∀ uv, |sliceCount A (cut n) (thr n) n uv - sliceMass (cut n) (thr n) n uv|
      ≤ ρ n * sliceMass (cut n) (thr n) n uv + ε n * Real.log n)
    (hr : Tendsto (fun n ↦ realCount A (remote (cut n) n)/Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (AdditiveCombinatorics.sumRep A n : ℝ)/Real.log n) atTop (𝓝 1) := by
  refine tendsto_of_center A cut hm ho ?_ hr
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  have hub : Tendsto (fun n ↦ ρ n*(conv weight weight n/Real.log n)+4*ε n) atTop (𝓝 0) := by
    simpa using (hρ.mul tendsto_conv_weight).add (hε.const_mul 4)
  apply squeeze_zero' (.of_forall (fun n ↦ abs_nonneg _)) _ hub
  filter_upwards [hc, hρn, eventually_ge_atTop 2] with n hn hnon htwo
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast htwo : (1:ℝ)<n)
  have hb := four_slice_bound A (cut n) (thr n) n hnon hn
  simp only [abs_div, abs_of_pos hlog, div_le_iff₀ hlog]
  calc _ ≤ _ := hb
       _ = _ := by field_simp

end Erdos66.ArchWeights
