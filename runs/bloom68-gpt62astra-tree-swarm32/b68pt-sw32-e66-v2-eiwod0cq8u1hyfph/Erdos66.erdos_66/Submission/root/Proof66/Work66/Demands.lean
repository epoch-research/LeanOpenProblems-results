import Submission.Proof66.Work66.RepKernel
import Submission.Proof66.Work66.CellKernel

/-! Concentration for an actual finite list of representation candidates. Only the two
ambient cell labels and the two required states of each candidate are part of the data. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option linter.unusedSectionVars false

namespace E66
open Erdos66 MeasureTheory Finset Set
open scoped E66 BigOperators

universe u v w
/-- Each candidate from `E` requires a specific value of each of two labelled cells. -/
structure Demands (κ : Type u) (S : κ → Type v) (E : Type w) where
  l : E → κ
  r : E → κ
  a : (e : E) → S (l e)
  b : (e : E) → S (r e)

namespace Demands
noncomputable section
variable {κ : Type u} {S : κ → Type v} {E : Type w}
variable (T : Demands κ S E) [Fintype E] [DecidableEq κ]

abbrev rows := (Finset.univ : Finset E).image T.l
abbrev cols := (Finset.univ : Finset E).image T.r
abbrev row (e : E) : T.rows := ⟨T.l e, Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩⟩
abbrev col (e : E) : T.cols := ⟨T.r e, Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩⟩

/-- All candidates actually realized by the global sample. Counts multiplicities. -/
def count (ω : ∀ k, Option (S k)) : ℝ := ∑ e,
  stateHit (some (T.a e)) (ω (T.l e)) * stateHit (some (T.b e)) (ω (T.r e))

/-- Candidate mass when testing one row state versus a whole configuration of columns. -/
def rowCount (k : κ) (z : Option (S k)) (ω : ∀ k, Option (S k)) : ℝ := ∑ e,
  siteHit (X := fun c ↦ Option (S c)) (T.l e) (some (T.a e)) k z * stateHit (some (T.b e)) (ω (T.r e))

/-- Expected contribution from column `k` in fixed state `v`, in terms of site marginals `θ`.
Only candidates `e` calling this column and its specified state contribute. -/
def colWeight (θ : κ → ℝ) (k : κ) (v : Option (S k)) : ℝ := ∑ e,
  θ (T.l e) * siteHit (X := fun c ↦ Option (S c)) (T.r e) (some (T.b e)) k v

/-- Total expected contribution, for disjoint left and right addresses. -/
def mean (θ : κ → ℝ) : ℝ := ∑ e, θ (T.l e) * θ (T.r e)

/-- One selected cell-pair kernel. -/
def kernel (h : T.rows) (g : T.cols) (z : Option (S (h:κ))) (v : Option (S (g:κ))) : ℝ :=
  repPairKernel (X := fun h : T.rows ↦ Option (S (h:κ)))
    (Y := fun g : T.cols ↦ Option (S (g:κ))) T.row T.col
    (fun e ↦ some (T.a e)) (fun e ↦ some (T.b e)) h g z v

/-- Extend a partial vector of cell states by the disabled state on all other cells. -/
def extend (y : ∀ g : T.cols, Option (S (g:κ))) (k : κ) : Option (S k) :=
  if h : k ∈ T.cols then y ⟨k,h⟩ else none

@[simp] theorem extend_col (y : ∀ g : T.cols, Option (S (g:κ))) (e : E) :
    T.extend y (T.r e) = y (T.col e) := by simp [extend, col]

@[simp] theorem extend_at (y : ∀ g : T.cols, Option (S (g:κ))) (j : T.cols) :
    T.extend y (j:κ) = y j := by simp only [extend, dif_pos j.2]

lemma siteHit_subtype {c : Finset κ} {u v : c} (s : Option (S (u:κ))) (z : Option (S (v:κ))) :
    siteHit (X := fun q : c ↦ Option (S (q:κ))) u s v z = siteHit (X := fun c ↦ Option (S c)) (u:κ) s (v:κ) z := by
  by_cases huv : u = v
  · subst v; simp
  · simp [siteHit_diff huv, siteHit_diff (Subtype.coe_injective.ne huv)]

lemma rowsum_kernel (h : T.rows) (z : Option (S (h:κ))) (y : ∀ g : T.cols, Option (S (g:κ))) :
    Prob.rowSum T.kernel h z y = T.rowCount (h:κ) z (T.extend y) := by
  simp only [Prob.rowSum, kernel, repPairKernel, Finset.sum_comm (s := (univ : Finset T.cols))
    (t := (univ : Finset E)), ← Finset.mul_sum, sum_siteHit, rowCount, extend_col]
  simp only [siteHit_subtype]

lemma count_eq_sum (ω : ∀ k, Option (S k)) : T.count ω =
    ∑ h : T.rows, Prob.rowSum T.kernel h (ω (h:κ)) (fun g ↦ ω (g:κ)) := by
  symm
  apply Erdos66.repPairKernel_sum

/-- A dependent comparison of a demanded state and a labelled state. -/
def agrees (k : κ) (u : S k) (j : κ) (v : Option (S j)) : Prop :=
  (⟨k,some u⟩ : Sigma fun h ↦ Option (S h)) = ⟨j,v⟩

lemma siteHit_agrees (k : κ) (u : S k) (j : κ) (v : Option (S j)) [Decidable (agrees k u j v)] :
    siteHit (X := fun h ↦ Option (S h)) k (some u) j v = if agrees k u j v then 1 else 0 := by
  classical
  by_cases h : k = j
  · subst j
    simp only [siteHit_same, stateHit, agrees, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    split <;> split <;> simp_all
  · simp [siteHit, h, agrees, Sigma.ext_iff]

open scoped Classical in
theorem rowCount_eq_card (k : κ) (z : Option (S k)) (ω : ∀ k, Option (S k)) :
    T.rowCount k z ω = ((Finset.univ.filter (fun e ↦
      agrees (T.l e) (T.a e) k z ∧ ω (T.r e) = some (T.b e))).card : ℝ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  unfold rowCount
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [siteHit_agrees, stateHit]
  by_cases h : agrees (T.l e) (T.a e) k z <;> simp [h]

open scoped Classical in
theorem colWeight_eq_sum (k : κ) (z : Option (S k)) (θ : κ → ℝ) :
    T.colWeight θ k z = ∑ e with agrees (T.r e) (T.b e) k z, θ (T.l e) := by
  classical
  rw [Finset.sum_filter]
  simp [colWeight, siteHit_agrees, mul_ite]

open scoped Classical in
theorem count_eq_card (ω : ∀ k, Option (S k)) :
    T.count ω = ((Finset.univ.filter fun e ↦ ω (T.l e) = some (T.a e) ∧
      ω (T.r e) = some (T.b e)).card : ℝ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  unfold count
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : ω (T.l e) = some (T.a e) <;> simp [stateHit, h]

variable [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)]
variable (p : κ → Set.Icc (0 : ℝ) 1)

omit [DecidableEq κ] [∀ k, Nonempty (S k)] in
/-- Probability of a specified enabled state of the given cell. -/
abbrev pointMass (k : κ) : ℝ := (p k : ℝ) / Fintype.card (S k)

include T in
lemma colmean_kernel (g : T.cols) (y : Option (S (g:κ))) :
    Prob.colMean (fun h : T.rows ↦ cellMeasure (S (h:κ)) (p (h:κ))) T.kernel g y =
      T.colWeight (pointMass (S := S) p) (g:κ) y := by
  unfold Prob.colMean kernel
  rw [repPairKernel_cond_site]
  simp only [colWeight, cellMeasure_real_some, siteHit_subtype]

lemma kernel_mean :
    Prob.kernelMean (fun h : T.rows ↦ cellMeasure (S (h:κ)) (p (h:κ)))
      (fun g : T.cols ↦ cellMeasure (S (g:κ)) (p (g:κ))) T.kernel = T.mean (pointMass (S := S) p) := by
  unfold Prob.kernelMean
  simp_rw [T.colmean_kernel p]
  simp only [colWeight, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul]
  rw [Finset.sum_comm]
  unfold mean
  congr 1
  ext e
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [← siteHit_subtype (u := T.col e)]
  rw [sum_integral_siteHit]
  exact cellMeasure_real_some _ _ _

private lemma siteHit_nonneg {A : κ → Type*} {k k'} (a : A k) (z : A k') :
    0 ≤ siteHit k a k' z := by
  classical
  by_cases h : k = k'
  · subst k'
    simp only [siteHit_same, stateHit]
    split <;> norm_num
  · simp [h]

private lemma stateHit_nonneg {A : Type*} (a z : A) : 0 ≤ stateHit a z := by
  classical simp [stateHit]; split <;> norm_num

lemma rowCount_nonneg (k : κ) (z) (ω) : 0 ≤ T.rowCount k z ω := by
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (siteHit_nonneg _ _) (stateHit_nonneg _ _)

lemma colWeight_nonneg (k : κ) (z) : 0 ≤ T.colWeight (pointMass (S := S) p) k z := by
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (div_nonneg (p _).2.1 (Nat.cast_nonneg _)) (siteHit_nonneg _ _)

private abbrev inc (s : Finset κ) : s ↪ κ := ⟨Subtype.val, Subtype.val_injective⟩

private lemma disjoint_inc (hsep : Disjoint T.rows T.cols) :
    Disjoint (Set.range (inc T.rows)) (Set.range (inc T.cols)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, h⟩
  exact Finset.disjoint_left.1 hsep i.2 (by change (j:κ) = (i:κ) at h; rw [← h]; exact j.2)

/-- Exact upper-tail theorem for finite representation candidates on disjoint groups of cells.
The variance bounds are replaced by deterministic combinatorial assumptions: row population
`d`, and conditional column-population mean `b`. -/
theorem upper (hsep : Disjoint T.rows T.cols) {d b K M t s : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hr : ∀ k ∈ T.rows, ∀ z ω, T.rowCount k z ω ≤ d)
    (hc : ∀ k ∈ T.cols, ∀ v, T.colWeight (pointMass (S := S) p) k v ≤ b)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (stateLaw S p).real {ω | K ≤ T.count ω} ≤
      Real.exp ((-s * M + (Real.exp s - 1) * T.mean (pointMass (S := S) p)) / b) +
      Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  simp_rw [T.count_eq_sum]
  rw [← T.kernel_mean p]
  refine Prob.state_upper S p _ _ (T.disjoint_inc hsep) T.kernel hd hb ?_ ?_ ht hs
  · intro i u y
    rw [T.rowsum_kernel]
    exact ⟨T.rowCount_nonneg .., hr i i.2 u _⟩
  · intro j v
    exact ⟨(T.colWeight_nonneg p j v).trans (T.colmean_kernel p j v).ge,
      (T.colmean_kernel p j v).le.trans (hc j j.2 v)⟩

/-- Lower-tail version of `upper`. -/
theorem lower (hsep : Disjoint T.rows T.cols) {d b K M t s : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hr : ∀ k ∈ T.rows, ∀ z ω, T.rowCount k z ω ≤ d)
    (hc : ∀ k ∈ T.cols, ∀ v, T.colWeight (pointMass (S := S) p) k v ≤ b)
    (ht : t ≤ 0) (hs : s ≤ 0) :
    (stateLaw S p).real {ω | T.count ω ≤ K} ≤
      Real.exp ((-s * M + (Real.exp s - 1) * T.mean (pointMass (S := S) p)) / b) +
      Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  simp_rw [T.count_eq_sum]
  rw [← T.kernel_mean p]
  refine Prob.state_lower S p _ _ (T.disjoint_inc hsep) T.kernel hd hb ?_ ?_ ht hs
  · intro i u y
    rw [T.rowsum_kernel]
    exact ⟨T.rowCount_nonneg .., hr i i.2 u _⟩
  · intro j v
    exact ⟨(T.colWeight_nonneg p j v).trans (T.colmean_kernel p j v).ge,
      (T.colmean_kernel p j v).le.trans (hc j j.2 v)⟩

/-- Deterministic conditional mass version, convenient for small summands. -/
theorem upper_det (hsep : Disjoint T.rows T.cols) {d K M t : ℝ} (hd : 0 < d)
    (hr : ∀ k ∈ T.rows, ∀ z ω, T.rowCount k z ω ≤ d)
    (hc : ∀ ω : ∀ k, Option (S k), ∑ k ∈ T.cols, T.colWeight (pointMass (S := S) p) k (ω k) ≤ M)
    (ht : 0 ≤ t) :
    (stateLaw S p).real {ω | K ≤ T.count ω} ≤
      Real.exp ((-t * K + (Real.exp t - 1) * M) / d) := by
  simp_rw [T.count_eq_sum]
  refine Prob.state_upper_det S p _ _ (T.disjoint_inc hsep) T.kernel hd ?_ ?_ ht
  · intro i u y
    rw [T.rowsum_kernel]
    exact ⟨T.rowCount_nonneg .., hr i i.2 u _⟩
  · intro y
    change (∑ j : T.cols, Prob.colMean (fun i : T.rows ↦ cellMeasure (S (i:κ)) (p (i:κ))) T.kernel j (y j)) ≤ M
    simp_rw [T.colmean_kernel]
    specialize hc (T.extend y)
    rw [Finset.sum_subtype T.cols (fun _ ↦ Iff.rfl)] at hc
    simpa only [extend_at] using hc
end
end Demands
end E66
