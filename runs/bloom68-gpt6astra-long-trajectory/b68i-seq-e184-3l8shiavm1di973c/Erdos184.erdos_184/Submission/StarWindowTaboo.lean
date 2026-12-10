import Submission.StarWindowMixing
import Submission.StarWindowPunctureGeometry

/-!
# Adaptive full-physical taboo: actual survivor degree and gap

Every assertion is pointwise in an arbitrary realized forbidden set. The gap
proof extends a SURVIVING mean-zero function by zero, not an old centered
function. New kernels below use the actual induced survivor graph; no old
bridge is conditioned to survive.
-/

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowTaboo
open StarWindow StarWindowPuncture StarWindowMixing
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (B : SimpleGraph V) [DecidableRel B.Adj]

lemma maskDegree_le_card (W : Finset V) (v : V) : maskDegree B W v ≤ (W.card : ℝ) := by
  unfold maskDegree
  calc
    (∑ w ∈ W, if B.Adj v w then (1 : ℝ) else 0) ≤ ∑ _w ∈ W, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro w _
      split_ifs <;> norm_num
    _ = _ := by simp

/-- Additive degree loss with coefficient one, using simplicity. -/
theorem survivor_degree_lower (W : Finset V) (v : Survivor W) :
    (B.degree v : ℝ) - W.card ≤ ((survivorGraph B W).degree v : ℝ) := by
  rw [survivor_degree]
  linarith [maskDegree_le_card B W v]

lemma sum_extend (W : Finset V) (f : Survivor W → ℝ) :
    (∑ v, survivorExtend W f v) = ∑ v, f v := by
  have hh := sum_survivor_indicator W (survivorExtend W f)
  simp only [survivorExtend_coe] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ W <;> simp [survivorExtend, hv]

lemma sum_extend_sq (W : Finset V) (f : Survivor W → ℝ) :
    (∑ v, survivorExtend W f v ^ 2) = ∑ v, f v ^ 2 := by
  have hh := sum_survivor_indicator W (fun v => survivorExtend W f v ^ 2)
  simp only [survivorExtend_coe] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ W <;> simp [survivorExtend, hv]

lemma survivor_neighbor_sum (W : Finset V) (f : Survivor W → ℝ) (v : Survivor W) :
    (∑ w ∈ B.neighborFinset v, survivorExtend W f w) =
      ∑ w ∈ (survivorGraph B W).neighborFinset v, f w := by
  simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  have hh := sum_survivor_indicator W
    (fun w => if B.Adj v w then survivorExtend W f w else 0)
  simp only [survivorExtend_coe] at hh
  change (∑ w, if B.Adj v w then survivorExtend W f w else 0) =
    ∑ w : Survivor W, if B.Adj v w then f w else 0
  rw [hh]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w ∈ W <;> by_cases ha : B.Adj v w <;> simp [survivorExtend, hw, ha]

/-- Exact zero-extension energy identity, including the lost boundary energy. -/
theorem zero_extension_energy (W : Finset V) (f : Survivor W → ℝ) :
    energy B (survivorExtend W f) = energy (survivorGraph B W) f +
      ∑ v : Survivor W, maskDegree B W v * f v ^ 2 := by
  rw [energy_eq_dotProduct, energy_eq_dotProduct]
  simp only [dotProduct, SimpleGraph.lapMatrix_mulVec_apply]
  have ho := sum_survivor_indicator W (fun v => survivorExtend W f v *
    ((B.degree v : ℝ) * survivorExtend W f v -
      ∑ w ∈ B.neighborFinset v, survivorExtend W f w))
  have he : (∑ v, survivorExtend W f v * ((B.degree v : ℝ) * survivorExtend W f v -
      ∑ w ∈ B.neighborFinset v, survivorExtend W f w)) =
      ∑ v : Survivor W, f v * ((B.degree v : ℝ) * f v -
        ∑ w ∈ (survivorGraph B W).neighborFinset v, f w) := by
    rw [show (∑ v : Survivor W, f v * ((B.degree v : ℝ) * f v -
        ∑ w ∈ (survivorGraph B W).neighborFinset v, f w)) =
      ∑ v : Survivor W, survivorExtend W f v *
        ((B.degree v : ℝ) * survivorExtend W f v -
          ∑ w ∈ B.neighborFinset v, survivorExtend W f w) by
        simp only [survivorExtend_coe, survivor_neighbor_sum]]
    rw [ho]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ W <;> simp [survivorExtend, hv]
  rw [he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [survivor_degree]
  ring

/-- Mean-zero testing suffices for the existing absolute-gap definition. -/
lemma gap_of_mean_zero {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] {γ : ℝ}
    (h : ∀ f : X → ℝ, (∑ v, f v = 0) → γ * (∑ v, f v ^ 2) ≤ energy H f) :
    HasGap H γ := by
  intro f
  have hh := h (fun v => f v - setMean Finset.univ f) (sum_sub_setMean Finset.univ f)
  rwa [energy_sub_const] at hh

/-- Additive gap loss for every realized taboo, by surviving zero extension. -/
theorem survivor_gap (W : Finset V) {μ : ℝ} (hgap : HasGap B μ) :
    HasGap (survivorGraph B W) (μ - (W.card : ℝ)) := by
  apply gap_of_mean_zero
  intro f hf
  have hm : (∑ v, survivorExtend W f v) = 0 := by rw [sum_extend, hf]
  have hg := HasGap.mean_zero B hgap (survivorExtend W f) hm
  rw [sum_extend_sq, zero_extension_energy] at hg
  have hb : (∑ v : Survivor W, maskDegree B W v * f v ^ 2) ≤
      (W.card : ℝ) * (∑ v, f v ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (maskDegree_le_card B W v) (sq_nonneg _)
  nlinarith

/-- Actual surviving access labels, for any finite terminal row. -/
def survivorAccess (W A : Finset V) : Finset (Survivor W) :=
  Finset.univ.filter (fun v => (v : V) ∈ A)

lemma survivorAccess_card (W A : Finset V) : (survivorAccess W A).card = (A \ W).card := by
  apply Finset.card_bij (fun (v : Survivor W) _ => (v : V))
  · intro v hv
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩
  · intro v _ w _ hh
    exact Subtype.ext hh
  · intro v hv
    exact ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).1⟩, rfl⟩

lemma survivorAccess_lower (W A : Finset V) :
    (A.card : ℝ) - W.card ≤ (survivorAccess W A).card := by
  rw [survivorAccess_card]
  have hh : A.card ≤ (A \ W).card + W.card := by
    calc
      A.card ≤ ((A \ W) ∪ W).card := Finset.card_le_card (by
        intro v hv
        by_cases hw : v ∈ W
        · exact Finset.mem_union_right _ hw
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hw⟩))
      _ ≤ (A \ W).card + W.card := Finset.card_union_le _ _
  have hr : (A.card : ℝ) ≤ (A \ W).card + W.card := by exact_mod_cast hh
  linarith

lemma survivor_positive (W : Finset V) {δ : ℝ} (hmin : ∀ v, δ ≤ degree B v)
    (hsmall : (W.card : ℝ) < δ) : ∀ v, 0 < (survivorGraph B W).degree v := by
  intro v
  have hh := survivor_degree_lower B W v
  have hp : (0 : ℝ) < (survivorGraph B W).degree v := by linarith [hmin v]
  exact_mod_cast hp

/-- A NEW actual kernel at this realized forbidden set, never a conditioned old one. -/
def currentKernel (W : Finset V) {δ : ℝ} (hmin : ∀ v, δ ≤ degree B v)
    (hsmall : (W.card : ℝ) < δ) (v : Survivor W) : FiniteLaw.Distribution (Survivor W) :=
  kernel (survivorGraph B W) (survivor_positive B W hmin hsmall) v

/-- Reversibility is recomputed with survivor degrees at EACH realized taboo. -/
theorem current_detailed_balance (W : Finset V) {δ : ℝ} (hmin : ∀ v, δ ≤ degree B v)
    (hsmall : (W.card : ℝ) < δ) (u v : Survivor W) :
    pi (survivorGraph B W) u * (currentKernel B W hmin hsmall u).weight v =
      pi (survivorGraph B W) v * (currentKernel B W hmin hsmall v).weight u :=
  detailed_balance (survivorGraph B W) (survivor_positive B W hmin hsmall) u v

/-- Union of ALL earlier physical interiors, not just their endpoints. -/
def fullTaboo {k : ℕ} (I : Fin k → Finset V) : Finset V := Finset.univ.biUnion I

lemma mem_fullTaboo {k : ℕ} (I : Fin k → Finset V) (v : V) :
    v ∈ fullTaboo I ↔ ∃ j, v ∈ I j := by simp [fullTaboo]

lemma fullTaboo_card {k ell : ℕ} (I : Fin k → Finset V)
    (hI : ∀ j, (I j).card ≤ ell + 1) : (fullTaboo I).card ≤ k * (ell + 1) := by
  calc
    (fullTaboo I).card ≤ ∑ j : Fin k, (I j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin k, (ell + 1) := Finset.sum_le_sum fun j _ => hI j
    _ = _ := by simp

lemma disjoint_each_of_full {k : ℕ} (I : Fin k → Finset V) {J : Finset V}
    (h : Disjoint J (fullTaboo I)) (j : Fin k) : Disjoint J (I j) := by
  exact h.mono_right (by intro v hv; exact (mem_fullTaboo I v).mpr ⟨j, hv⟩)

end StarWindowTaboo
