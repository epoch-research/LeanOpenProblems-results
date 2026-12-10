import Submission.Graph.UpperInterface

/-! # Noncircular threshold choices for recursive cleaning -/

namespace Erdos571Proof.GoodPaths

open Finset
open scoped Classical

variable {U : Type*} (H : SimpleGraph U) (k K : ℕ)

/-- One stage of the stable rich-pair forcing contract. -/
def ForcesAt (j f M A : ℕ) : Prop :=
  ∀ n d : ℕ, 1 ≤ d → ∀ G : SimpleGraph (Fin n), ∀ _ : DecidableRel G.Adj,
    (∀ v, G.degree v ≤ K * d) →
    ∀ (v : Fin n) (X Y : Finset (Fin n)),
      X ⊆ G.neighborFinset v → A ≤ X.card →
      d ^ (j - 1) ≤ f ^ 2 * Y.card →
      (∀ x ∈ X, Y.card ≤ f ^ 2 * (Y.filter (Rich G j M x)).card) →
      H.IsContained G

/-- The assembly witnesses depend on the *previous* path threshold only. -/
noncomputable def stagePair (hRich : RichForcing H k K) (j f : ℕ) : ℕ × ℕ :=
  if h : 2 ≤ j ∧ j ≤ k ∧ 2 ≤ f then
    let hstage := hRich j h.1 h.2.1 f h.2.2
    ⟨hstage.choose, hstage.choose_spec.choose⟩
  else ⟨1, 1⟩

theorem stagePair_spec (hRich : RichForcing H k K) {j f : ℕ}
    (hj : 2 ≤ j) (hjk : j ≤ k) (hf : 2 ≤ f) :
    1 ≤ (stagePair H k K hRich j f).1 ∧
    ForcesAt H K j f (stagePair H k K hRich j f).1 (stagePair H k K hRich j f).2 := by
  dsimp [stagePair]
  rw [dif_pos (show 2 ≤ j ∧ j ≤ k ∧ 2 ≤ f from ⟨hj, hjk, hf⟩)]
  exact (hRich j hj hjk f hf).choose_spec.choose_spec

/-- `f₁ = L`; every later stage is chosen strictly above the packing budget. -/
noncomputable def threshold (hRich : RichForcing H k K) (L : ℕ) : ℕ → ℕ
  | 0 => L
  | j + 1 => if j = 0 then L else
      (stagePair H k K hRich (j + 1) (threshold hRich L j)).1 * j ^ 2 *
        (threshold hRich L j) ^ 2 + threshold hRich L j + 1

@[simp] theorem threshold_zero (hRich : RichForcing H k K) (L : ℕ) :
    threshold H k K hRich L 0 = L := rfl

@[simp] theorem threshold_one (hRich : RichForcing H k K) (L : ℕ) :
    threshold H k K hRich L 1 = L := by simp [threshold]

theorem threshold_le_succ (hRich : RichForcing H k K) (L j : ℕ) :
    threshold H k K hRich L j ≤ threshold H k K hRich L (j + 1) := by
  cases j with
  | zero => simp
  | succ j =>
    conv_rhs => rw [threshold]
    rw [if_neg (by omega : j + 1 ≠ 0)]
    omega

theorem threshold_monotone (hRich : RichForcing H k K) (L : ℕ) :
    Monotone (threshold H k K hRich L) :=
  monotone_nat_of_le_succ (threshold_le_succ H k K hRich L)

theorem le_threshold (hRich : RichForcing H k K) (L j : ℕ) :
    L ≤ threshold H k K hRich L j := by
  simpa only [threshold_zero] using threshold_monotone H k K hRich L (Nat.zero_le j)

noncomputable def stageM (hRich : RichForcing H k K) (L j : ℕ) : ℕ :=
  (stagePair H k K hRich j (threshold H k K hRich L (j - 1))).1

noncomputable def stageA (hRich : RichForcing H k K) (L j : ℕ) : ℕ :=
  (stagePair H k K hRich j (threshold H k K hRich L (j - 1))).2

theorem threshold_gt_budget (hRich : RichForcing H k K) (L : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    stageM H k K hRich L j * (j - 1) ^ 2 * (threshold H k K hRich L (j - 1)) ^ 2 <
      threshold H k K hRich L j := by
  have he : threshold H k K hRich L j =
      stageM H k K hRich L j * (j - 1) ^ 2 * (threshold H k K hRich L (j - 1)) ^ 2 +
        threshold H k K hRich L (j - 1) + 1 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ j)]
    rw [threshold]
    simp only [show j - 1 ≠ 0 by omega, if_false, Nat.sub_add_cancel (by omega : 1 ≤ j), stageM]
  rw [he]
  omega

theorem threshold_forces (hRich : RichForcing H k K) {L j : ℕ}
    (hL : 2 ≤ L) (hj : 2 ≤ j) (hjk : j ≤ k) :
    1 ≤ stageM H k K hRich L j ∧
    ForcesAt H K j (threshold H k K hRich L (j - 1))
      (stageM H k K hRich L j) (stageA H k K hRich L j) :=
  stagePair_spec H k K hRich hj hjk (hL.trans (le_threshold H k K hRich L (j - 1)))

/-- A deliberately generous degree threshold. All summands are fixed before
any host graph or its degree parameter is considered. -/
noncomputable def degreeThreshold (hRich : RichForcing H k K) (L : ℕ) : ℕ :=
  1 + 2 * (k + 2) + ∑ j ∈ range (k + 1),
    (threshold H k K hRich L (j - 1)) ^ 2 * stageA H k K hRich L j

theorem degreeThreshold_pos (hRich : RichForcing H k K) (L : ℕ) :
    1 ≤ degreeThreshold H k K hRich L := by unfold degreeThreshold; omega

theorem degreeThreshold_length (hRich : RichForcing H k K) (L : ℕ) :
    2 * (k + 2) ≤ degreeThreshold H k K hRich L := by unfold degreeThreshold; omega

theorem degreeThreshold_stage (hRich : RichForcing H k K) (L : ℕ) {j : ℕ} (hj : j ≤ k) :
    (threshold H k K hRich L (j - 1)) ^ 2 * stageA H k K hRich L j ≤
      degreeThreshold H k K hRich L := by
  have hsum := single_le_sum (s := range (k + 1))
    (f := fun j => (threshold H k K hRich L (j - 1)) ^ 2 * stageA H k K hRich L j)
    (fun i hi => Nat.zero_le _) (show j ∈ range (k + 1) by simp; omega)
  unfold degreeThreshold
  omega

end Erdos571Proof.GoodPaths
