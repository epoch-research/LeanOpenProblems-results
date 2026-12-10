import Submission.Proof.RetuneSource

/-! A host-independent finite decreasing sequence. Each next threshold is
chosen only after the current hereditary-116 degree bound is fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset SimpleGraph
open scoped Classical
namespace InitialThreshold
noncomputable section

def thresholdSeq (D ε u₀ : ℝ) : ℕ → ℝ :=
  Nat.rec u₀ (fun _ u => min (u / 2)
    (ε / (4 * ((Retune713.K D u + 1 : ℕ) : ℝ)^2)))

@[simp] lemma thresholdSeq_zero (D ε u₀ : ℝ) : thresholdSeq D ε u₀ 0 = u₀ := rfl

lemma thresholdSeq_pos {D ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : 0 < u₀) (i : ℕ) :
    0 < thresholdSeq D ε u₀ i := by
  induction i with
  | zero => exact hu₀
  | succ i ih =>
    rw [thresholdSeq]
    apply lt_min <;> positivity

lemma thresholdSeq_antitone {D ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : 0 < u₀) :
    Antitone (thresholdSeq D ε u₀) := by
  apply antitone_nat_of_succ_le
  intro i
  have hi := thresholdSeq_pos (D := D) hε hu₀ i
  have hhalf : thresholdSeq D ε u₀ i / 2 ≤ thresholdSeq D ε u₀ i := by linarith
  exact (min_le_left _ _).trans hhalf

lemma thresholdSeq_payment {D ε u₀ : ℝ} (hε : 0 < ε) (hu₀ : 0 < u₀) (i : ℕ) :
    thresholdSeq D ε u₀ (i+1) * (Retune713.K D (thresholdSeq D ε u₀ i) : ℝ)^2 ≤
      ε / 4 := by
  let k := Retune713.K D (thresholdSeq D ε u₀ i)
  have hp : 0 < (4 : ℝ) * ((k+1 : ℕ) : ℝ)^2 := by positivity
  have hh : thresholdSeq D ε u₀ (i+1) ≤ ε / (4 * ((k+1 : ℕ) : ℝ)^2) :=
    min_le_right _ _
  have hm := (le_div_iff₀ hp).mp hh
  have hk : (k : ℝ)^2 ≤ ((k+1 : ℕ) : ℝ)^2 := by
    gcongr
    omega
  have ht := mul_le_mul_of_nonneg_left hk
    (thresholdSeq_pos (D := D) hε hu₀ (i+1)).le
  change thresholdSeq D ε u₀ (i+1) * (k : ℝ)^2 ≤ ε / 4
  nlinarith only [hm,ht]

def bandCount (D ε : ℝ) : ℕ := max 1 ⌈18 * D / ε⌉₊

lemma bandCount_pos (D ε : ℝ) : 0 < bandCount D ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma bandCount_budget {D ε : ℝ} (hε : 0 < ε) :
    18 * D ≤ (bandCount D ε : ℝ) * ε := by
  have h : 18 * D / ε ≤ (bandCount D ε : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  exact (div_le_iff₀ hε).mp h

/-- Squared threshold guard, then a finite maximum; no host occurs here. -/
def degreeGuard (D u : ℝ) : ℕ := ⌈(((Retune713.K D u + 1 : ℕ) : ℝ) / u)^2⌉₊

def allGuards (D ε u₀ : ℝ) (m : ℕ) : ℕ :=
  (range (m+1)).sup fun i => degreeGuard D (thresholdSeq D ε u₀ i)

lemma degreeGuard_spec {D u : ℝ} {n : ℕ} (hn : degreeGuard D u ≤ n) :
    ((Retune713.K D u + 1 : ℕ) : ℝ) / u ≤ Real.sqrt (n : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)

lemma allGuards_spec {D ε u₀ : ℝ} {m n i : ℕ}
    (hn : allGuards D ε u₀ m ≤ n) (hi : i ≤ m) :
    ((Retune713.K D (thresholdSeq D ε u₀ i) + 1 : ℕ) : ℝ) /
      thresholdSeq D ε u₀ i ≤ Real.sqrt (n : ℝ) := by
  apply degreeGuard_spec
  apply le_trans _ hn
  exact le_sup (f := fun j => degreeGuard D (thresholdSeq D ε u₀ j))
    (mem_range.mpr (by omega))

end
end InitialThreshold
