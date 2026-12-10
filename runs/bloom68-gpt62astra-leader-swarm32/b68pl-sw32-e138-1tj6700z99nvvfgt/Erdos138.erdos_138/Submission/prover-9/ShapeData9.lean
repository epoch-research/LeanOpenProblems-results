import Submission.Shape9
import Submission.QCurvature5
import Submission.QFibers

/-! # Full concrete parametrizations and curvature for quantized boxes -/

namespace Erdos138.Q

open Finset

/-- The ordinary (unreduced) scalar quadratic energy address. -/
def enAddr (B m : ℕ) (hB : 0 < B) (n : ℕ) : Fin (RBound B m) :=
  ⟨energy B m n, energy_lt_RBound B m n hB⟩

@[simp] theorem enAddr_val {B m n : ℕ} (hB : 0 < B) : (enAddr B m hB n).val = energy B m n := rfl

/-- One pair of scale and curvature constants works for all rows. -/
theorem exists_model {B m S k a d N : ℕ} (hB : 1 < B) (hm : 0 < m) (hk : 1 < k)
    (hs : 0 < S) (hSk : 2*k ≤ S) (hN : N ≤ B^m) (hf : Feasible N k a d) :
    ∃ h C : ℕ, 0 < h ∧ h < k ∧ 0 < C ∧ C ≤ m*B^2 ∧
      Shape9.Model (wfun k (lab B m S · hs) a d) (wfun k (enAddr B m (by omega)) a d) h C :=
  exists_energy_curve hB hm hk hs hSk hN hf

/-- Injective row parametrization with the actual affine sample index and positive stride. -/
theorem rowParam {B S k : ℕ} (m a d : ℕ) (hS : 0 < S) (hB : 0 < B) (hkS : k ≤ S)
    (row : Row m S) :
    let w := wfun k (lab B m S · hS) a d
    let T := univ.filter (fun t => w t = row)
    ∃ x s : ℕ, 0 < s ∧ ∃ u : Fin T.card → Fin k, Function.Injective u ∧
      (∀ j, w (u j) = row) ∧ (∀ j, (u j).val = x+j.val*s) ∧ (2 ≤ T.card → s < k) := by
  obtain ⟨x,s,hs,hrep,hlt⟩ := lab_shape m a d hS hB hkS row
  exact ⟨x,s,hs,Shape9.param_of_shape _ _ hs hrep hlt⟩

/-- Truncated affine parametrization, e.g. for the first `J` samples of a long row. -/
theorem rowParamTo {B S k : ℕ} (m a d : ℕ) (hS : 0 < S) (hB : 0 < B)
    (hkS : k ≤ S) (row : Row m S) (J : ℕ)
    (hJ : J ≤ (univ.filter (fun t : Fin k ↦ wfun k (lab B m S · hS) a d t = row)).card) :
    let w := wfun k (lab B m S · hS) a d
    ∃ x s : ℕ, 0 < s ∧ ∃ u : Fin J → Fin k, Function.Injective u ∧
      (∀ j, w (u j) = row) ∧ (∀ j, (u j).val = x+j.val*s) ∧ (2 ≤ J → s < k) := by
  obtain ⟨x,s,hs,u,hu,hw,hv,hsk⟩ := rowParam m a d hS hB hkS row
  refine ⟨x,s,hs,fun j ↦ u (Fin.castLE hJ j), ?_, fun j ↦ hw _, fun j ↦ hv _,
    fun h2 ↦ hsk (h2.trans hJ)⟩
  intro j l he
  have hx := congrArg Fin.val (hu he)
  exact Fin.ext hx

end Erdos138.Q
