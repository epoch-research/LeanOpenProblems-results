import Submission.BoseFourPeriodWindows

open Filter Finset Real Topology Asymptotics
open LeanPool.Zeta3Irrational.ChebyshevAux
open scoped Asymptotics Chebyshev

/-!
# Finite certificates for monotonicity comparisons

The rational witness is checked by reduction and list induction; no optimizer
or generated case count is trusted as an axiom.
-/

namespace CompactMonotonicity
abbrev Pair := ℕ × ℕ × ℕ × ℕ

def Good (p : Pair) : Prop := 0 < p.1 ∧ p.1 ≤ p.2.1
instance (p : Pair) : Decidable (Good p) := by unfold Good; infer_instance

theorem weighted_mono_list (l : List Pair) (hv : ∀ p ∈ l, Good p)
    (x : ℝ) (hx : 0 ≤ x) :
    (l.map (fun p => ((p.2.2.1 : ℝ) / p.2.2.2) * ψ (x / p.2.1))).sum ≤
      (l.map (fun p => ((p.2.2.1 : ℝ) / p.2.2.2) * ψ (x / p.1))).sum := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    have hp : Good p := hv p (by simp)
    have hps : ∀ p ∈ ps, Good p := by
      intro p hp
      exact hv p (by simp [hp])
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hp.1
    have hde : (p.1 : ℝ) ≤ p.2.1 := by exact_mod_cast hp.2
    have hmono : ψ (x / (p.2.1 : ℝ)) ≤ ψ (x / (p.1 : ℝ)) :=
      Chebyshev.psi_mono (div_le_div_of_nonneg_left hx hd hde)
    have hw : (0 : ℝ) ≤ (p.2.2.1 : ℝ) / p.2.2.2 := by positivity
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left hmono hw) (ih hps)


#print axioms weighted_mono_list
end CompactMonotonicity
