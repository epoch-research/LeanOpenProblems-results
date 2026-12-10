import Submission.Upper.ThetaUpper
import Submission.Upper.DensRealize

/-! # The reciprocal-increment endpoints of Erdős 571

For every `k ≥ 2`, every sufficiently large fixed power of the path rooted
at its two endpoints realizes `1 + 1/k`. The upper bound holds for every
power, not only the sufficiently large ones used by the algebraic lower bound.
-/

namespace Erdos571
open Filter SimpleGraph Alg

namespace Theta

private lemma exponent_identity {F : Type*} [Field F] [CharZero F] (u : ℕ) :
    (2:F) - u / (↑(u+1 : ℕ) : F) = 1+1/(↑(u+1 : ℕ) : F) := by
  have hn : (↑(u+1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp
  push_cast; ring

/-- An upper template suitable also for the project's densification transfer. -/
theorem rootedPath_upperTemplate {u : ℕ} (hu : 0 < u) :
    Densify.UpperTemplate (rootedPath u) (u+1) := by
  refine ⟨rootedPath_bipartite u,roots_independent hu,?_,?_⟩
  · convert! rootedPath_edges u using 1
    congr 2
    exact Subsingleton.elim _ _
  · intro t _
    simpa only [Fintype.card_fin,exponent_identity,one_div] using power_upper hu t

/-- The endpoint seed in the private-vertex/edge-count interface. -/
theorem reciprocal_witness (k : ℕ) (hk : 2 ≤ k) : Densify.Witness (k-1) k := by
  refine ⟨Bool,inferInstance,rootedPath (k-1),?_,rootedPath_no_isolates _⟩
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using rootedPath_upperTemplate (u := k-1) (by omega)

/-- Combining the upper bound for *every* power with `clean_lower`, in the
exact rational-cast convention of the problem. -/
theorem theta_eventually_sharp (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ t : ℕ in atTop, Asymptotics.IsTheta atTop
      (fun n : ℕ ↦ (extremalNumber n (thetaGraph k t) : ℝ))
      (fun n : ℕ ↦ (n : ℝ)^((1 + 1/(k:ℚ) : ℚ) : ℝ)) := by
  have hu : 0 < k-1 := by omega
  have h := (rootedPath_upperTemplate hu).eventually_theta hu (Nat.le_succ _) (rootedPath_no_isolates _)
  simp only [exponent_identity] at h
  simpa only [thetaGraph,Nat.sub_add_cancel (by omega : 1 ≤ k)] using h

end Theta

/-- Erdős 571 at every reciprocal increment `α = 1 + 1/k`, `k ≥ 2`. -/
theorem realized_one_add_unit (k : ℕ) (hk : 2 ≤ k) : Realized ((1:ℚ)+1/(k:ℚ)) := by
  obtain ⟨t,ht⟩ := (Theta.theta_eventually_sharp k hk).exists
  exact realized_of_theta (Theta.thetaGraph k t)
    (power_bipartite _ (Theta.rootedPath_bipartite _) t) ht

end Erdos571
