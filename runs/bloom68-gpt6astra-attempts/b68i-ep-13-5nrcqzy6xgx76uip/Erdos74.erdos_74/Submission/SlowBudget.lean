import Submission.ShellColoring
import Submission.ProfileCompactness

/-!
# An explicit divergent budget forcing five-colorability

Put `L(t) = 1024 (t+1)^4` and `N(t) = t (L(t)+1)^(2t+1)`.
The function `slow(n) = min {k | n ≤ N(k+2)}` tends to infinity. A graph
satisfying this hereditary edge-bipartization budget is five-colorable:
the finite hitting-set certificate supplies the deletion profiles required
by the shell theorem, and coloring compactness handles arbitrary vertex sets.
-/

namespace Erdos74.SlowBudget

open SimpleGraph Filter

universe u
variable {V : Type u}

/-- The generous order bound for the finite hitting-set certificate. -/
def threshold (t : ℕ) : ℕ :=
  t * (ShellColoring.scale t + 1) ^ (2 * t + 1)

/-- The counterexample budget, expressed as an inverse order threshold. -/
noncomputable def slow (n : ℕ) : ℕ :=
  sInf {k : ℕ | n ≤ threshold (k + 2)}

lemma scale_mono : Monotone ShellColoring.scale := by
  intro a b hab
  unfold ShellColoring.scale
  gcongr

lemma threshold_mono : Monotone threshold := by
  intro a b hab
  unfold threshold
  apply Nat.mul_le_mul hab
  calc
    (ShellColoring.scale a + 1) ^ (2 * a + 1) ≤
        (ShellColoring.scale b + 1) ^ (2 * a + 1) :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (scale_mono hab) 1) _
    _ ≤ (ShellColoring.scale b + 1) ^ (2 * b + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

lemma le_threshold (t : ℕ) : t ≤ threshold t := by
  have hp : 1 ≤ (ShellColoring.scale t + 1) ^ (2 * t + 1) :=
    Nat.succ_le_of_lt (by positivity)
  simpa only [threshold, Nat.mul_one] using Nat.mul_le_mul_left t hp

lemma inverse_nonempty (n : ℕ) : {k : ℕ | n ≤ threshold (k + 2)}.Nonempty :=
  ⟨n, (Nat.le_add_right n 2).trans (le_threshold (n + 2))⟩

lemma slow_spec (n : ℕ) : n ≤ threshold (slow n + 2) :=
  Nat.sInf_mem (inverse_nonempty n)

lemma slow_lt_of_le {n t : ℕ} (ht : 2 ≤ t) (hn : n ≤ threshold t) :
    slow n < t := by
  have h : slow n ≤ t - 2 := by
    apply Nat.sInf_le
    change n ≤ threshold (t - 2 + 2)
    simpa only [Nat.sub_add_cancel ht] using hn
  omega

lemma slow_mono : Monotone slow := by
  intro n m hnm
  exact Nat.sInf_le (hnm.trans (slow_spec m))

lemma slow_tendsto : Tendsto slow atTop atTop := by
  apply tendsto_atTop.2
  intro b
  apply eventually_atTop.2
  refine ⟨threshold (b + 2) + 1, fun n hn ↦ ?_⟩
  by_contra h
  have hlt : slow n < b := by omega
  have hthreshold := threshold_mono (show slow n + 2 ≤ b + 2 by omega)
  have hspec := slow_spec n
  omega

/-- Every graph satisfying this hereditary budget has finite chromatic number. -/
theorem five_colorable_of_budget (G : SimpleGraph V)
    (hbudget : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
        (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ slow A.verts.ncard) :
    G.Colorable 5 := by
  apply ProfileCompactness.global_colorable_of_finite_profile G ShellColoring.scale
  · intro s hp
    exact ShellColoring.five_colorable_of_localBip _ hp
  · intro t ht
    apply HitSets.exists_deleteEdges_localBip_of_subgraph_budget G
      (ShellColoring.scale t) t (threshold t) (HitSets.certificate_bound_le _ _)
    intro A hA hcard
    obtain ⟨E, hE, hb, hc⟩ := hbudget A hA
    exact ⟨E, hE, hb, hc.trans_lt (slow_lt_of_le ht hcard)⟩

end Erdos74.SlowBudget
