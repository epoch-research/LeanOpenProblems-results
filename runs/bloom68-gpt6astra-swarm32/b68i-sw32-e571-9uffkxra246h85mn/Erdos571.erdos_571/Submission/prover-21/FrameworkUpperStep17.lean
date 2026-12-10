import Submission.FrameworkStep17

/-!
# Upper bounds for the actual rooted anchored realization step

The only analytic input is `AnchoredUpper`, an explicitly quantified proposition
about ordinary anchored subdivisions.  The relabeling, rooted-power containment,
and transport to the realization framework are proved unconditionally.
-/

open Filter SimpleGraph Asymptotics
open scoped Classical

set_option synthInstance.maxSize 4096

noncomputable section

namespace Erdos571.FrameworkStep17

open RealizationFramework11

/-- The general anchored upper theorem needed by the realization step.
No root set, balance certificate, or rooted-power conclusion is assumed. -/
def AnchoredUpper : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (F : SimpleGraph (A ⊕ B)),
    F.Connected →
    (∀ a a' : A, ¬ F.Adj (.inl a) (.inl a')) →
    (∀ b b' : B, ¬ F.Adj (.inr b) (.inr b')) →
    (∀ v, ∃ w, F.Adj v w) →
    ∀ α : ℝ, 1 ≤ α → α < 2 →
      IsBigO atTop (fun n : ℕ => (extremalNumber n F : ℝ))
        (fun n : ℕ => (n : ℝ) ^ α) →
      ∀ k : ℕ,
        IsBigO atTop (fun n : ℕ => (extremalNumber n (AnchoredPaths.graph F k) : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (1 + 1 / ((k : ℝ) + 3 - α)))

/-- Color splitting preserves the actual rooted powers, not just their counts. -/
def data_powerIso (D : RootedBipartiteData) (k t : ℕ) :
    (data D k).power t ≃g
      RootedPower.graph (rawGraph D k) (rawRoots D k) (Fin t) := by
  refine RootedPower.congr (BipartiteSplit.iso (rawGraph D k) (color D k))
    (roots D k : Set (Left D k ⊕ Right D k)) (rawRoots D k) ?_ (Fin t)
  intro v
  change v ∈ (BipartiteSplit.roots (rawRoots D k) (color D k)).toFinset ↔
    BipartiteSplit.original (color D k) v ∈ rawRoots D k
  exact Set.mem_toFinset

/-- The new rooted power has no larger extremal number than anchoring the old power. -/
theorem extremalNumber_data_power_le (D : RootedBipartiteData) (k t : ℕ)
    (ht : 1 ≤ t) (n : ℕ) :
    extremalNumber n ((data D k).power t) ≤
      extremalNumber n
        (AnchoredPaths.graph
          (RootedAnchored.splitPower D.graph (D.roots : Set D.Vertex) (Fin t)) k) := by
  letI : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  rw [SimpleGraph.extremalNumber_congr_right (data_powerIso D k t)]
  exact RootedAnchored.extremalNumber_anchored_le (I := Fin t)
    (D.roots : Set D.Vertex) D.roots_independent k (rawGraph D k)
    (RootedAnchored.graph_le D.graph (D.roots : Set D.Vertex) k) n

/-- An ordinary anchored upper theorem supplies the upper bound for the actual
root-aware, color-split realization data. -/
theorem data_hasUpper (hupper : AnchoredUpper) (D : RootedBipartiteData)
    (hD : D.HasUpper) (k : ℕ) : (data D k).HasUpper := by
  unfold RootedBipartiteData.HasUpper at hD ⊢
  filter_upwards [hD, eventually_ge_atTop 1] with t ht htpos
  letI : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have hsplit :
      IsBigO atTop
        (fun n : ℕ =>
          (extremalNumber n
            (RootedAnchored.splitPower D.graph (D.roots : Set D.Vertex) (Fin t)) : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (D.exponent : ℝ)) := by
    simpa only [RootedAnchored.extremalNumber_splitPower,
      RootedBipartiteData.power] using ht
  have hnoiso : ∀ v, ∃ w,
      (RootedAnchored.splitPower D.graph (D.roots : Set D.Vertex) (Fin t)).Adj v w := by
    let e := RootedAnchored.splitPowerIso D.graph (D.roots : Set D.Vertex) (Fin t)
    intro v
    obtain ⟨w, hw⟩ := RootedPower.no_isolated (I := Fin t)
      (D.roots : Set D.Vertex) D.no_isolated (e v)
    refine ⟨e.symm w, ?_⟩
    apply e.map_adj_iff.mp
    simpa using hw
  have hα₁ : (1 : ℝ) ≤ (D.exponent : ℝ) := by
    exact_mod_cast D.exponent_bounds.1
  have hα₂ : (D.exponent : ℝ) < 2 := by
    exact_mod_cast D.exponent_bounds.2
  have hbound := hupper _ _
    (RootedAnchored.splitPower D.graph (D.roots : Set D.Vertex) (Fin t))
    (RootedAnchored.splitPower_connected (D.roots : Set D.Vertex)
      D.connected.preconnected D.roots_nonempty)
    (RootedAnchored.splitPower_no_left_edges (D.roots : Set D.Vertex) (Fin t) D.no_left)
    (RootedAnchored.splitPower_no_right_edges (D.roots : Set D.Vertex) (Fin t) D.no_right)
    hnoiso (D.exponent : ℝ) hα₁ hα₂ hsplit k
  have hmono :
      IsBigO atTop (fun n : ℕ => (extremalNumber n ((data D k).power t) : ℝ))
        (fun n : ℕ =>
          (extremalNumber n
            (AnchoredPaths.graph
              (RootedAnchored.splitPower D.graph (D.roots : Set D.Vertex) (Fin t)) k) : ℝ)) := by
    apply isBigO_of_le
    intro n
    simp only [Real.norm_natCast]
    exact_mod_cast extremalNumber_data_power_le D k t htpos n
  have hexponent : ((data D k).exponent : ℝ) =
      1 + 1 / ((k : ℝ) + 3 - (D.exponent : ℝ)) := by
    exact_mod_cast data_exponent D k
  rw [hexponent]
  exact hmono.trans hbound

/-- The exact `hstep` interface of `rational_exponents_of_balanced_bounds`.
The subdivision parameter is `ell - 1`, including `k = 0` when `ell = 1`. -/
theorem step_of_anchoredUpper (hupper : AnchoredUpper) (D : RootedBipartiteData)
    (hD : D.HasUpper) (ell : ℕ) (hell : 1 ≤ ell) :
    ∃ E : RootedBipartiteData,
      E.exponent = 1 + 1 / ((ell : ℚ) + 2 - D.exponent) ∧ E.HasUpper := by
  refine ⟨data D (ell - 1), ?_, data_hasUpper hupper D hD (ell - 1)⟩
  have hshift : ((ell - 1 : ℕ) : ℚ) + 3 = (ell : ℚ) + 2 := by
    rw [Nat.cast_sub hell, Nat.cast_one]
    ring
  rw [data_exponent, hshift]

end Erdos571.FrameworkStep17
