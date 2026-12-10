import Submission.Framework

/-!
# Recursion from finite localization to a divergent cost budget

The localization alternative is a hypothesis, not an axiom. The argument stays in
one arbitrary universe and treats disconnected finite graphs by passing to a
non-three-colorable connected component.
-/

namespace BipartiteProfile

open SimpleGraph Filter

universe u

/-- Strictly increasing order thresholds, large enough for each localization step. -/
def coreThreshold (L : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (coreThreshold L k + 1) (L (k + 1) (coreThreshold L k))

@[simp] theorem coreThreshold_zero (L : ℕ → ℕ → ℕ) : coreThreshold L 0 = 0 := rfl

@[simp] theorem coreThreshold_succ (L : ℕ → ℕ → ℕ) (k : ℕ) :
    coreThreshold L (k + 1) =
      max (coreThreshold L k + 1) (L (k + 1) (coreThreshold L k)) := rfl

theorem coreThreshold_strictMono (L : ℕ → ℕ → ℕ) : StrictMono (coreThreshold L) := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)

theorem coreThreshold_mono (L : ℕ → ℕ → ℕ) : Monotone (coreThreshold L) :=
  (coreThreshold_strictMono L).monotone

theorem le_coreThreshold (L : ℕ → ℕ → ℕ) (k : ℕ) : k ≤ coreThreshold L k :=
  (coreThreshold_strictMono L).id_le k

theorem coreThreshold_tendsto (L : ℕ → ℕ → ℕ) :
    Tendsto (coreThreshold L) atTop atTop :=
  (coreThreshold_strictMono L).tendsto_atTop

theorem localization_le_coreThreshold (L : ℕ → ℕ → ℕ) (k : ℕ) :
    L (k + 1) (coreThreshold L k) ≤ coreThreshold L (k + 1) :=
  le_max_right _ _

/-- Strong induction on cost: every connected obstruction contains a core at
one of the recursively defined thresholds. -/
theorem exists_core_of_connected_not_colorable (L : ℕ → ℕ → ℕ)
    (hL : ∀ k m, LocalStep.{u} k m (L k m))
    {V : Type u} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (hnon : ¬ G.Colorable 3) :
    ∃ j, 1 ≤ j ∧ j ≤ cost G ∧ Core G j (coreThreshold L j) := by
  have h : ∀ k, ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
      H.Connected → ¬ H.Colorable 3 → cost H = k →
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ Core H j (coreThreshold L j) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro W _ H hH hnonH hcost
      cases k with
      | zero =>
        have hb : H.IsBipartite := (cost_zero_iff_bipartite H).mp hcost
        exact (hnonH (Colorable.mono (by decide : 2 ≤ 3) hb)).elim
      | succ k =>
        rcases hL (k + 1) (coreThreshold L k) W H hH hnonH hcost with
          hcore | ⟨U, hU, K, hK, hnonK, hcostK, hlift⟩
        · exact ⟨k + 1, Nat.succ_pos _, le_rfl,
            hcore.mono_bound (localization_le_coreThreshold L k)⟩
        · let : Finite U := hU
          obtain ⟨j, hj, hjK, hcore⟩ := ih (cost K) hcostK U K hK hnonK rfl
          have hjk : j ≤ k := by omega
          exact ⟨j, hj, by omega,
            hlift.core (by omega) (coreThreshold_mono L hjk) hcore⟩
  exact h (cost G) V G hconn hnon rfl

/-- The same core alternative for arbitrary finite non-three-colorable graphs. -/
theorem exists_core_of_not_colorable (L : ℕ → ℕ → ℕ)
    (hL : ∀ k m, LocalStep.{u} k m (L k m))
    {V : Type u} [Finite V] (G : SimpleGraph V) (hnon : ¬ G.Colorable 3) :
    ∃ j, 1 ≤ j ∧ j ≤ cost G ∧ Core G j (coreThreshold L j) := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : G.ConnectedComponent, ¬ C.toSimpleGraph.Colorable 3 := by
    rw [colorable_iff_forall_connectedComponent] at hnon
    exact not_forall.mp hnon
  obtain ⟨j, hj, hjC, hcore⟩ := exists_core_of_connected_not_colorable L hL
    C.toSimpleGraph C.connected_toSimpleGraph hC
  exact ⟨j, hj, hjC.trans (cost_component_le G C),
    core_of_injectiveHom C.toSimpleGraph_hom Subtype.val_injective hcore⟩

/-- The thresholds eventually exceed any prescribed order. -/
theorem exists_le_coreThreshold_succ (L : ℕ → ℕ → ℕ) (n : ℕ) :
    ∃ i, n ≤ coreThreshold L (i + 1) :=
  ⟨n, (Nat.le_succ n).trans (le_coreThreshold L (n + 1))⟩

/-- The least threshold index covering the order, shifted by one. There is no
loss factor: the edge-bipartization cost uses the ordinary number of edges. -/
noncomputable def thresholdBudget (L : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.find (exists_le_coreThreshold_succ L n)

theorem thresholdBudget_spec (L : ℕ → ℕ → ℕ) (n : ℕ) :
    n ≤ coreThreshold L (thresholdBudget L n + 1) :=
  Nat.find_spec (exists_le_coreThreshold_succ L n)

/-- Every core at a positive threshold exceeds the inverse-threshold budget. -/
theorem thresholdBudget_lt_of_le_coreThreshold (L : ℕ → ℕ → ℕ)
    {n j : ℕ} (hj : 1 ≤ j) (hn : n ≤ coreThreshold L j) :
    thresholdBudget L n < j := by
  apply (Nat.find_lt_iff (exists_le_coreThreshold_succ L n) j).mpr
  refine ⟨j - 1, by omega, ?_⟩
  simpa only [Nat.sub_add_cancel hj] using hn

theorem thresholdBudget_mono (L : ℕ → ℕ → ℕ) : Monotone (thresholdBudget L) := by
  intro m n hmn
  exact Nat.find_mono (fun _ hk => hmn.trans hk)

/-- The inverse thresholds diverge, even when the localization bounds grow arbitrarily fast. -/
theorem thresholdBudget_tendsto (L : ℕ → ℕ → ℕ) :
    Tendsto (thresholdBudget L) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨coreThreshold L b + 1, ?_⟩
  intro n hn
  by_contra h
  have hle : thresholdBudget L n + 1 ≤ b := by omega
  have hb := (thresholdBudget_spec L n).trans (coreThreshold_mono L hle)
  omega

/-- Only connected induced subgraphs need satisfy the inverse-threshold budget. -/
theorem colorable_of_connected_induced_budget (L : ℕ → ℕ → ℕ)
    (hL : ∀ k m, LocalStep.{u} k m (L k m))
    {V : Type u} [Finite V] (G : SimpleGraph V)
    (hbudget : ∀ S : Set V, S.Finite → (G.induce S).Connected →
      cost (G.induce S) ≤ thresholdBudget L S.ncard) : G.Colorable 3 := by
  classical
  by_contra hnon
  obtain ⟨j, hj, _, hcore⟩ := exists_core_of_not_colorable L hL G hnon
  obtain ⟨S, hS, hcard, hconn, hcost⟩ := hcore
  have hlt := thresholdBudget_lt_of_le_coreThreshold L hj hcard
  have hle := hcost.trans (hbudget S hS hconn)
  omega

/-- A finite graph satisfying the inverse-threshold budget on all induced subgraphs
is three-colorable. -/
theorem colorable_of_induced_budget (L : ℕ → ℕ → ℕ)
    (hL : ∀ k m, LocalStep.{u} k m (L k m))
    {V : Type u} [Finite V] (G : SimpleGraph V)
    (hbudget : ∀ S : Set V, S.Finite →
      cost (G.induce S) ≤ thresholdBudget L S.ncard) : G.Colorable 3 :=
  colorable_of_connected_induced_budget L hL G (fun S hS _ => hbudget S hS)

/-- Abstract finite-graph conclusion of localization, uniformly within any universe.
The localization theorem is an explicit hypothesis of this proved theorem. -/
theorem exists_budget_of_localStep (L : ℕ → ℕ → ℕ)
    (hL : ∀ k m, LocalStep.{u} k m (L k m)) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        (∀ S : Set V, S.Finite → cost (G.induce S) ≤ f S.ncard) → G.Colorable 3 := by
  refine ⟨thresholdBudget L, thresholdBudget_tendsto L, ?_⟩
  intro V _ G hbudget
  exact colorable_of_induced_budget L hL G hbudget

end BipartiteProfile
