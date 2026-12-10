import Submission.Graph.ConstructionsIncidence

/-! Balancedness of the two-hub constructor, using the endpoint-hit/far-edge
partition from Closure §2. All inequalities are division-free natural-number
inequalities, including the length-one case. -/
namespace Erdos571Proof
namespace RootedGraph

open Function SimpleGraph Finset
attribute [local instance] Classical.propDecidable

noncomputable def AOldSet (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m)) :
    Finset (Fin F.nonroots) := univ.filter (fun u => Sum.inl u ∈ s)

noncomputable def AInternalSet (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m))
    (e : F.AEdge) : Finset (Fin m) := univ.filter (fun i => Sum.inr (e, i) ∈ s)

noncomputable def APathSet (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m))
    (e : F.AEdge) : Finset (Fin (m + 1)) :=
  univ.filter (fun i =>
    F.ASelected m s (.inr (Subdivision.leftPoint F.graph F.coloring m (e, i))) ∨
    F.ASelected m s (.inr (Subdivision.rightPoint F.graph F.coloring m (e, i))))

 def ATouches (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m)) (e : F.AEdge) : Prop :=
  F.nonrootSelected (F.AOldSet m s) e.1.1 ∨ F.nonrootSelected (F.AOldSet m s) e.1.2

 theorem ASelected_old (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m)) (v : F.Vertex) :
    F.ASelected m s (.inr (.inl v)) ↔ F.nonrootSelected (F.AOldSet m s) v := by
  cases v <;> simp [ASelected, nonrootSelected, AOldSet]

 theorem A_selected_card (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m)) :
    s.card = (F.AOldSet m s).card + ∑ e, (F.AInternalSet m s e).card := by
  have h := FiniteCounting.card_sum_selection s
  rw [FiniteCounting.card_filter_prod] at h
  convert h using 1
  congr 1
  · congr 1
    ext u
    simp [AOldSet]
  · apply Finset.sum_congr
    · ext e; simp
    · intro e he
      congr 1
      ext i
      simp [AInternalSet]

 theorem A_incident_card (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m)) :
    (F.AIncidentSet m s).card = (F.AOldSet m s).card + ∑ e, (F.APathSet m s e).card := by
  have hh : (univ.filter (fun v : {v : F.Vertex // F.isNonroot v} =>
      F.ASelected m s (TwoHub.left F.graph F.coloring m F.isNonroot (.inr v)) ∨
      F.ASelected m s (TwoHub.right F.graph F.coloring m F.isNonroot (.inr v)))).card =
      (F.AOldSet m s).card := by
    rw [FiniteCounting.card_filter_equiv F.attachEquiv]
    simp [attachEquiv, TwoHub.left, TwoHub.right, ASelected, AOldSet]
  unfold AIncidentSet
  rw [FiniteCounting.card_filter_sum, hh, FiniteCounting.card_filter_prod]
  change (∑ e, (F.APathSet m s e).card) + (F.AOldSet m s).card = _
  omega

 theorem AInternalSet_card_le (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m))
    (e : F.AEdge) : (F.AInternalSet m s e).card ≤ m :=
  PathIncidence.card_le _

 theorem APathSet_prev (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m))
    (e : F.AEdge) (i : Fin m) (hi : i ∈ F.AInternalSet m s e) :
    i.castSucc ∈ F.APathSet m s e := by
  apply Finset.mem_filter.mpr
  refine ⟨mem_univ _, Or.inr ?_⟩
  rw [Subdivision.rightPoint_castSucc]
  exact (Finset.mem_filter.mp hi).2

 theorem APathSet_next (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m))
    (e : F.AEdge) (i : Fin m) (hi : i ∈ F.AInternalSet m s e) :
    i.succ ∈ F.APathSet m s e := by
  apply Finset.mem_filter.mpr
  refine ⟨mem_univ _, Or.inl ?_⟩
  rw [Subdivision.leftPoint_succ]
  exact (Finset.mem_filter.mp hi).2

 theorem APathSet_bound_hit (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m))
    (e : F.AEdge) (he : F.ATouches m s e) :
    (F.AInternalSet m s e).card + 1 ≤ (F.APathSet m s e).card := by
  rcases he with hl | hr
  · apply PathIncidence.bound_left _ _ (F.APathSet_next m s e)
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _, Or.inl ?_⟩
    rw [Subdivision.leftPoint_zero]
    exact (F.ASelected_old m s _).2 hl
  · apply PathIncidence.bound_right _ _ (F.APathSet_prev m s e)
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _, Or.inr ?_⟩
    rw [Subdivision.rightPoint_last]
    exact (F.ASelected_old m s _).2 hr

 theorem APathSet_mul_bound (F : RootedGraph) (m : ℕ) (s : Finset (F.ANonroot m))
    (e : F.AEdge) :
    (m + 1) * (F.AInternalSet m s e).card ≤ m * (F.APathSet m s e).card :=
  PathIncidence.mul_bound _ _ (F.APathSet_prev m s e) (F.APathSet_next m s e)

/-- The complete balancedness inequality before finite reindexing. -/
theorem A_raw_balance (F : RootedGraph) (m : ℕ) (hF : F.Balanced)
    (s : Finset (F.ANonroot m)) :
    (F.nonroots + (m + 1) * F.edges) * s.card ≤
      (F.nonroots + m * F.edges) * (F.AIncidentSet m s).card := by
  classical
  let X := F.AOldSet m s
  let hit : Finset F.AEdge := univ.filter (F.ATouches m s)
  let far : Finset F.AEdge := univ.filter (fun e => ¬ F.ATouches m s e)
  let M₁ := ∑ e ∈ hit, (F.AInternalSet m s e).card
  let M₀ := ∑ e ∈ far, (F.AInternalSet m s e).card
  let P₁ := ∑ e ∈ hit, (F.APathSet m s e).card
  let P₀ := ∑ e ∈ far, (F.APathSet m s e).card
  have hJ : M₁ + M₀ = ∑ e, (F.AInternalSet m s e).card :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hP : P₁ + P₀ = ∑ e, (F.APathSet m s e).card :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hbalance : F.edges * X.card ≤ F.nonroots * hit.card := by
    have h := hF X
    rw [F.incidentEdges_card_colored] at h
    convert h using 1
    congr 1
    congr 1
    ext e
    simp [hit, ATouches, X]
  have hcap₁ : M₁ ≤ m * hit.card := by
    calc
      M₁ ≤ ∑ e ∈ hit, m := Finset.sum_le_sum (fun e _ => F.AInternalSet_card_le m s e)
      _ = m * hit.card := by simp [Nat.mul_comm]
  have hcap₀ : M₀ ≤ m * F.edges := by
    calc
      M₀ ≤ ∑ e ∈ far, m := Finset.sum_le_sum (fun e _ => F.AInternalSet_card_le m s e)
      _ = m * far.card := by simp [Nat.mul_comm]
      _ ≤ m * Fintype.card F.AEdge := Nat.mul_le_mul_left m far.card_le_univ
      _ = _ := by rw [ColoredEdge.card]; rfl
  have hinc₁ : hit.card + M₁ ≤ P₁ := by
    calc
      hit.card + M₁ = ∑ e ∈ hit, ((F.AInternalSet m s e).card + 1) := by
        simp [Finset.sum_add_distrib, M₁, Nat.add_comm]
      _ ≤ P₁ := Finset.sum_le_sum (fun e he => F.APathSet_bound_hit m s e
        ((Finset.mem_filter.mp he).2))
  have hinc₀ : (m + 1) * M₀ ≤ m * P₀ := by
    simpa only [M₀, P₀, Finset.mul_sum] using
      (Finset.sum_le_sum (s := far) (fun e _ => F.APathSet_mul_bound m s e))
  have h := PathIncidence.balance_arithmetic F.nonroots F.edges m X.card hit.card
    M₁ M₀ P₁ P₀ hbalance hcap₁ hcap₀ hinc₁ hinc₀
  rw [F.A_selected_card, F.A_incident_card, ← hJ, ← hP]
  simpa only [Nat.add_assoc] using h

/-- The two-hub constructor preserves the exact incident-edge notion of balance
from `Core`. No positivity or connectedness hypothesis is needed for this step. -/
theorem AInternal_balanced (F : RootedGraph) (m : ℕ) (hF : F.Balanced) :
    (F.AInternal m).Balanced := by
  intro s
  simp only [F.AInternal_edges, F.AInternal_nonroots, F.AInternal_incidentEdges_card]
  rw [← F.card_ASelectedSet m s]
  exact F.A_raw_balance m hF (F.ASelectedSet m s)

 theorem A_balanced (F : RootedGraph) (k : ℕ) (hF : F.Balanced) : (F.A k).Balanced :=
  F.AInternal_balanced _ hF

end RootedGraph
end Erdos571Proof
