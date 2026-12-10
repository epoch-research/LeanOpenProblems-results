import Submission.Retire
import Submission.Posa
import Submission.Heavy

/-!
# The arbitrary-degree reduction

When a cycle has current vertex weight at least one, removing it pays for its single piece
out of the degree-weight prefix potential. When there is no such cycle, Pósa's rotations
locate a nonempty set of active vertices all of whose edges can be retired at linear cost.
The support fee and prefix potential therefore suffice throughout, not once per degree scale.
-/

open SimpleGraph
namespace Erdos184
universe u

open scoped Classical in
/-- A uniform linear bound in the polynomial minimum-degree regime. -/
def PolynomialBound (D : ℕ) := ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
  (∀ v, Fintype.card W ^ 99 ≤ (H.degree v) ^ 100) → cost H ≤ D * Fintype.card W

open scoped Classical in
private theorem amortized {b D : ℕ} (hb : BipartiteBound.{u} b) (hd : PolynomialBound.{u} D)
    {V : Type u} [Fintype V] (G : SimpleGraph V) :
    (cost G : ℝ) ≤ (3 * D + 312531 * b + 3 : ℕ) * ((active G).card : ℝ) + mass G := by
  classical
  let C := 3 * D + 312531 * b + 3
  change (cost G : ℝ) ≤ (C : ℝ) * ((active G).card : ℝ) + mass G
  induction hk : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | h k ih =>
    by_cases he : G = ⊥
    · simp only [he, cost_bot, Nat.cast_zero]
      exact add_nonneg (by positivity) (mass_nonneg _)
    by_cases h : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
        1 ≤ ∑ w ∈ p.toSubgraph.verts.toFinset, degreeWeight (G.degree w)
    · obtain ⟨v,p,hp,hweight⟩ := h
      let R := G \ p.toSubgraph.spanningCoe
      have hRG : R ≤ G := sdiff_le
      have hr : R.edgeFinset.card < k := hk ▸ edgeCard_sdiff_cycle_lt hp
      have hrec := ih R.edgeFinset.card hr R (by simp only [ecard_eq_ncard])
      have hcost : (cost G : ℝ) ≤ 1 + cost R := by exact_mod_cast cost_le_one_add_sdiff_cycle hp
      have hm : mass R + 1 ≤ mass G := mass_sdiff_cycle_add_one_le hp hweight
      have hact : (C : ℝ) * ((active R).card : ℝ) ≤ C * ((active G).card : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left C (active_card_mono hRG)
      linarith
    · obtain ⟨S,hne,hp,hN,hcase⟩ := posa_active G he
      have hl : S.card = 1 ∨ (∑ w ∈ S, degreeWeight (G.degree w)) ≤ 1 := by
        rcases hcase with ho | ⟨v,p,hcy,hs⟩
        · exact Or.inl ho
        right
        have hn : ¬1 ≤ ∑ w ∈ p.toSubgraph.verts.toFinset, degreeWeight (G.degree w) :=
          fun hh ↦ h ⟨v,p,hcy,hh⟩
        apply le_trans _ (lt_of_not_ge hn).le
        apply Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ Set.mem_toFinset.mpr (hs hw))
        exact fun _ _ _ ↦ degreeWeight_nonneg _
      let R := G \ hitGraph G S
      have hRG : R ≤ G := sdiff_le
      have hact : S ⊆ active G := fun v hv ↦ mem_active_iff_degree_pos.mpr (hp v hv)
      have hno : ∀ v ∈ S, ∀ w, ¬ R.Adj v w := fun v hv w hw ↦ (sdiff_hitGraph_adj.mp hw).2.1 hv
      have hr : R.edgeFinset.card < k := hk ▸ edgeCard_lt_of_retire hRG hact hne hno
      have hrec := ih R.edgeFinset.card hr R (by simp only [ecard_eq_ncard])
      have hnat := (cost_le_add_sdiff (hitGraph_le G S)).trans
        (Nat.add_le_add_right (cost_retire hb hd G S hN hp hl) _)
      have hcost : (cost G : ℝ) ≤ (C : ℝ) * S.card + cost R := by exact_mod_cast hnat
      have hsum : (C : ℝ) * ((active R).card + (S.card : ℝ)) ≤ C * ((active G).card : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left C (active_sub_of_no_adj hRG hact hno)
      have hm := mass_mono hRG
      linarith

/-- The bipartite bound and the polynomial-density bound imply an absolute linear cost bound. -/
theorem arbitrary_bound {b D : ℕ} (hb : BipartiteBound.{u} b) (hd : PolynomialBound.{u} D) :
    ∃ C : ℝ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (cost G : ℝ) ≤ C * (Fintype.card V : ℝ) := by
  refine ⟨((3 * D + 312531 * b + 3 : ℕ) : ℝ) + totalDegreeWeight, ?_⟩
  intro V _ G
  have h₁ := amortized hb hd G
  have h₂ : ((3 * D + 312531 * b + 3 : ℕ) : ℝ) * ((active G).card : ℝ) ≤
      (3 * D + 312531 * b + 3 : ℕ) * (Fintype.card V : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Finset.card_le_univ (active G))
  linarith [mass_le_total G]

end Erdos184
