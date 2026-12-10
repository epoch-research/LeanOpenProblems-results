import Submission.CapFertileHot

/-! Adapter from degree bounds to all three normalized inputs of the fixed-cap
stability argument. The helper bound here is solely a restatement of the earlier
`eventually_sparse_two_helpers` graft in the common `Stats` convention. -/
namespace Cap713.Sample
open Finset SimpleGraph Filter
open scoped Classical Topology
noncomputable section
variable {n : ℕ}

def helperRel (G : Graph n) (u v : Fin n → Fin n) (x y : Fin n) : Prop :=
  Stats.code G x y = t+1 ∧ Stats.GoodHelpers G x (u x) (v x) ∧
    Stats.sees G x y (u x) ∧ Stats.sees G x y (v x)

lemma stats_helper_eq (G : Graph n) (u v : Fin n → Fin n) :
    Stats.helperMass t G u v = pairCount (helperRel G u v)/(n:ℝ)^2 := by
  rw [← rootSum_oneIf]; unfold Stats.helperMass Stats.avg2 rootSum; congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : helperRel G u v x y <;> unfold helperRel at h <;> simp [oneIf,helperRel,h]

theorem eventually_prepared_helperMass (a b ε : ℝ) (ha : 0<a) (hb : 0<b) (hε : 0<ε) (C : ℝ → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, Prepared G a b C → ∀ u v, Stats.helperMass t G u v ≤ ε := by
  classical
  filter_upwards [eventually_sparse_two_helpers 1 ε a b zero_lt_one hε ha hb C,eventually_gt_atTop (0:ℕ)] with n hh hn
  intro G hp u v; rw [stats_helper_eq,div_le_iff₀ (by positivity)]
  apply le_of_lt (hh G (helperRel G u v) u v hp.free hp.lower hp.upper hp.hot_bound ?_)
  intro x y h; obtain ⟨hc,_,_,hneq,h₁,h₂⟩ := And.intro h.1 h.2.1
  refine ⟨hc,hneq,?_⟩
  have seen (z : Fin n) (hz : Stats.sees G x y z) : 2 ≤ ((pool G x y).filter (G.Adj z)).card := by
    have he : (pool G x y).filter (G.Adj z) = Stats.pool G x y ∩ G.neighborFinset z := by
      ext l; simp only [mem_filter,mem_inter,mem_neighborFinset]; rfl
    rw [he]; exact hz
  intro z hz; rcases mem_insert.mp hz with rfl|hz
  · exact ⟨by rw [one_mul]; exact h₁,seen _ h.2.2.1⟩
  · obtain rfl := mem_singleton.mp hz
    exact ⟨by rw [one_mul]; exact h₂,seen _ h.2.2.2⟩

/-- Uniform in the graph and *all* helper prescriptions. In particular this finite
interface allows varying the fixed preparation constants by diagonal selection. -/
theorem eventually_stability_inputs (a b ε : ℝ) (ha : 0<a) (hb : 0<b) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, H.Free G →
      (∀ x, 0<G.degree x → a*Real.sqrt n ≤ G.degree x) → (∀ x, G.degree x ≤ b*Real.sqrt n) →
      Stats.high t G ≤ 16*Stats.low G + ε ∧ Stats.openMass t G ≤ ε ∧ ∀ u v, Stats.helperMass t G u v ≤ ε := by
  obtain ⟨C,hC⟩ := exists_hot_cap b hb
  filter_upwards [eventually_prepared_barrier a b ε ha hb hε C,eventually_prepared_openMass a b ε ha hb hε C,
    eventually_prepared_helperMass a b ε ha hb hε C] with n hh ho hm
  intro G hf hlo hD; have hp : Prepared G a b C := ⟨hf,hlo,hD,hC _ _ hf hD⟩
  exact ⟨hh G hp,ho G hp,hm G hp⟩

/-- Literal varying-net interface for the three non-peak hypotheses of stability. -/
theorem stability_inputs {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop) (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hfree : ∀ᶠ i in F, H.Free (G i))
    (hl : ∀ᶠ i in F, ∀ x, 0<(G i).degree x → a*Real.sqrt (N i) ≤ (G i).degree x)
    (hu : ∀ᶠ i in F, ∀ x, (G i).degree x ≤ b*Real.sqrt (N i)) :
    (∀ ε : ℝ, 0<ε → ∀ᶠ i in F, Stats.high t (G i) ≤ 16*Stats.low (G i)+ε) ∧
    Tendsto (fun i => Stats.openMass t (G i)) F (𝓝 0) ∧
    ∀ u v : (i : ι) → Fin (N i) → Fin (N i), Tendsto (fun i => Stats.helperMass t (G i) (u i) (v i)) F (𝓝 0) := by
  obtain ⟨hh,ho⟩ := barrier_and_open_of_degree_bounds G hn a b ha hb hfree hl hu
  refine ⟨hh,ho,?_⟩; intro u v; apply tendsto_order.mpr; constructor
  · intro c hc; apply Eventually.of_forall; intro i
    rw [stats_helper_eq]; exact hc.trans_le (div_nonneg (size_nonneg _) (sq_nonneg _))
  intro ε hε
  filter_upwards [hn.eventually (eventually_stability_inputs a b (ε/2) ha hb (half_pos hε)),hfree,hl,hu] with i h hf hlo hD
  exact ((h _ hf hlo hD).2.2 (u i) (v i)).trans_lt (half_lt_self hε)

end
end Cap713.Sample
