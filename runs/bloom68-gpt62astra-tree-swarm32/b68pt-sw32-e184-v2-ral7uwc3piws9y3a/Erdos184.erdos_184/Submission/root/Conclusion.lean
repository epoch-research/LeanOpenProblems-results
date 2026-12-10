import Submission.Small

/-! Conversion of cardinal bounds on supported subgraphs to an asymptotic bound. -/

namespace EG184
open SimpleGraph Filter
open scoped Classical
noncomputable section

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {b : ℕ}

lemma cost_of_support_finset (S : Finset V) (hs : G.support ⊆ (S : Set V)) :
    cost G ≤ @cost _ (Finset.fintypeCoeSort S) (G.induce (S : Set V)) := by
  apply (cost_of_support _ hs).trans_eq
  exact congrArg (fun f : Fintype S ↦ @cost _ f (G.induce (S : Set V))) (Subsingleton.elim _ _)

lemma supported_bip_bound (S : Finset V) (hs : G.support ⊆ (S : Set V))
    (h : BipBound S b) (s : Set V) (hx : ∀ {u v}, G.Adj u v → (u ∈ s ↔ v ∉ s)) :
    cost G ≤ b * S.card := by
  have hc := (h (G.induce (S : Set V)) (Subtype.val ⁻¹' s) (by intro u v ha; exact hx ha))
  apply (cost_of_support_finset _ hs).trans
  exact_mod_cast (Fintype.card_coe S) ▸ ((@cost_le S (Finset.fintypeCoeSort S) _ _).mpr hc)

private lemma degree_induce_congr (S : Finset V) (hs : G.support ⊆ ↑S) (v : S)
    (i : Fintype ((G.induce (S : Set V)).neighborSet v)) (j : Fintype (G.neighborSet v.val)) :
    @SimpleGraph.degree _ (G.induce (S : Set V)) v i = @SimpleGraph.degree V G v.1 j := by
  have h := degree_induce_of_support_subset hs v
  exact (congrArg (fun f ↦ @SimpleGraph.degree _ (G.induce (S : Set V)) v f) (Subsingleton.elim _ _ )).trans
    (h.trans (congrArg (fun f ↦ @SimpleGraph.degree V G v.1 f) (Subsingleton.elim _ _)))

lemma supported_dense_bound (S : Finset V) (hs : G.support ⊆ (S : Set V)) (a : ℝ)
    (h : ∀ (K : SimpleGraph S), (∀ v, (Fintype.card S : ℝ) ^ a ≤ K.degree v) →
      Covered K (b * Fintype.card S))
    (hx : ∀ v ∈ S, (S.card : ℝ) ^ a ≤ G.degree v) : cost G ≤ b * S.card := by
  apply (cost_of_support_finset S hs).trans
  have hc := h (G.induce (S : Set V)) (by
    intro v
    have hv := hx v v.2
    rw [← degree_induce_congr S hs v _ _] at hv
    simpa only [Fintype.card_coe] using hv)
  simpa only [Fintype.card_coe] using (@cost_le S (Finset.fintypeCoeSort S) _ _).mpr hc

/-- Absorb all orders below the threshold into the same linear constant. -/
lemma dense_bound_all {a : ℝ} (N₀ C : ℕ)
    (h : ∀ {U : Type u} [Fintype U] (H : SimpleGraph U), N₀ ≤ Fintype.card U →
      (∀ v, (Fintype.card U : ℝ) ^ a ≤ H.degree v) → Covered H (C * Fintype.card U))
    {U : Type u} [Fintype U] (H : SimpleGraph U)
    (hm : ∀ v, (Fintype.card U : ℝ) ^ a ≤ H.degree v) : Covered H (max N₀ C * Fintype.card U) := by
  by_cases hn : N₀ ≤ Fintype.card U
  · exact (h H hn hm).weaken (Nat.mul_le_mul_right _ (le_max_right ..))
  · refine (covered_card_edges H).weaken (H.card_edgeFinset_le_card_choose_two.trans ?_)
    have hh : Fintype.card U ≤ max N₀ C := (le_of_lt (lt_of_not_ge hn)).trans (le_max_left ..)
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self ..).trans (by gcongr <;> omega)

lemma dense_uniform {a : ℝ} {C : ℕ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U),
      Fintype.card U = n → (∀ v, (n : ℝ) ^ a ≤ G.degree v) → Covered G (C * n)) :
    ∃ D : ℕ, ∀ {U : Type u} [Fintype U] (G : SimpleGraph U),
      (∀ v, (Fintype.card U : ℝ) ^ a ≤ G.degree v) → Covered G (D * Fintype.card U) := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨max N C, fun G hm ↦ dense_bound_all N C ?_ G hm⟩
  intro U _ H hn hh
  exact hN _ hn H rfl hh

lemma cost_bot : cost (⊥ : SimpleGraph V) = 0 := Nat.eq_zero_of_le_zero (cost_le.mpr covered_bot)

theorem conclusion (C : ℝ) (h : ∀ {U : Type u} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U), (cost G : ℝ) ≤ C * Fintype.card U) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U),
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, Piece H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card U) := by
  refine ⟨fun n ↦ C * (n : ℝ), (Asymptotics.isBigO_refl _ _).const_mul_left _, ?_⟩
  intro U _ _ G
  obtain ⟨D,hp,hd,hc⟩ := cost_covered (G := G)
  refine ⟨D,hp,hd,?_⟩
  change (D.card : ℝ) ≤ (C:ℝ) * (Fintype.card U:ℝ)
  exact (Nat.cast_le.mpr hc).trans (h G)

end
end EG184
