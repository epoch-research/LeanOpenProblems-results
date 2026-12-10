import Submission.StarWindowPotential

/-!
# Actual deletion refunds at one fixed price

The potential is defined for arbitrary finite graphs. Each payment is charged
to one original connected parent, and computed against its entire ACTUAL
remainder, including all new components and retained isolates. Only the one
parent minimum is debited. The adaptive pool minimum is never substituted.
-/

set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

open SimpleGraph PhysicalGraph SelectiveScaffold StarWindowCompletion StarWindowPotential
open scoped Classical

namespace StarWindowPayment

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma degree_ge_two_of_connected_even (hg : G.Connected) (hp : G ≠ ⊥)
    (he : EvenGraph G) (v : V) : 2 ≤ G.degree v := by
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hp
  letI : Nontrivial V := hab.nontrivial
  have hpos := hg.preconnected.degree_pos_of_nontrivial v
  obtain ⟨k, hk⟩ := he v
  omega

lemma singleton_proper_of_positive (hp : G ≠ ⊥) (v : V) : ({v} : Finset V) ≠ Finset.univ := by
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hp
  intro he
  have ha : a = v := Finset.mem_singleton.mp (he.symm ▸ Finset.mem_univ a)
  have hb : b = v := Finset.mem_singleton.mp (he.symm ▸ Finset.mem_univ b)
  exact hab.ne (ha.trans hb.symm)

/-- Full original stars plus simplicity, not an upper degree window. -/
lemma degree_lt_support {Ω P : Finset V} (hPΩ : P ⊆ Ω)
    (hstars : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) {v : V} (hv : v ∈ P) :
    G.degree v < Ω.card := by
  have hsub : G.neighborFinset v ⊆ Ω := fun w hw => hstars v hv w ((mem_neighborFinset _ _ _).mp hw)
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hsub, ?_⟩
  intro heq
  have hvn : v ∈ G.neighborFinset v := heq.symm ▸ hPΩ hv
  exact ((mem_neighborFinset _ _ _).mp hvn).ne rfl

lemma original_minDegree_lt_support {Ω P : Finset V} (hP : P.Nonempty) (hPΩ : P ⊆ Ω)
    (hstars : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) : G.minDegree < Ω.card := by
  obtain ⟨v, hv⟩ := hP
  exact (G.minDegree_le_degree v).trans_lt (degree_lt_support hPΩ hstars hv)

lemma degree_remainder_cycle (C : G.Subgraph) (hc : IsCycle C.coe) (v : V) :
    (remainder G {C}).degree v = G.degree v - if v ∈ C.verts then 2 else 0 := by
  rw [degree_remainder]
  have hd : (familyGraph {C}).degree v = C.spanningCoe.degree v := by
    congr! 1
    exact familyGraph_singleton C
  rw [hd, degree_cycle C hc]

/-- Exact ACTUAL packing-deletion formula. There is one original parent
minimum, not one debit per child and not the minimum of a selected pool. -/
lemma packing_deletion_formula (Λ : ℝ) (hg : G.Connected) (D : Finset G.Subgraph) :
    W Λ G - W Λ (remainder G D) =
      (isolatedVertices (remainder G D)).card + (positiveComponents (remainder G D)).card - 1 +
      (mu (remainder G D) - G.minDegree) / (2 * Λ) :=
  W_drop_connected_isolates Λ hg (remainder G D)

/-- Exact logarithmic loss, for the very same original-degree weight used by
protected rotation. No approximation to `exp 1` or `log` is made. -/
lemma J_drop_cycle {u : V} (C : G.Walk u u) (hc : C.IsCycle) :
    J G - J (remainder G {C.toSubgraph}) = ProtectedRotation.cycleWeight G C := by
  have hpoint : ∀ v : V, j (G.degree v) - j ((remainder G {C.toSubgraph}).degree v) =
      if v ∈ C.support.toFinset then ProtectedRotation.degreeWeight (G.degree v) else 0 := by
    intro v
    rw [degree_remainder_cycle C.toSubgraph (walk_isCycle_toSubgraph hc)]
    by_cases hv : v ∈ C.support.toFinset
    · have hvc : v ∈ C.toSubgraph.verts := C.mem_verts_toSubgraph.mpr (List.mem_toFinset.mp hv)
      rw [if_pos hvc, if_pos hv]
      apply j_sub_two
      have hle := degree_le_of_le (v := v) C.toSubgraph.spanningCoe_le
      have hdeg := degree_cycle C.toSubgraph (walk_isCycle_toSubgraph hc) v
      rw [if_pos hvc] at hdeg
      omega
    · have hvc : v ∉ C.toSubgraph.verts := fun h => hv (List.mem_toFinset.mpr (C.mem_verts_toSubgraph.mp h))
      rw [if_neg hvc, if_neg hv, Nat.sub_zero, sub_self]
  unfold J
  rw [← Finset.sum_sub_distrib]
  simp_rw [hpoint]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  rfl

/-- All actual child minima after one simple cycle. The statement includes
complete erasure: then its left side is zero, forcing the same bound. -/
lemma mu_after_cycle (hg : G.Connected) (C : G.Subgraph) (hc : IsCycle C.coe) :
    (G.minDegree : ℝ) - 2 ≤ mu (remainder G {C}) := by
  letI : Nonempty V := hg.nonempty
  apply le_mu_of_degree_lower
  intro v
  have hmin := G.minDegree_le_degree v
  have hdeg := degree_remainder_add {C} v
  have hCdeg : (familyGraph {C}).degree v ≤ 2 := by
    have hd : (familyGraph {C}).degree v = C.spanningCoe.degree v := by
      congr! 1
      exact familyGraph_singleton C
    rw [hd, degree_cycle C hc]
    split_ifs <;> omega
  have h : G.minDegree ≤ (remainder G {C}).degree v + 2 := by omega
  have hr : (G.minDegree : ℝ) ≤ ((remainder G {C}).degree v : ℝ) + 2 := by exact_mod_cast h
  linarith

lemma W_drop_cycle {Λ : ℝ} (hΛ : 0 < Λ) (hg : G.Connected)
    (C : G.Subgraph) (hc : IsCycle C.coe) :
    -(1 / Λ) ≤ W Λ G - W Λ (remainder G {C}) := by
  letI : Nonempty V := hg.nonempty
  rw [W_drop_connected Λ hg]
  have hcomp : (1 : ℝ) ≤ components (remainder G {C}) := by
    exact_mod_cast components_pos (remainder G {C})
  have hmu := mu_after_cycle hg C hc
  have hdiv : -(1 / Λ) ≤ (mu (remainder G {C}) - G.minDegree) / (2 * Λ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Λ)).mpr
    have heq : -(1 / Λ) * (2 * Λ) = -2 := by field_simp
    rw [heq]
    linarith
  linarith

/-- A heavy actual cycle pays at least one at every once-fixed `Λ ≥ 1`. -/
theorem heavy_cycle_paid {Λ : ℝ} (hΛ : 1 ≤ Λ) (hg : G.Connected)
    {u : V} (C : G.Walk u u) (hc : C.IsCycle) (hw : 2 ≤ ProtectedRotation.cycleWeight G C) :
    1 ≤ PhiLambda Λ G - PhiLambda Λ (remainder G {C.toSubgraph}) := by
  have hW := W_drop_cycle (by linarith : 0 < Λ) hg C.toSubgraph (walk_isCycle_toSubgraph hc)
  have hJ := J_drop_cycle C hc
  have hi : 1 / Λ ≤ 1 := (div_le_one (by linarith : 0 < Λ)).mpr hΛ
  unfold PhiLambda
  linarith

/-- Original-parent LSMW refund. Only full original-star closure, properness,
and the exact retirement fraction are used; helper degrees are unrestricted. -/
theorem star_packing_W_loss {Λ : ℝ} (hΛ : (2 : ℝ)^44 ≤ Λ) (hg : G.Connected)
    {Ω P S : Finset V} (hP : P.Nonempty) (hPΩ : P ⊆ Ω)
    (hstars : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    {D : Finset G.Subgraph} (hs : S ≠ Finset.univ)
    (hret : (1 / (2 : ℝ)^44) * Ω.card ≤ S.card)
    (hcover : ∀ v ∈ S, ∀ w, G.Adj v w → ∃ C ∈ D, C.Adj v w) :
    (1 / (2 : ℝ)^45) * Ω.card ≤ W Λ G - W Λ (remainder G D) := by
  have hΛpos : 0 < Λ := by norm_num at hΛ; linarith
  have hdrop := W_drop_retired hΛpos hg S hs (fun v hv => remainder_degree_zero (hcover v hv))
  have hmin : (G.minDegree : ℝ) ≤ (Ω.card : ℝ) := by
    exact_mod_cast (original_minDegree_lt_support hP hPΩ hstars).le
  have hdebit : (G.minDegree : ℝ) / (2 * Λ) ≤ (1 / (2 : ℝ)^45) * Ω.card := by
    calc
      (G.minDegree : ℝ) / (2 * Λ) ≤ (Ω.card : ℝ) / (2 * Λ) :=
        div_le_div_of_nonneg_right hmin (by positivity)
      _ ≤ (Ω.card : ℝ) / (2 * (2 : ℝ)^44) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by linarith)
      _ = _ := by norm_num; ring
  norm_num at hret hdebit ⊢
  linarith

/-- The exact price `5*2^47`, with the safe rounded price `2^50`. -/
theorem star_packing_paid {Λ : ℝ} (hΛ : (2 : ℝ)^44 ≤ Λ) (hg : G.Connected)
    {Ω P S : Finset V} (hP : P.Nonempty) (hPΩ : P ⊆ Ω)
    (hstars : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
    {D : Finset G.Subgraph} (hs : S ≠ Finset.univ)
    (hret : (1 / (2 : ℝ)^44) * Ω.card ≤ S.card)
    (hcover : ∀ v ∈ S, ∀ w, G.Adj v w → ∃ C ∈ D, C.Adj v w)
    (hbill : (D.card : ℝ) < 20 * Ω.card) :
    (1 / (2 : ℝ)^45) * Ω.card ≤ PhiLambda Λ G - PhiLambda Λ (remainder G D) ∧
    (D.card : ℝ) ≤ (5 * (2 : ℝ)^47) * (W Λ G - W Λ (remainder G D)) ∧
    (D.card : ℝ) ≤ (2 : ℝ)^50 * (PhiLambda Λ G - PhiLambda Λ (remainder G D)) := by
  have hW := star_packing_W_loss hΛ hg hP hPΩ hstars hs hret hcover
  have hJ := J_drop_nonneg (remainder_le D)
  have hPhi : W Λ G - W Λ (remainder G D) ≤ PhiLambda Λ G - PhiLambda Λ (remainder G D) := by
    unfold PhiLambda
    linarith
  have hp : (D.card : ℝ) ≤ (5 * (2 : ℝ)^47) * (W Λ G - W Λ (remainder G D)) := by
    norm_num at hW ⊢
    linarith
  refine ⟨hW.trans hPhi, hp, ?_⟩
  have hn : 0 ≤ W Λ G - W Λ (remainder G D) :=
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)).trans hW
  norm_num at hp ⊢
  nlinarith

/-- The bounded-minimum fallback has refund strictly greater than one half
and is paid at the SAME fixed price `A = Λ`. -/
theorem low_degree_paid {Λ : ℝ} (hΛ : 0 < Λ) (hg : G.Connected) (hp : G ≠ ⊥)
    (he : EvenGraph G) (hlow : (G.minDegree : ℝ) < Λ) :
    ∃ D : Finset G.Subgraph,
      (∀ C ∈ D, IsCycle C.coe) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ∧
      EvenGraph (remainder G D) ∧
      (remainder G D).edgeFinset.card < G.edgeFinset.card ∧
      2 * D.card = G.minDegree ∧
      (1 / 2 : ℝ) < W Λ G - W Λ (remainder G D) ∧
      (D.card : ℝ) ≤ Λ * (PhiLambda Λ G - PhiLambda Λ (remainder G D)) := by
  letI : Nonempty V := hg.nonempty
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  obtain ⟨D, hc, hd, hcover, hcard, hEven⟩ := single_vertex_completion G he v
  have hz : ∀ w ∈ ({v} : Finset V), (remainder G D).degree w = 0 := by
    intro w hw
    have hwv := Finset.mem_singleton.mp hw
    subst w
    exact remainder_degree_zero hcover
  have hdrop := W_drop_retired hΛ hg {v} (singleton_proper_of_positive hp v) hz
  have hhalf : (G.minDegree : ℝ) / (2 * Λ) < (1 / 2 : ℝ) := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * Λ)).mpr
    nlinarith
  have hW : (1 / 2 : ℝ) < W Λ G - W Λ (remainder G D) := by
    simp only [Finset.card_singleton, Nat.cast_one] at hdrop
    linarith
  have hJ := J_drop_nonneg (remainder_le D)
  have hPhi : (1 / 2 : ℝ) < PhiLambda Λ G - PhiLambda Λ (remainder G D) := by
    unfold PhiLambda
    linarith
  have hcard' : 2 * D.card = G.minDegree := hcard.trans hv.symm
  have hcardR : 2 * (D.card : ℝ) = (G.minDegree : ℝ) := by exact_mod_cast hcard'
  have hsmall : (remainder G D).edgeFinset.card < G.edgeFinset.card := by
    apply remainder_edges_lt
    have hpos : 0 < G.degree v := lt_of_lt_of_le (by norm_num) (degree_ge_two_of_connected_even hg hp he v)
    obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr ((degree_pos _ _).mp hpos)
    exact ⟨v, w, hcover w hw⟩
  refine ⟨D, hc, hd, hEven, hsmall, hcard', hW, ?_⟩
  nlinarith

end StarWindowPayment
