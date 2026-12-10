import Submission.Wire713.Midpoint

/-! # Peeling a near-peak quotient at midpoint orders

The loss from passing to an induced high-minimum-degree subgraph is linear.
Padding back with isolated vertices lets us apply the midpoint gap at the
*original* quotient order, even if many vertices were peeled.
-/
open SimpleGraph Finset

namespace Mid713
universe u
variable {V W U : Type*}

open scoped Classical in
/-- An induced subgraph (possibly empty) with all degrees at least `k`.
The edge loss is at most `k` per removed vertex. -/
theorem exists_degree_core [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ s : Set V, (∀ x : s, k ≤ (G.induce s).degree x) ∧
      G.edgeFinset.card ≤ (G.induce s).edgeFinset.card + k * (Fintype.card V - Fintype.card s) := by
  classical
  let score (s : Set V) := (G.induce s).edgeFinset.card + k * (Fintype.card V - Fintype.card s)
  obtain ⟨s, _, hmax⟩ := exists_max_image (univ : Finset (Set V)) score univ_nonempty
  refine ⟨s, ?_, ?_⟩
  · intro x
    -- View the deletion inside `G[s]` as a subset of the original host.
    let t : Set V := {y | y ∈ s ∧ y ≠ x.val}
    let e : (G.induce s).induce {x}ᶜ ≃g G.induce t :=
      { toFun := fun y ↦ ⟨y.val.val, y.val.prop, fun h ↦ y.prop (Subtype.ext h)⟩
        invFun := fun y ↦ ⟨⟨y.val, y.prop.1⟩, fun h ↦ y.prop.2 (congrArg Subtype.val h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hc : Fintype.card t = Fintype.card s - 1 := by
      rw [← Fintype.card_congr e.toEquiv, Fintype.card_compl_set, Set.card_singleton]
    have he : (G.induce t).edgeFinset.card = (G.induce s).edgeFinset.card - (G.induce s).degree x := by
      rw [← e.card_edgeFinset_eq, card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]
    have hpos := Fintype.card_pos_iff.mpr (show Nonempty s from ⟨x⟩)
    have hle : Fintype.card s ≤ Fintype.card V := Fintype.card_subtype_le (· ∈ s)
    have hc' : Fintype.card V - Fintype.card t = (Fintype.card V - Fintype.card s) + 1 := by
      rw [hc]
      omega
    have h := hmax t (mem_univ t)
    dsimp only [score] at h
    simp only [edgeFinset_card, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at h he hc' ⊢
    rw [he, hc', Nat.mul_add, Nat.mul_one] at h
    omega
  · have h := hmax Set.univ (mem_univ _)
    dsimp only [score] at h
    have e := (induceUnivIso G).card_edgeFinset_eq
    simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at e h ⊢
    rw [e] at h
    exact (Nat.le_add_right _ _).trans h

/-- Padding along `e` preserves `H`-freeness when `H` has no isolated vertices. -/
theorem free_map_of_forall_exists_adj {G : SimpleGraph V} {H : SimpleGraph W} (e : V ↪ U)
    (hH : ∀ w, ∃ w', H.Adj w w') (hG : H.Free G) : H.Free (G.map e) := by
  rintro ⟨f⟩
  have hrange (w : W) : ∃ v, e v = f w := by
    obtain ⟨w', hw'⟩ := hH w
    obtain ⟨v, _, _, hv, _⟩ := (map_adj e G _ _).mp (f.toHom.map_adj hw')
    exact ⟨v, hv⟩
  choose g hg using hrange
  apply hG
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro x y hxy
    apply (map_adj_apply (f := e)).mp
    rw [hg x, hg y]
    exact f.toHom.map_adj hxy
  · intro x y hxy
    exact f.injective ((hg x).symm.trans ((congrArg e hxy).trans (hg y)))


open scoped Classical in
private theorem pair_bound [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hf : (completeBipartiteGraph (Fin 2) (Fin 2)).Free G) {x y : V} (hne : x ≠ y) :
    Fintype.card (G.commonNeighbors x y) ≤ 1 := by
  by_contra! h
  have hsize : 2 ≤ (G.commonNeighbors x y).toFinset.card := by rw [Set.toFinset_card]; omega
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq hsize
  apply hf
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨{x, y}, S, by simp [hne], by simpa using hc, ?_⟩
  intro a ha b hb
  have hadj := G.mem_commonNeighbors.mp (Set.mem_toFinset.mp (hS hb))
  simp only [Finset.mem_coe, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact hadj.1
  · exact hadj.2

private theorem F_nbr : ∀ x, ∃ y, F.Adj x y := by decide

open scoped Classical in
/-- At every sufficiently large midpoint order, any nearly extremal graph contains an
induced subgraph of arbitrarily prescribed (fixed) minimum degree on which at least
one of the two layout seeds exists. The tolerance is independent of the desired degree. -/
theorem midpoint_forces_core : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, τ ≤ τ₀ → ∀ b : ℕ, ∃ N : ℕ,
    ∀ {V : Type u} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (j : ℕ),
    N ≤ Fintype.card V → 19*4^j ≤ 10*Fintype.card V → 10*Fintype.card V ≤ 21*4^j →
    (1-8*τ) * (Fintype.card V : ℝ)^(3/2:ℝ) ≤ 2 * (J.edgeFinset.card : ℝ) →
    ∃ S : Set V, (∀ x : S, b ≤ (J.induce S).degree x) ∧
      ((completeBipartiteGraph (Fin 2) (Fin 2)) ⊑ J.induce S ∨ F ⊑ J.induce S) := by
  obtain ⟨δ,hδ,N,hN⟩ := midpoint_gap.{u}
  refine ⟨δ/8, by positivity, ?_⟩
  intro τ hτ b
  obtain ⟨M, hM⟩ := exists_nat_ge ((2*(b:ℝ)/δ)^2)
  refine ⟨max N M, ?_⟩
  intro V _ J _ j hNv hlo hhi hdens
  let m := (Fintype.card V : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hlarge : 2*(b:ℝ)/δ ≤ Real.sqrt m := Real.le_sqrt_of_sq_le
    (hM.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hNv)))
  have hcost : 2*(b:ℝ)*m ≤ δ*m^(3/2:ℝ) := by
    have hp : m^(3/2:ℝ) = m*Real.sqrt m := by
      rw [show (3/2:ℝ)=1+1/2 by norm_num, Real.rpow_one_add' hm (by norm_num), Real.sqrt_eq_rpow]
    rw [hp]
    calc _ ≤ (Real.sqrt m*δ)*m := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hlarge) hm
         _ = _ := by ring
  obtain ⟨S, hmin, he⟩ := exists_degree_core J b
  refine ⟨S, hmin, ?_⟩
  by_contra hnb
  obtain ⟨hc0,hf0⟩ := not_or.mp hnb
  let e : S ↪ V := Function.Embedding.subtype _
  let K := (J.induce S).map e
  have hK : (completeBipartiteGraph (Fin 2) (Fin 2)).Free K :=
    free_map_of_forall_exists_adj e (by
      rintro (x | y)
      · exact ⟨Sum.inr 0, by simp⟩
      · exact ⟨Sum.inl 0, by simp⟩) hc0
  have hF : F.Free K := free_map_of_forall_exists_adj e F_nbr hf0
  have hgap := hN K j ((le_max_left _ _).trans hNv) hlo hhi (fun {_ _} hne => pair_bound K hK hne) hF
  have hgap' : (K.edgeFinset.card:ℝ) < (1/2-δ)*m^(3/2:ℝ) := hgap
  have hedges : J.edgeFinset.card ≤ K.edgeFinset.card + b * Fintype.card V := by
    change J.edgeFinset.card ≤ ((J.induce S).map e).edgeFinset.card + _
    rw [card_edgeFinset_map]
    exact he.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
  have hle : (J.edgeFinset.card:ℝ) ≤ K.edgeFinset.card + b*m := by dsimp only [m]; exact_mod_cast hedges
  change (1-8*τ)*m^(3/2:ℝ) ≤ 2*(J.edgeFinset.card:ℝ) at hdens
  have hscale : 8*τ*(m^(3/2:ℝ)) ≤ δ*m^(3/2:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hτ]) (Real.rpow_nonneg hm _)
  linarith only [hscale, hgap', hle, hcost, hdens]

end Mid713
