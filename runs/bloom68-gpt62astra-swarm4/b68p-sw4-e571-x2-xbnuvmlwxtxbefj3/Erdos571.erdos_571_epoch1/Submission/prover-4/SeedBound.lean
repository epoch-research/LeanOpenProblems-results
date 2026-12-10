import FormalConjecturesUtil

/-!
# A linear extremal bound for the subdivided-star seed

Deleting leaves embeds a finite tree into any nonempty graph of sufficiently large minimum
degree. Thus every nonempty forest-free host has a vertex of degree at most `|H| - 2`.
Deleting such vertices gives the upper bound. The spider is a tree: every vertex reaches
the root, and the `2 * t` nonroot vertices account for all its edges, one edge to each parent.
-/

open SimpleGraph Finset

namespace Erdos571

/-- A nonempty graph of minimum degree at least `|T| - 1` contains the finite tree `T`. -/
theorem tree_isContained_of_degree {W V : Type*} [Fintype W] [Fintype V] [Nonempty V]
    {T : SimpleGraph W} (hT : T.IsTree) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, Fintype.card W - 1 ≤ G.degree v) : T ⊑ G := by
  classical
  generalize hm : Fintype.card W = m at *
  induction m using Nat.strong_induction_on generalizing W with
  | h m ih =>
    rcases subsingleton_or_nontrivial W with hsub | hnon
    · exact ⟨⟨⟨fun _ ↦ Classical.arbitrary V, fun {a b} h ↦ (h.ne (Subsingleton.elim a b)).elim⟩,
        fun a b _ ↦ Subsingleton.elim a b⟩⟩
    obtain ⟨z, hz⟩ := hT.exists_vert_degree_one_of_nontrivial
    let S := ({z}ᶜ : Set W)
    have hS : (T.induce S).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hz, hT.isAcyclic.induce S⟩
    have hc : Fintype.card S = m - 1 := by
      dsimp only [S]
      rw [Fintype.card_compl_set, @Fintype.card_unique ({z} : Set W), hm]
    have hmpos : 0 < m := hm ▸ Fintype.card_pos
    obtain ⟨c⟩ := ih (Fintype.card S) (by omega) hS rfl (fun v ↦ by have := hd v; omega)
    obtain ⟨p, hp, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
    let a : S := ⟨p, hp.ne.symm⟩
    let used := univ.map c.toEmbedding
    have cmem (x : S) : c x ∈ used := mem_map.mpr ⟨x, mem_univ _, rfl⟩
    -- The image of the parent is used, but is not its own neighbor.
    have hsize : #(used.erase (c a)) < #(G.neighborFinset (c a)) := by
      have ha : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨a⟩
      rw [card_erase_of_mem (cmem a), card_neighborFinset_eq_degree]
      simp only [used, card_map, card_univ]
      have := hd (c a)
      omega
    obtain ⟨q, hq, hn⟩ := exists_mem_notMem_of_card_lt_card hsize
    have hadj := (G.mem_neighborFinset _ _).mp hq
    have hnew : q ∉ Set.range c.toEmbedding := by
      rintro ⟨x, rfl⟩
      exact hn (mem_erase.mpr ⟨hadj.ne.symm, cmem x⟩)
    let f := (Equiv.optionSubtypeNe z).symm.toEmbedding.trans (c.toEmbedding.optionElim q hnew)
    have fz : f z = q := by
      change c.toEmbedding.optionElim q hnew ((Equiv.optionSubtypeNe z).symm z) = q
      rw [Equiv.optionSubtypeNe_symm_self]; rfl
    have fn {x : W} (hx : x ≠ z) : f x = c ⟨x, hx⟩ := by
      change c.toEmbedding.optionElim q hnew ((Equiv.optionSubtypeNe z).symm x) = _
      rw [Equiv.optionSubtypeNe_symm_of_ne hx]; rfl
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro x y hxy
    by_cases hx : x = z
    · subst x
      have : (⟨y, hxy.ne.symm⟩ : S) = a := Subtype.ext (hu y hxy)
      simpa only [fz, fn hxy.ne.symm, this] using! hadj.symm
    by_cases hy : y = z
    · subst y
      have : (⟨x, hx⟩ : S) = a := Subtype.ext (hu x hxy.symm)
      simpa only [fz, fn hx, this] using! hadj
    rw [fn hx, fn hy]
    exact c.toHom.map_adj (show (T.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)

/-- Removing a vertex of degree at most `|H| - 2` and inducting gives a linear bound
for every finite forest, whether or not it is connected. -/
theorem forest_extremalNumber_le {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsAcyclic) (n : ℕ) : extremalNumber n H ≤ (Fintype.card W - 2) * n := by
  classical
  induction n with
  | zero =>
    rw [← Fintype.card_fin 0, extremalNumber_le_iff]
    intro G _ _
    simpa using G.card_edgeFinset_le_card_choose_two
  | succ n ih =>
    conv_lhs => rw [← Fintype.card_fin (n+1)]
    rw [extremalNumber_le_iff]
    intro G _ hG
    obtain ⟨v, hv⟩ : ∃ v, G.degree v ≤ Fintype.card W - 2 := by
      by_contra! hn
      apply hG
      rcases isEmpty_or_nonempty W with hW | hW
      · exact IsContained.of_isEmpty
      obtain ⟨T, hHT, _, hT⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top hH
      exact (IsContained.of_le hHT).trans (tree_isContained_of_degree hT G fun v ↦ by
        have := hn v; omega)
    have hdel := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hG v
    simp only [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel] at hdel
    rw [Nat.mul_succ]
    omega

/-- Real-valued linear bound for an arbitrary finite forest. -/
theorem forest_linear {W : Type*} [Fintype W] {H : SimpleGraph W} (hH : H.IsAcyclic) :
    ∃ C : ℝ, ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) := by
  refine ⟨((Fintype.card W - 2 : ℕ) : ℝ), fun n ↦ ?_⟩
  exact_mod_cast forest_extremalNumber_le hH n

/-- The root is `inl 0`, and arm `i` is the path through `inr (i,0)` to `inr (i,1)`. -/
def spiderGraph (t : ℕ) : SimpleGraph (Fin 1 ⊕ Fin t × Fin 2) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr (_, b) => b = 0
    | .inr (_, a), .inl _ => a = 0
    | .inr (i, a), .inr (j, b) => i = j ∧ a ≠ b
  symm := ⟨by rintro (_|⟨i,a⟩) (_|⟨j,b⟩) <;> simp [eq_comm]⟩
  loopless := ⟨by rintro (_|⟨i,a⟩) <;> simp⟩

instance (t : ℕ) : DecidableRel (spiderGraph t).Adj := by
  rintro (_ | ⟨i,a⟩) (_ | ⟨j,b⟩) <;> dsimp only [spiderGraph] <;> infer_instance

/-- The spider is connected and acyclic, including the one-vertex spider when `t = 0`. -/
theorem spiderGraph_isTree (t : ℕ) : (spiderGraph t).IsTree := by
  classical
  let root : Fin 1 ⊕ Fin t × Fin 2 := .inl 0
  let mid (i : Fin t) : Fin 1 ⊕ Fin t × Fin 2 := .inr (i, 0)
  have conn : (spiderGraph t).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨root, ?_⟩
    rintro (x | ⟨i,j⟩)
    · have hx : x = 0 := Subsingleton.elim _ _
      subst x; exact Reachable.rfl
    · have h : (spiderGraph t).Adj root (mid i) := rfl
      by_cases hj : j = 0
      · subst j; exact h.reachable
      · exact h.reachable.trans (show (spiderGraph t).Adj (mid i) (.inr (i,j)) from
          ⟨rfl, Ne.symm hj⟩).reachable
  apply isTree_iff_connected_and_card.mpr
  refine ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  let edge (x : Fin t × Fin 2) : Sym2 (Fin 1 ⊕ Fin t × Fin 2) :=
    s(if x.2 = 0 then root else mid x.1, .inr x)
  have hs : (spiderGraph t).edgeFinset ⊆ univ.image edge := by
    rintro ⟨x,y⟩ hxy
    have h : (spiderGraph t).Adj x y := mem_edgeFinset.mp hxy
    rw [mem_image]
    rcases x with x | ⟨i,a⟩ <;> rcases y with y | ⟨j,b⟩
    · exact h.elim
    · change b = 0 at h; subst b
      exact ⟨(j,0), mem_univ _, by simp [edge, root, Subsingleton.elim x 0]⟩
    · change a = 0 at h; subst a
      exact ⟨(i,0), mem_univ _, by simp [edge, root, Subsingleton.elim y 0, Sym2.eq_swap]⟩
    · obtain ⟨rfl, hab⟩ := h
      by_cases ha : a = 0
      · subst a
        exact ⟨(i,b), mem_univ _, by simp [edge, mid, hab.symm]⟩
      · have hb : b = 0 := by omega
        subst b
        exact ⟨(i,a), mem_univ _, by simp [edge, mid, ha, Sym2.eq_swap]⟩
  have hc := (card_le_card hs).trans card_image_le
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at hc
  simpa only [Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Nat.add_comm 1] using Nat.add_le_add_right hc 1

/-- A pointwise natural-number bound with an explicit constant. -/
theorem spiderGraph_extremalNumber_le (t n : ℕ) :
    extremalNumber n (spiderGraph t) ≤ (2 * t - 1) * n := by
  have hc : Fintype.card (Fin 1 ⊕ Fin t × Fin 2) - 2 = 2 * t - 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  simpa only [hc] using forest_extremalNumber_le (spiderGraph_isTree t).isAcyclic n

/-- Linear extremal upper bound for every number of arms, in particular for `1 ≤ t`. -/
theorem spiderGraph_linear (t : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, (extremalNumber n (spiderGraph t) : ℝ) ≤ C * (n : ℝ) :=
  forest_linear (spiderGraph_isTree t).isAcyclic

end Erdos571
