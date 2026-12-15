import FormalConjecturesUtil
import Submission.CoreInduction

/-!
# Erdős Problem 548

*References:*
- [erdosproblems.com/548](https://www.erdosproblems.com/548)
- [BrDo96] Brandt, Stephan and Dobson, Edward, *The Erdős-Sós conjecture for graphs of girth {$5$}*.
  Discrete Math. (1996), 411-414.
- [Er78] Erdős, Paul, *Problems and results in combinatorial analysis and combinatorial number
  theory*. Proceedings of the Ninth Southeastern Conference on Combinatorics, Graph Theory, and
  Computing (Florida Atlantic Univ., Boca Raton, Fla., 1978) (1978), 29-40.
- [ErGa59] Erdős, P. and Gallai, T., *On maximal paths and circuits of graphs*. Acta Math. Acad.
  Sci. Hungar. (1959), 337-356 (unbound insert).
- [SaWo97] Saclé, Jean-François and Woźniak, Mariusz, *The Erdős-Sós conjecture for graphs without
  {$C_4$}*. J. Combin. Theory Ser. B (1997), 367-372.
- [WLL00] Wang, Min and Li, Guo-jun and Liu, Ai-de, *A result of Erdős-Sós conjecture*. Ars Combin.
  (2000), 123-127.
- [YiLi04] Yin, Jian-hua and Li, Jiong-sheng, *The Erdős-Sós conjecture for graphs whose complements
  contain no {$C_4$}*. Acta Math. Appl. Sin. Engl. Ser. (2004), 397-400.
-/

open SimpleGraph

namespace Erdos548

/--
Let $n\geq k+1$. Every graph on $n$ vertices with at least $\frac{k-1}{2}n+1$ edges contains every tree on $k+1$ vertices.
-/
theorem erdos_548 (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  apply isContained_of_minimalCounterexample_elim hk G H T
  intro m G' _ hG'
  have hcardV : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin (k + 1)
  suffices h_ind : ∀ (c : ℕ) (T' : SimpleGraph (Fin (k + 1))),
      T'.IsTree → (internalSet T').card = c → T'.IsContained G' from
    h_ind (internalSet T).card T hT rfl
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro T' hT' hc
    by_cases hle3 : c ≤ 3
    · exact isContained_of_internalSet_card_le_three hG' hT' hcardV (hc ▸ hle3)
    · have hcard3 : 3 ≤ (internalSet T').card := by omega
      obtain ⟨v₁, r₀, v₂, r₂, L₁, L₂, h₁, h₂, hv₁_ne_v₂, _hnot_adj, _hr₀_ne_v₂, _hr₂_ne_v₁,
        hdisj12, _hle⟩ := exists_two_coreLeaves hT' hcard3
      have hv₁_notMem : v₁ ∉ L₁ ∪ L₂ :=
        Finset.notMem_union.mpr ⟨h₁.v_notMem, Finset.disjoint_right.mp h₂.disjoint_internal h₁.v_mem⟩
      have hr₀_notMem : r₀ ∉ L₁ ∪ L₂ :=
        Finset.notMem_union.mpr ⟨h₁.r_notMem, Finset.disjoint_right.mp h₂.disjoint_internal h₁.r_mem⟩
      have hv₂_notMem : v₂ ∉ L₁ ∪ L₂ :=
        Finset.notMem_union.mpr ⟨Finset.disjoint_right.mp h₁.disjoint_internal h₂.v_mem, h₂.v_notMem⟩
      have hv₂_not_L₁ : v₂ ∉ L₁ := fun h => hv₂_notMem (Finset.mem_union_left L₂ h)
      have hmove_tree : (moveLeaves T' L₁ v₂ hv₂_not_L₁).IsTree :=
        isTree_moveLeaves hT' L₁ h₁.v_notMem hv₂_not_L₁ h₁.leaf_adj
      have hlt : (internalSet (moveLeaves T' L₁ v₂ hv₂_not_L₁)).card < c := by
        rw [← hc]
        exact internalSet_moveLeaves_card_lt L₁ h₁.nonempty h₁.r_notMem hv₂_not_L₁
          hv₁_ne_v₂.symm h₂.v_mem h₁.leaf_adj h₁.adj_iff
      have hmove : (moveLeaves T' L₁ v₂ hv₂_not_L₁).IsContained G' :=
        ih _ hlt (moveLeaves T' L₁ v₂ hv₂_not_L₁) hmove_tree rfl
      have hT₁₂ : (T'.induce {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}).IsTree :=
        isTree_induce_notMem_of_two_stars hT' L₁ L₂ hdisj12 hv₁_notMem hv₂_notMem
          h₁.leaf_adj h₂.leaf_adj
      have hv₁_core : ∀ w : Fin (k + 1), w ∉ L₁ ∪ L₂ → (T'.Adj v₁ w ↔ w = r₀) := by
        intro w hw
        exact ⟨fun hadj => h₁.other_adj w hadj (fun h => hw (Finset.mem_union_left _ h)),
          fun h => h ▸ h₁.adj⟩
      let E' : Finset {x : Fin (k + 1) | x ∉ L₁ ∪ L₂} := {⟨v₂, hv₂_notMem⟩}
      have hE_card : E'.card + L₁.card ≤ L₂.card + 1 := by
        rw [Finset.card_singleton]
        omega
      have hv₁_adj : ∀ w : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂},
          (T'.induce {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁_notMem⟩ w ↔
            w = ⟨r₀, hr₀_notMem⟩ := by
        intro w
        exact (hv₁_core w.1 w.2).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      apply isContained_of_parent_map_moveLeaves hG' hcardV L₁ L₂ hdisj12
        hv₁_notMem hv₂_notMem hv₁_ne_v₂ h₁.leaf_adj h₂.leaf_adj
        E' hE_card (treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩) _ hmove
      intro S φ hS_mem hcard_v₂ x hx_ne hx_E hadj_x hall
      have hv₂_x : v₂ ≠ x.val := fun h =>
        hx_E (Finset.mem_singleton.mpr (Subtype.ext h.symm))
      by_cases hx_depth :
          x = ⟨r₀, hr₀_notMem⟩ ∨ treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x = ⟨r₀, hr₀_notMem⟩
      · exact Or.inl (mem_shadow_of_treeParent_root_or_child hT₁₂ hS_mem φ hcard_v₂
          hv₁_ne_v₂.symm hv₂_x hv₁_adj hx_depth hall)
      · simp only [not_or] at hx_depth
        by_cases hx_d2_conn :
            v₂ ≠ (treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x).val ∧
            treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x ≠ ⟨v₁, hv₁_notMem⟩ ∧
            treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ (treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x) = ⟨r₀, hr₀_notMem⟩ ∧
            (∀ w : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂},
              treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ w = ⟨r₀, hr₀_notMem⟩ →
              w = ⟨v₁, hv₁_notMem⟩ ∨ w = treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x) ∧
            (∀ z : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂},
              treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ z = treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x → z = x)
        · exact Or.inl (mem_shadow_of_depth_two_bare_connector hT₁₂ hS_mem φ hcard_v₂
            hv₁_ne_v₂.symm _hr₀_ne_v₂.symm hx_d2_conn.1 hv₂_x hx_ne hx_depth.1 hx_depth.2
            hx_d2_conn.2.1 hv₁_adj hx_d2_conn.2.2.1 hx_d2_conn.2.2.2.1 hx_d2_conn.2.2.2.2 hall)
        · by_cases hx_d2_leaf :
              treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ (treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x) = ⟨r₀, hr₀_notMem⟩ ∧
              (∀ y : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}, treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ y ≠ x) ∧
              (∀ q : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}, q ≠ ⟨v₁, hv₁_notMem⟩ →
                treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ q = ⟨r₀, hr₀_notMem⟩ →
                G'.Adj (φ ⟨v₁, hv₁_notMem⟩) (φ q))
          · exact Or.inl (mem_shadow_of_depth_two_leaf_of_root_children hT₁₂ hS_mem φ hcard_v₂
              hv₁_ne_v₂.symm _hr₀_ne_v₂.symm hv₂_x hx_ne hx_depth.1 hx_depth.2 hv₁_adj
              hx_d2_leaf.1 hx_d2_leaf.2.1 hadj_x hx_d2_leaf.2.2)
          · by_cases hx_any_swap :
                G'.Adj (φ ⟨r₀, hr₀_notMem⟩) (φ x) ∧
                G'.Adj (φ ⟨v₁, hv₁_notMem⟩) (φ (treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x))
            · exact Or.inl (mem_shadow_of_treeParent_any_depth hT₁₂ hS_mem φ hcard_v₂
                hv₁_ne_v₂.symm hv₂_x hx_depth.1 hv₁_adj hx_any_swap.1 hall hx_any_swap.2)
            · by_cases hx_3cycle :
                  treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ (treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x) = ⟨r₀, hr₀_notMem⟩ ∧
                  (∀ q : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}, q ≠ ⟨v₁, hv₁_notMem⟩ →
                    treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ q = ⟨r₀, hr₀_notMem⟩ →
                    G'.Adj (φ ⟨v₁, hv₁_notMem⟩) (φ q)) ∧
                  (∀ y : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂},
                    treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ y = x →
                    G'.Adj (φ ⟨r₀, hr₀_notMem⟩) (φ y))
              · exact Or.inl (mem_shadow_of_threeCycle_depth_two hT₁₂ hS_mem φ hcard_v₂
                  hv₁_ne_v₂.symm _hr₀_ne_v₂.symm hv₂_x hx_ne hx_depth.1 hx_depth.2 hv₁_adj
                  hx_3cycle.1 hadj_x hx_3cycle.2.1 hx_3cycle.2.2)
              · by_cases hx_dswap :
                    v₂ ≠ (treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x).val ∧
                    treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x ≠ ⟨v₁, hv₁_notMem⟩ ∧
                    treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ (treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x) = ⟨r₀, hr₀_notMem⟩ ∧
                    (∀ w : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}, w ≠ ⟨v₁, hv₁_notMem⟩ →
                      w ≠ treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x →
                      treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ w = ⟨r₀, hr₀_notMem⟩ →
                      G'.Adj (φ (treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x)) (φ w)) ∧
                    (∀ z : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}, z ≠ x →
                      treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ z = treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ x →
                      G'.Adj (φ ⟨r₀, hr₀_notMem⟩) (φ z))
                · exact Or.inl (mem_shadow_of_doubleSwap_depth_two hT₁₂ hS_mem φ hcard_v₂
                    hv₁_ne_v₂.symm _hr₀_ne_v₂.symm hx_dswap.1 hv₂_x hx_ne hx_depth.1 hx_depth.2
                    hx_dswap.2.1 hv₁_adj hx_dswap.2.2.1 hall hx_dswap.2.2.2.1 hx_dswap.2.2.2.2)
                · by_cases hx_bare_limb :
                      ∃ (d : ℕ) (p : Fin (d + 1) ↪ {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}),
                        p 0 = ⟨v₁, hv₁_notMem⟩ ∧
                        p (Fin.last d) = x ∧
                        (⟨v₂, hv₂_notMem⟩ : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}) ∉ Finset.univ.image p ∧
                        (∀ (i : Fin (d + 1)), i ≠ Fin.last d → ∀ w : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂},
                          (T'.induce {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}).Adj (p i) w → w ∈ Finset.univ.image p) ∧
                        (∀ i j : Fin (d + 1),
                          (T'.induce {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}).Adj (p i) (p j) →
                          (T'.induce {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}).Adj (p i.rev) (p j.rev)) ∧
                        treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ (p (Fin.last d)) ∈ Finset.univ.image p
                  · rcases hx_bare_limb with ⟨d, p, hp₀, hp_last, hv₂_p, h_int, h_rev, hpar_mem⟩
                    rw [← hp_last] at hall ⊢
                    exact Or.inl (mem_shadow_of_treeParent_reverseBareLimb hT₁₂ hS_mem φ hcard_v₂
                      ⟨r₀, hr₀_notMem⟩ p hp₀ hv₂_p h_int h_rev hpar_mem hall)
                  · by_cases hx_swap_stems :
                        ∃ (d : ℕ) (p q : Fin (d + 1) ↪ {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}),
                          Disjoint (Finset.univ.image p) (Finset.univ.image q) ∧
                          p 0 = ⟨v₁, hv₁_notMem⟩ ∧
                          q 0 = x ∧
                          (⟨v₂, hv₂_notMem⟩ : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}) ∉ Finset.univ.image p ∧
                          (⟨v₂, hv₂_notMem⟩ : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}) ∉ Finset.univ.image q ∧
                          (∀ i j : Fin (d + 1),
                            (T'.induce {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}).Adj (p i) (p j) ↔
                              (T'.induce {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}).Adj (q i) (q j)) ∧
                          (∀ (i : Fin (d + 1)) (y : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}),
                            y ∉ Finset.univ.image p →
                            (T'.induce {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}).Adj (p i) y →
                            (T'.induce {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}).Adj (q i) y ∧
                              y ∉ Finset.univ.image q) ∧
                          (∀ (i : Fin (d + 1)) (y : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}),
                            y ∉ Finset.univ.image q →
                            (T'.induce {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}).Adj (q i) y →
                            ((T'.induce {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}).Adj (p i) y ∨
                              G'.Adj (φ (p i)) (φ y)) ∧ y ∉ Finset.univ.image p)
                    · rcases hx_swap_stems with ⟨d, p, q, hdisj_pq, hp₀, hq₀, hv₂_p, hv₂_q, h_iso, hp_ext, hq_ext⟩
                      rw [← hq₀]
                      exact Or.inl (mem_shadow_of_swapBareStems hS_mem φ hcard_v₂ p q
                        hp₀ hdisj_pq hv₂_p hv₂_q h_iso hp_ext hq_ext)
                    · by_cases hx_ext :
                          ∃ φ' : Copy (T'.induce {x : Fin (k + 1) | x ∉ L₁ ∪ L₂}) G',
                            L₁.card + L₂.card ≤
                              (G'.neighborFinset (φ' ⟨v₁, hv₁_notMem⟩) \ Finset.univ.image φ').card ∧
                            L₂.card ≤
                              (G'.neighborFinset (φ' ⟨v₂, hv₂_notMem⟩) \ Finset.univ.image φ').card
                      · rcases hx_ext with ⟨φ', hcard₁', hcard₂'⟩
                        exact Or.inr (isContained_of_target_hit L₁ L₂ hv₁_notMem hv₂_notMem
                          h₁.leaf_adj h₂.leaf_adj φ' hcard₁' hcard₂')
                      · let E₂ : Finset {x : Fin (k + 1) | x ∉ L₁ ∪ L₂} :=
                          {⟨r₀, hr₀_notMem⟩, ⟨v₂, hv₂_notMem⟩}
                        by_cases h_uncond_d2 :
                            L₁.card < L₂.card ∧
                            ∃ z₀ : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂},
                              z₀ ≠ ⟨r₀, hr₀_notMem⟩ ∧
                              treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ z₀ ≠ ⟨r₀, hr₀_notMem⟩ ∧
                              treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ (treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ z₀) =
                                ⟨r₀, hr₀_notMem⟩ ∧
                              (∀ y : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂},
                                treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ y ≠ z₀) ∧
                              (∀ u : {x : Fin (k + 1) | x ∉ L₁ ∪ L₂},
                                u ≠ ⟨v₁, hv₁_notMem⟩ → u ∉ E₂ →
                                u.val ≠ v₂ ∧
                                (treeParent hT₁₂ ⟨r₀, hr₀_notMem⟩ u = ⟨r₀, hr₀_notMem⟩ ∨ u = z₀))
                        · rcases h_uncond_d2 with ⟨_, z₀, hz₀_r₀, hz₀_p, hz₀_depth, hz₀_leaf, hE₂_cov⟩
                          have hE₂_card : E₂.card + L₁.card ≤ L₂.card + 1 := by
                            have hle2 : E₂.card ≤ 2 := Finset.card_le_two
                            omega
                          exact Or.inr (isContained_of_depth_two_leaf_unconditional hG' hcardV L₁ L₂ hdisj12
                            hv₁_notMem hr₀_notMem hv₂_notMem hv₁_ne_v₂ _hr₀_ne_v₂.symm h₁.leaf_adj h₂.leaf_adj
                            hT₁₂ hv₁_core z₀ hz₀_r₀ hz₀_p hz₀_depth hz₀_leaf
                            E₂ (Finset.mem_insert_self _ _) hE₂_card hE₂_cov hmove)
                        · by_cases h_sidorenko :
                              ∃ (u₀ : Fin (k + 1)) (L : Finset (Fin (k + 1))),
                                u₀ ∉ L ∧ (∀ l ∈ L, ∀ w : Fin (k + 1), T'.Adj l w ↔ w = u₀) ∧
                                k ≤ 2 * L.card + 1
                          · rcases h_sidorenko with ⟨u₀, L, hu₀_L, hL_adj, hL_card⟩
                            exact Or.inr (isContained_of_star_card_le hG' hT' hcardV L hu₀_L hL_adj hL_card)
                          · by_cases h_dbroom :
                                ∃ (d : ℕ) (L₁' L₂' : Finset (Fin (k + 1))) (p : Fin (d + 1) ↪ Fin (k + 1)),
                                  Disjoint L₁' L₂' ∧
                                  (∀ a : Fin (d + 1), p a ∉ L₁' ∪ L₂') ∧
                                  (∀ l ∈ L₁', ∀ w : Fin (k + 1), T'.Adj l w ↔ w = p 0) ∧
                                  (∀ l ∈ L₂', ∀ w : Fin (k + 1), T'.Adj l w ↔ w = p (Fin.last d)) ∧
                                  (∀ a b : Fin (d + 1),
                                    T'.Adj (p a) (p b) ↔ (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)) ∧
                                  (∀ u : Fin (k + 1), u ∉ L₁' ∪ L₂' → u ∈ Finset.univ.image p)
                            · rcases h_dbroom with ⟨d, L₁', L₂', p, hdisj', hp_notMem', hL₁', hL₂', hpath', hcov'⟩
                              exact Or.inr (isContained_of_double_broom hG' hT' hcardV L₁' L₂' hdisj' p
                                hp_notMem' hL₁' hL₂' hpath' hcov')
                            · by_cases h_branch_nb :
                                  ∃ w : Fin m,
                                    Fintype.card (Fin (k + 1)) ≤ G'.degree w + 1 ∧
                                    (T'.induce {u : Fin (k + 1) | u ≠ v₁ ∧ u ∉ L₁}).IsContained
                                      (G'.induce (G'.neighborSet w))
                              · rcases h_branch_nb with ⟨w, hdeg_w, hcont_w⟩
                                exact Or.inr (isContained_of_branch_neighborSet L₁ h₁.v_notMem
                                  (T'.ne_of_adj h₁.adj).symm h₁.r_notMem h₁.leaf_adj h₁.adj_iff hdeg_w hcont_w)
                              · by_cases h_root_cswap :
                                    ∃ (φ_sub : Copy (T'.induce {u : Fin (k + 1) | u ≠ v₁ ∧ u ∉ L₁}) G')
                                      (w₁ : Fin m),
                                      w₁ ∉ Finset.univ.image φ_sub ∧
                                      G'.Adj (φ_sub ⟨r₀, ⟨(T'.ne_of_adj h₁.adj).symm, h₁.r_notMem⟩⟩) w₁ ∧
                                      (∀ u : {u : Fin (k + 1) | u ≠ v₁ ∧ u ∉ L₁},
                                        T'.Adj r₀ u.val → G'.Adj w₁ (φ_sub u)) ∧
                                      L₁.card + 1 ≤
                                        (G'.neighborFinset (φ_sub ⟨r₀, ⟨(T'.ne_of_adj h₁.adj).symm, h₁.r_notMem⟩⟩) \
                                          Finset.univ.image φ_sub).card
                                · rcases h_root_cswap with ⟨φ_sub, w₁, hw₁_not, hr₀_w₁, hr₀_nb, hcard_r₀⟩
                                  exact Or.inr (isContained_of_multi_root_cross_swap L₁ h₁.v_notMem
                                    (T'.ne_of_adj h₁.adj).symm h₁.r_notMem h₁.leaf_adj h₁.adj_iff
                                    φ_sub hw₁_not hr₀_w₁ hr₀_nb hcard_r₀)
                                · by_cases h_univ_cswap :
                                      ∃ (φ_sub : Copy (T'.induce {u : Fin (k + 1) | u ≠ v₁ ∧ u ∉ L₁}) G')
                                        (w₁ w₂ : Fin m) (u₀ : {u : Fin (k + 1) | u ≠ v₁ ∧ u ∉ L₁}),
                                        w₁ ≠ w₂ ∧
                                        w₁ ∉ Finset.univ.image φ_sub ∧
                                        w₂ ∉ Finset.univ.image φ_sub ∧
                                        G'.Adj (φ_sub ⟨r₀, ⟨(T'.ne_of_adj h₁.adj).symm, h₁.r_notMem⟩⟩) w₂ ∧
                                        u₀.val ≠ r₀ ∧
                                        G'.Adj w₂ (φ_sub u₀) ∧
                                        ¬ G'.Adj w₂ w₁ ∧
                                        (∀ u : {u : Fin (k + 1) | u ≠ v₁ ∧ u ∉ L₁},
                                          T'.Adj u₀.val u.val → G'.Adj w₁ (φ_sub u)) ∧
                                        L₁.card ≤ (G'.neighborFinset w₂ \ Finset.univ.image φ_sub).card + 1
                                  · rcases h_univ_cswap with
                                      ⟨φ_sub, w₁, w₂, u₀, hw_ne, hw₁_not, hw₂_not, hr₀_w₂, hu₀_r₀,
                                        hu₀_w₂, hw₂_w₁, hu₀_w₁, hcard_ext⟩
                                    exact Or.inr (isContained_of_multi_universal_cross_swap L₁ h₁.v_notMem
                                      (T'.ne_of_adj h₁.adj).symm h₁.r_notMem h₁.leaf_adj h₁.adj_iff
                                      φ_sub hw_ne hw₁_not hw₂_not hr₀_w₂ u₀ hu₀_r₀ hu₀_w₂ hw₂_w₁ hu₀_w₁ hcard_ext)
                                  · by_cases h_deg_ext :
                                        ∃ φ₀ : Copy (T'.induce {u : Fin (k + 1) | u ∉ L₁}) G',
                                          k ≤ G'.degree (φ₀ ⟨v₁, h₁.v_notMem⟩)
                                    · rcases h_deg_ext with ⟨φ₀, hdeg₀⟩
                                      exact Or.inr (isContained_of_star_extension_of_degree_ge hcardV
                                        L₁ h₁.v_notMem h₁.leaf_adj φ₀ hdeg₀)
                                    · sorry

end Erdos548

theorem Erdos548.erdos_548.disproof : ¬ (type_of% @Erdos548.erdos_548) := sorry
