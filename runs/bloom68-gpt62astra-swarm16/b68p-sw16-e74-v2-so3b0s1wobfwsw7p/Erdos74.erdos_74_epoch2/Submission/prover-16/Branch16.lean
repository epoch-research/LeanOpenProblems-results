import FormalConjecturesUtil
/-! # Bounded branching witnesses for local bipartization. -/

namespace E74.Branch16

open SimpleGraph

variable {V : Type*}

/-- Size of the vertex set of a branching-tree obstruction. -/
def bound (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k+1 => L + (L+1).choose 2 * bound L k

/-- A cut of a prescribed local vertex set, with errors confined to `E`. -/
private def Cut (G : SimpleGraph V) (W : Finset V) (E : Set (Sym2 V)) : Prop :=
  ∃ c : V → Bool, ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → s(x,y) ∉ E → c x ≠ c y

private theorem failedWitness (G : SimpleGraph V) (L k : ℕ) (F : Set (Sym2 V))
    (bad : ∀ T : Finset (Sym2 V), T.card ≤ k →
      ∃ W : Finset V, W.card ≤ L ∧ ¬ Cut G W (F ∪ T)) :
    ∃ U : Finset V, U.card ≤ bound L k ∧ ∀ S : Finset (Sym2 V), S.card ≤ k →
      ¬ Cut G U (F ∪ S) := by
  classical
  induction k generalizing F with
  | zero =>
    obtain ⟨W, hW, hbad⟩ := bad ∅ (by simp)
    refine ⟨W, hW, ?_⟩
    intro S hS
    simpa only [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)] using hbad
  | succ k ih =>
    obtain ⟨W, hW, hbad⟩ := bad ∅ (by simp)
    have hfail : ¬ Cut G W F := by simpa using hbad
    have hb (e : Sym2 V) : ∀ T : Finset (Sym2 V), T.card ≤ k →
        ∃ W : Finset V, W.card ≤ L ∧ ¬ Cut G W (insert e F ∪ T) := by
      intro T hT
      obtain ⟨Y, hY, hfailY⟩ := bad (insert e T) ((Finset.card_insert_le _ _).trans (by omega))
      have heq : (insert e F ∪ (T : Set (Sym2 V))) = F ∪ (↑(insert e T) : Set (Sym2 V)) := by
        ext a
        simp [or_left_comm, or_comm]
      exact ⟨Y, hY, heq ▸ hfailY⟩
    choose A hA hA' using fun e => ih (insert e F) (hb e)
    let U := W ∪ W.sym2.biUnion A
    refine ⟨U, ?_, ?_⟩
    · have hbound := Finset.card_biUnion_le_card_mul W.sym2 A (bound L k) (fun e _ => hA e)
      have hnum : W.sym2.card ≤ (L+1).choose 2 := by
        rw [Finset.card_sym2]
        exact Nat.choose_le_choose _ (by omega)
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add hW (hbound.trans (Nat.mul_le_mul_right _ hnum)))
    · intro S hS
      rintro ⟨c, hc⟩
      have hacts : ∃ e ∈ W.sym2, e ∈ S := by
        by_contra! h
        apply hfail
        refine ⟨c, fun x hx y hy hxy hnF => ?_⟩
        exact hc _ (Finset.mem_union_left _ hx) _ (Finset.mem_union_left _ hy) hxy
          (fun hFS => hFS.elim hnF (h s(x,y) (Finset.mk_mem_sym2_iff.2 ⟨hx,hy⟩)))
      obtain ⟨e, heW, heS⟩ := hacts
      apply hA' e (S.erase e) (by rw [Finset.card_erase_of_mem heS]; omega)
      have hsub {a : V} (ha : a ∈ A e) : a ∈ U :=
        Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e,heW,ha⟩)
      refine ⟨c, fun x hx y hy hxy hn => hc x (hsub hx) y (hsub hy) hxy ?_⟩
      rintro (hf | hs)
      · exact hn (Or.inl (Set.mem_insert_of_mem _ hf))
      · by_cases h : s(x,y) = e
        · exact hn (Or.inl (h ▸ Set.mem_insert _ _))
        · exact hn (Or.inr (Finset.mem_erase.2 ⟨h,hs⟩))

theorem localBipartize (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ W : Finset V, W.card ≤ bound L k →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧
        ∃ c : V → Bool, ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y → s(x,y) ∉ E → c x ≠ c y) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ∀ W : Finset V, W.card ≤ L →
        ∃ c : V → Bool, ∀ ⦃x y : V⦄, x ∈ W → y ∈ W →
          (G.deleteEdges (E : Set _)).Adj x y → c x ≠ c y := by
  classical
  by_contra! hbad
  have hb : ∀ T : Finset (Sym2 V), T.card ≤ k →
      ∃ W : Finset V, W.card ≤ L ∧ ¬ Cut G W (∅ ∪ T) := by
    intro T hT
    obtain ⟨W, hW, hfail⟩ := hbad T hT
    refine ⟨W, hW, ?_⟩
    rintro ⟨c,hc⟩
    obtain ⟨x,y,hx,hy,hxy,heq⟩ := hfail c
    obtain ⟨hh,hn⟩ := SimpleGraph.deleteEdges_adj.1 hxy
    exact hc _ hx _ hy hh (by simpa using hn) heq
  obtain ⟨U,hU,hfail⟩ := failedWitness G L k ∅ hb
  obtain ⟨E,hE,c,hc⟩ := h U hU
  exact hfail E hE ⟨c, fun _ hx _ hy hxy hn => hc hx hy hxy (fun he => hn (Or.inr he))⟩

end E74.Branch16
