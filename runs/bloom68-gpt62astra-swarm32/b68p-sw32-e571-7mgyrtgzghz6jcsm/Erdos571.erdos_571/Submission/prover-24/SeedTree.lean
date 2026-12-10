import FormalConjecturesUtil

/-! # Linear upper bounds from a forest parent order -/

open SimpleGraph Finset Filter Asymptotics

namespace Erdos571

/-- Orienting a forest away from any choice of component roots gives each
vertex at most one smaller neighbor (and no edges within a level). -/
structure ParentOrder {V : Type*} (H : SimpleGraph V) where
  level : V → ℕ
  ne_level : ∀ ⦃x y⦄, H.Adj x y → level x ≠ level y
  parent_unique : ∀ ⦃v x y⦄, H.Adj v x → H.Adj v y → level x < level v →
    level y < level v → x = y

/-- Greedy embedding in decreasing order of the level removed at induction. -/
theorem ParentOrder.contained {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    {H : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (o : ParentOrder H) (d : ∀ w, Fintype.card V ≤ G.degree w) : H ⊑ G := by
  classical
  have emb (s : Finset V) : ∃ f : V → W, Set.InjOn f s ∧
      ∀ x ∈ s, ∀ y ∈ s, H.Adj x y → G.Adj (f x) (f y) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases he : s.Nonempty
      · obtain ⟨v, hv, hmax⟩ := s.exists_max_image o.level he
        let t := s.erase v
        have ht : t ⊂ s := erase_ssubset hv
        obtain ⟨f, hfi, hf⟩ := ih t ht
        have small {x} (hx : x ∈ t) (h : H.Adj v x) : o.level x < o.level v :=
          lt_of_le_of_ne (hmax _ (ht.subset hx)) (o.ne_level h.symm)
        obtain ⟨a, ha⟩ : ∃ a : W, ∀ x ∈ t, H.Adj v x → f x = a := by
          by_cases h : ∃ x ∈ t, H.Adj v x
          · obtain ⟨y, hy, hvy⟩ := h
            exact ⟨f y, fun x hx hvx ↦ congrArg f (o.parent_unique hvx hvy
              (small hx hvx) (small hy hvy))⟩
          · exact ⟨Classical.choice inferInstance, fun x hx hvx ↦ (h ⟨x,hx,hvx⟩).elim⟩
        have hc : (t.image f).card < (G.neighborFinset a).card :=
          card_image_le.trans_lt ((card_lt_card ht).trans_le ((card_le_univ s).trans (d a)))
        obtain ⟨w, hwmem, hwnot⟩ := exists_mem_notMem_of_card_lt_card hc
        have hw := G.mem_neighborFinset _ _ |>.mp hwmem
        have hnew {x} (hx : x ∈ t) : f x ≠ w := fun eq ↦ hwnot (eq ▸ mem_image_of_mem f hx)
        let g := Function.update f v w
        have gsame {x} (hx : x ≠ v) : g x = f x := Function.update_of_ne hx ..
        have gnew : g v = w := Function.update_self ..
        have intt {x} (hx : x ∈ s) (hx' : x ≠ v) : x ∈ t := mem_erase.mpr ⟨hx',hx⟩
        refine ⟨g, ?_, ?_⟩
        · intro x hx y hy hxy
          by_cases ex : x = v <;> by_cases ey : y = v
          · exact ex.trans ey.symm
          · subst x; rw [gnew, gsame ey] at hxy
            exact (hnew (intt hy ey) hxy.symm).elim
          · subst y; rw [gnew, gsame ex] at hxy
            exact (hnew (intt hx ex) hxy).elim
          · exact hfi (intt hx ex) (intt hy ey) ((gsame ex).symm.trans (hxy.trans (gsame ey)))
        · intro x hx y hy hxy
          by_cases ex : x = v
          · subst x
            have ey := hxy.ne.symm
            rw [gnew, gsame ey, ha _ (intt hy ey) hxy]; exact hw.symm
          by_cases ey : y = v
          · subst y
            rw [gnew, gsame ex, ha _ (intt hx ex) hxy.symm]; exact hw
          rw [gsame ex, gsame ey]; exact hf _ (intt hx ex) _ (intt hy ey) hxy
      · simpa [not_nonempty_iff_eq_empty.mp he] using
          (show Nonempty (V → W) from inferInstance)
  obtain ⟨f, hf, he⟩ := emb univ
  exact ⟨⟨⟨f, fun {x y} h ↦ he x (mem_univ x) y (mem_univ y) h⟩,
    fun {x y} h ↦ hf (mem_univ x) (mem_univ y) h⟩⟩

/-- Linear extremal-number upper bound for any graph admitting a parent order. -/
theorem ParentOrder.extremalNumber_le {V : Type*} [Fintype V] {H : SimpleGraph V}
    (o : ParentOrder H) (n : ℕ) : extremalNumber n H ≤ Fintype.card V * n := by
  classical
  induction n with
  | zero =>
    conv_lhs => rw [← Fintype.card_fin 0]
    apply (extremalNumber_le_iff _ _).mpr
    intro G _ _
    simpa using G.card_edgeFinset_le_card_choose_two
  | succ n ih =>
    conv_lhs => rw [← Fintype.card_fin (n+1)]
    apply (extremalNumber_le_iff _ _).mpr
    intro G _ hg
    have hd : ∃ x, G.degree x < Fintype.card V := by
      by_contra! h; exact hg (o.contained h)
    obtain ⟨x, hx⟩ := hd
    have hdel := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hg x
    rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.add_sub_cancel] at hdel
    rw [Nat.mul_succ]; omega

theorem ParentOrder.isBigO {V : Type*} [Fintype V] {H : SimpleGraph V} (o : ParentOrder H) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop] (fun n ↦ (n : ℝ)) := by
  apply isBigO_iff.mpr
  exact ⟨Fintype.card V, .of_forall fun n ↦ by
    simp only [Real.norm_natCast]; exact_mod_cast o.extremalNumber_le n⟩

end Erdos571
