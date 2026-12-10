import Submission.Paths.Basic

/-! # Nested turns from permutations with at most one local descent -/

open SimpleGraph Finset

namespace Erdos184.NestedTurns

open scoped Classical in
theorem of_p {V E : Type*} [LinearOrder V] [Fintype V] [Fintype E] (G : SimpleGraph V)
    (a b : E → V) (h_ab : ∀ e, a e < b e) (h_adj : ∀ e, G.Adj (a e) (b e))
    (h_inj : Function.Injective fun e ↦ (a e, b e))
    (h_miss : (G.edgeFinset \ (univ.image fun e ↦ s(a e, b e))).card ≤ 2 * Fintype.card V)
    (R : E → Bool) (p : Equiv.Perm E) (h_flip : ∀ e, R (p e) = !R e)
    (h_stay : ∀ e, if R e then b (p e) = b e else a (p e) = a e)
    (hlocA : ∀ v, (univ.filter fun e ↦ R e = false ∧ a e = v ∧ b e < b (p e)).card ≤ 1)
    (hlocB : ∀ v, (univ.filter fun e ↦ R e = true ∧ b e = v ∧ a (p e) < a e).card ≤ 1) :
    Nonempty (NestedTurns G E) := by
  classical
  let tail (e : E) := if R e then a e else b e
  let head (e : E) := if R e then b e else a e
  let cut := univ.filter fun e ↦
    (R e = false ∧ b e < b (p e)) ∨ (R e = true ∧ a (p e) < a e)
  have hcons (e : E) : head e = tail (p e) := by
    symm
    cases he : R e <;> simpa [tail, head, h_flip, he] using (h_stay e)
  have hedge (e : E) : s(tail e, head e) = s(a e, b e) := by
    cases he : R e <;> simp [head, tail, he]
  have hne (e : E) : e ≠ p e := by
    intro h
    have hfl : R e = !R e := (congrArg R h).trans (h_flip e)
    cases he : R e <;> simp [he] at hfl
  refine ⟨⟨tail, head, ?_, ?_, ?_, p, cut, fun e _ ↦ hcons e, ?_, ?_⟩⟩
  · intro e
    cases he : R e
    · simpa [tail,head,he] using (h_adj e).symm
    · simpa [tail,head,he] using h_adj e
  · intro i j hij
    change s(tail i, head i) = s(tail j, head j) at hij
    rw [hedge, hedge] at hij
    rcases Sym2.eq_iff.mp hij with ⟨ha,hb⟩ | ⟨hab,hba⟩
    · exact h_inj (Prod.ext ha hb)
    · have : b j < a j := by simpa only [hab,hba] using h_ab i
      exact (this.not_ge (h_ab j).le).elim
  · simpa only [hedge] using h_miss
  · intro e he
    cases hr : R e
    · have ha : a (p e) = a e := by simpa [hr] using h_stay e
      have hle : b (p e) ≤ b e := le_of_not_gt (fun h ↦ he <| mem_filter.mpr
        ⟨mem_univ _, Or.inl ⟨hr,h⟩⟩)
      have hlt : b (p e) < b e := lt_of_le_of_ne hle (fun hb ↦ hne e (h_inj (Prod.ext ha.symm hb.symm)))
      exact Or.inr (by simpa [tail,head,h_flip,hr,ha] using And.intro (h_ab (p e)) hlt)
    · have hb : b (p e) = b e := by simpa [hr] using h_stay e
      have hle : a e ≤ a (p e) := le_of_not_gt (fun h ↦ he <| mem_filter.mpr
        ⟨mem_univ _, Or.inr ⟨hr,h⟩⟩)
      have hlt : a e < a (p e) := lt_of_le_of_ne hle (fun ha ↦ hne e (h_inj (Prod.ext ha hb.symm)))
      exact Or.inl (by simpa [tail,head,h_flip,hr,hb] using And.intro hlt (h_ab (p e)))
  · intro v
    simp_rw [← hcons]
    have hsub : cut.filter (fun e ↦ head e = v) ⊆
        (univ.filter fun e ↦ R e = false ∧ a e = v ∧ b e < b (p e)) ∪
        (univ.filter fun e ↦ R e = true ∧ b e = v ∧ a (p e) < a e) := by
      intro e he
      rcases mem_filter.mp he with ⟨hc,hv⟩
      rcases (mem_filter.mp hc).2 with ⟨hR,hlen⟩ | ⟨hR,hlen⟩
      · exact mem_union.mpr <| Or.inl <| mem_filter.mpr ⟨mem_univ _, hR, by simpa [head,hR] using hv, hlen⟩
      · exact mem_union.mpr <| Or.inr <| mem_filter.mpr ⟨mem_univ _, hR, by simpa [head,hR] using hv, hlen⟩
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hA := hlocA v
    have hB := hlocB v
    omega

end Erdos184.NestedTurns
