import Submission.PathDens

/-! # Coloring, connectivity, and nontriviality of a tagged subdivision -/

namespace Erdos571
open SimpleGraph

variable {V : Type*}

def pdColor (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) : PDVertex F χ L → Bool :=
  Sum.elim (fun v ↦ χ v && decide (L % 2 = 1)) <|
    Sum.elim (fun b ↦ !(b && decide (L % 2 = 1))) (fun p ↦ decide ((p.2.val + 1) % 2 = 1))

lemma pdColor_slot (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) (e : PDEdge F χ)
    (i : Fin (L+1)) : pdColor F χ L (pdSlot F χ L e i) = decide (i.val % 2 = 1) := by
  unfold pdSlot
  split_ifs with h0 hL
  · simp [pdColor, pdOld, e.property.2.1, h0]
  · simp [pdColor, pdOld, e.property.2.2, hL]
  · simp only [pdColor, Sum.elim_inr]
    congr 2
    omega

lemma pdColor_proper (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) :
    ∀ ⦃a b⦄, (pathDens F χ L).Adj a b → pdColor F χ L a ≠ pdColor F χ L b := by
  have step (e : PDEdge F χ) (j : Fin L) :
      pdColor F χ L (pdSlot F χ L e j.castSucc) ≠ pdColor F χ L (pdSlot F χ L e j.succ) := by
    rw [pdColor_slot, pdColor_slot]
    simp only [Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]
    omega
  have tog (v : V) : pdColor F χ L (pdOld F χ L v) ≠ pdColor F χ L (pdAnchor F χ L (χ v)) := by
    change (χ v && decide (L%2 = 1)) ≠ !(χ v && decide (L%2 = 1))
    generalize (χ v && decide (L%2 = 1)) = b
    cases b <;> decide
  intro a b h
  rcases pd_adj_cases h with ((⟨e,j,rfl,rfl⟩ | ⟨v,rfl,rfl⟩) | (⟨e,j,rfl,rfl⟩ | ⟨v,rfl,rfl⟩))
  exacts [step e j, tog v, (step e j).symm, (tog v).symm]

theorem pathDens_isBipartite (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) :
    (pathDens F χ L).IsBipartite := ⟨.mk (finTwoEquiv.symm ∘ pdColor F χ L)
      (fun h ↦ finTwoEquiv.symm.injective.ne (pdColor_proper F χ L h))⟩

lemma pdSlot_reachable (F : SimpleGraph V) (χ : V → Bool) (L : ℕ)
    (e : PDEdge F χ) (i : Fin (L+1)) :
    (pathDens F χ L).Reachable (pdOld F χ L e.val.1) (pdSlot F χ L e i) := by
  induction i using Fin.induction with
  | zero => simp [pdSlot]
  | succ j ih => exact ih.trans (pd_adj_slot F χ L e j).reachable

lemma pd_anchor_reachable (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) (hL : 0<L)
    (e : PDEdge F χ) : (pathDens F χ L).Reachable (pdAnchor F χ L false) (pdAnchor F χ L true) := by
  have h1 := (pd_adj_anchor F χ L e.val.1).symm.reachable
  have h2 := pdSlot_reachable F χ L e (Fin.last L)
  have h3 := (pd_adj_anchor F χ L e.val.2).reachable
  simp only [e.property.2.1] at h1
  simp only [e.property.2.2] at h3
  simpa [pdSlot, Nat.ne_of_gt hL] using h1.trans (h2.trans (by simpa [pdSlot, Nat.ne_of_gt hL] using h3))

/-- One edge joining the old color classes connects the tags. No connectedness
assumption on the original graph is needed. -/
theorem pathDens_connected (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) (hL : 0<L)
    (hχ : ∀ ⦃v w⦄, F.Adj v w → χ v ≠ χ w) (he : Nonempty F.edgeSet) :
    (pathDens F χ L).Connected := by
  obtain ⟨⟨⟨⟨u,v⟩⟩, huv⟩⟩ := he
  change F.Adj u v at huv
  have ee : Nonempty (PDEdge F χ) := by
    have hc := hχ huv
    cases hu : χ u <;> cases hv : χ v
    · exact False.elim (hc (hu.trans hv.symm))
    · exact ⟨⟨(u,v),huv,hu,hv⟩⟩
    · exact ⟨⟨(v,u),huv.symm,hv,hu⟩⟩
    · exact False.elim (hc (hu.trans hv.symm))
  obtain ⟨e⟩ := ee
  have tags (b : Bool) : (pathDens F χ L).Reachable (pdAnchor F χ L false) (pdAnchor F χ L b) := by
    cases b
    exacts [.rfl, pd_anchor_reachable F χ L hL e]
  have olds (v : V) := (tags (χ v)).trans (pd_adj_anchor F χ L v).symm.reachable
  apply ((pathDens F χ L).connected_iff_exists_forall_reachable).mpr
  refine ⟨pdAnchor F χ L false, ?_⟩
  rintro (v | b | ⟨e,k⟩)
  · exact olds v
  · exact tags b
  · let i : Fin (L+1) := ⟨k.val+1,by omega⟩
    have hi : i.val = k.val+1 := rfl
    have h0 : i.val ≠ 0 := by omega
    have hlast : i.val ≠ L := by omega
    have hk : k.val+1 ≠ L := by omega
    simpa [pdSlot,hi,hk] using (olds e.val.1).trans (pdSlot_reachable F χ L e i)

lemma pathDens_nonempty_edge (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) (v : V) :
    Nonempty (pathDens F χ L).edgeSet := ⟨⟨s(pdOld F χ L v, pdAnchor F χ L (χ v)), (pd_adj_anchor F χ L v)⟩⟩

end Erdos571
