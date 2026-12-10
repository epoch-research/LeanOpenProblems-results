import Submission.AnchorBase
import Submission.LowerGraph
import Submission.ColorReach

/-! # Connectedness of the anchored subdivision and the rooted power -/

namespace Erdos571
open SimpleGraph

/-- Connectedness survives gluing all the petals along a common root. -/
theorem rootedPower_preconnected {R U I : Type*} {T : SimpleGraph (R ⊕ U)}
    (hT : T.Preconnected) (hR : Nonempty R) (hI : Nonempty I) :
    (rootedPower T I).Preconnected := by
  obtain ⟨r⟩ := hR
  obtain ⟨i⟩ := hI
  have h : ∀ v, (rootedPower T I).Reachable (.inl r) v := by
    rintro (s | ⟨j,u⟩)
    · exact (hT (.inl r) (.inl s)).map (petalCopy T i).toHom
    · exact (hT (.inl r) (.inr u)).map (petalCopy T j).toHom
  exact fun u v => (h u).symm.trans (h v)

namespace Anchor

variable {R U : Type} (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m : ℕ)

/-- Every position along a replacement path is reachable from its start. -/
lemma reachable_pt (e : T.edgeSet) (i : Fin (m+2)) :
    (graph T c m).Reachable (pt T c m e 0) (pt T c m e i) := by
  induction i using Fin.induction with
  | zero => exact .rfl
  | succ j h =>
    by_cases hj : pt T c m e j.castSucc = pt T c m e j.succ
    · exact hj ▸ h
    · exact h.trans (Adj.reachable (G := graph T c m) ((fromEdgeSet_adj _).2
        ⟨⟨.inr (e,j), rfl⟩, hj⟩))

/-- A free old vertex reaches its hub. -/
lemma reachable_hub (u : U) : (graph T c m).Reachable (old T m (.inr u)) (hub T m (c (.inr u))) := by
  apply Reachable.symm
  exact Adj.reachable (G := graph T c m) ((fromEdgeSet_adj _).2 ⟨⟨.inl u, rfl⟩, by simp [hub, old]⟩)

/-- If each of the two colours occurs among the free vertices then adjoining the hubs
and subdividing the old edges preserves preconnectedness. -/
theorem graph_preconnected_of_surjective (hT : T.Preconnected)
    (hc : Function.Surjective (fun u : U => c (.inr u))) :
    (graph T c m).Preconnected := by
  apply E571.preconnected_of_expand (G := T) (old T m) _ _ hT
  · intro u v h
    let e : T.edgeSet := ⟨s(u,v), h⟩
    have hh := reachable_pt T c m e (Fin.last (m+1))
    rw [pt_zero, pt_last] at hh
    have he : s(src T c e, dst T c e) = s(u, v) := mk_src_dst T c e
    rcases Sym2.eq_iff.mp he with ⟨hu,hv⟩ | ⟨hv,hu⟩
    · simpa only [hu,hv] using hh
    · simpa only [hu,hv] using hh.symm
  · rintro ((r | b) | (u | ⟨e, i⟩))
    · exact ⟨.inl r, .rfl⟩
    · obtain ⟨u, rfl⟩ := hc b
      exact ⟨.inr u, reachable_hub T c m u⟩
    · exact ⟨.inr u, .rfl⟩
    · exact ⟨src T c e, by simpa only [pt_zero, pt_mid, inter] using reachable_pt T c m e i.castSucc.succ⟩

/-- A proper colouring and a free-free edge supply the two old neighbours of the hubs. -/
theorem graph_preconnected (hT : T.Preconnected) (hc : ∀ ⦃u v⦄, T.Adj u v → c u ≠ c v)
    (hfree : ∃ u v : U, T.Adj (.inr u) (.inr v)) : (graph T c m).Preconnected := by
  apply graph_preconnected_of_surjective T c m hT
  obtain ⟨u, v, huv⟩ := hfree
  have h := hc huv
  intro b
  by_cases hb : c (.inr u) = b
  · exact ⟨u, hb⟩
  · exact ⟨v, by cases b <;> cases he : c (.inr u) <;> cases hf : c (.inr v) <;> simp_all⟩

end Anchor
end Erdos571
