import Submission.PatternLift

/-! Transport of the local lower-bound data through the **full** lift. Only
spokes at private vertices and segments of old local edges are selected. -/

namespace E571
namespace Lift.Strand

variable {F : Pattern} {t r a b : ℕ}

/-- Old roots followed by the two hubs. -/
private def rootCode (r : ℕ) : Fin r ⊕ Bool ≃ Fin (r+2) :=
  (Equiv.sumCongr (Equiv.refl _) finTwoEquiv.symm).trans finSumFinEquiv

/-- Old private vertices followed by positions on the `b` old local edges.
For vertices there are `k-1` positions; for edges there are `k`. -/
private def slotCode (a n b : ℕ) : Fin a ⊕ (Fin n × Fin b) ≃ Fin (a+n*b) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

private def point (S : Strands F t r a b) (k : ℕ) :
    (Fin r ⊕ Bool) ⊕ (Fin t × (Fin a ⊕ (Fin (k-1) × Fin b))) → HubV F k
  | .inl (.inl u) => .inr (.inl (S.vertices (.inl u)))
  | .inl (.inr s) => .inl s
  | .inr (i,.inl u) => .inr (.inl (S.vertices (.inr (i,u))))
  | .inr (i,.inr (j,u)) => .inr (.inr (S.edges (i,u),j))

private theorem point_injective (S : Strands F t r a b) (k : ℕ) : Function.Injective (point S k) := by
  rintro ((u | s) | ⟨i,(u | ⟨j,u⟩)⟩) ((v | s') | ⟨i',(v | ⟨j',v⟩)⟩) h <;>
    simp [point, and_assoc, and_comm] at h ⊢ <;> exact h

private def segmentOrSpoke (S : Strands F t r a b) (k : ℕ) :
    Fin t × (Fin a ⊕ (Fin k × Fin b)) → F.V ⊕ (F.E × Fin k)
  | (i,.inl u) => .inl (S.vertices (.inr (i,u)))
  | (i,.inr (j,u)) => .inr (S.edges (i,u),j)

private theorem edge_injective (S : Strands F t r a b) (k : ℕ) :
    Function.Injective (segmentOrSpoke S k) := by
  rintro ⟨i,(u | ⟨j,u⟩)⟩ ⟨i',(v | ⟨j',v⟩)⟩ h <;>
    simp [segmentOrSpoke, and_assoc, and_comm] at h ⊢ <;> exact h

private def vertices (S : Strands F t r a b) (k : ℕ) :
    (Fin (r+2) ⊕ (Fin t × Fin (a+(k-1)*b))) ↪ HubV F k :=
  (Equiv.sumCongr (rootCode r).symm
    (Equiv.prodCongr (Equiv.refl _) (slotCode a (k-1) b).symm)).toEmbedding.trans
      ⟨point S k, point_injective S k⟩

private def edges (S : Strands F t r a b) (k : ℕ) :
    (Fin t × Fin (a+k*b)) ↪ (F.V ⊕ (F.E × Fin k)) :=
  (Equiv.prodCongr (Equiv.refl _) (slotCode a k b).symm).toEmbedding.trans
    ⟨segmentOrSpoke S k, edge_injective S k⟩

private theorem root_eq (S : Strands F t r a b) (k : ℕ) (u : Fin r ⊕ Bool) :
    vertices S k (.inl (rootCode r u)) = point S k (.inl u) := by
  change point S k (.inl ((rootCode r).symm (rootCode r u))) = _
  rw [Equiv.symm_apply_apply]

private theorem private_eq (S : Strands F t r a b) (k : ℕ) (i : Fin t)
    (u : Fin a ⊕ (Fin (k-1) × Fin b)) :
    vertices S k (.inr (i,slotCode a (k-1) b u)) = point S k (.inr (i,u)) := by
  change point S k (.inr (i,(slotCode a (k-1) b).symm (slotCode a (k-1) b u))) = _
  rw [Equiv.symm_apply_apply]

private theorem edge_eq (S : Strands F t r a b) (k : ℕ) (i : Fin t) (u : Fin a ⊕ (Fin k × Fin b)) :
    edges S k (i,slotCode a k b u) = segmentOrSpoke S k (i,u) := by
  change segmentOrSpoke S k (i,(slotCode a k b).symm (slotCode a k b u)) = _
  rw [Equiv.symm_apply_apply]

/-- Shared or in private block `i`, not merely somewhere among the selected vertices. -/
private def Local (S : Strands F t r a b) (k : ℕ) (i : Fin t) (w : HubV F k) : Prop :=
  (∃ u, w = vertices S k (.inl u)) ∨ (∃ u, w = vertices S k (.inr (i,u)))

private theorem old_local (S : Strands F t r a b) (k : ℕ) (i : Fin t) (v : F.V)
    (h : (∃ u, v = S.vertices (.inl u)) ∨ (∃ u, v = S.vertices (.inr (i,u)))) :
    Local S k i (.inr (.inl v)) := by
  rcases h with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · exact Or.inl ⟨_, (root_eq S k (.inl u)).symm⟩
  · exact Or.inr ⟨_, (private_eq S k i (.inl u)).symm⟩

private theorem node_local (S : Strands F t r a b) (k : ℕ) (hk : 0 < k) (i : Fin t)
    (u : Fin b) (p : Fin (k+1)) : Local S k i (node F (S.edges (i,u)) p) := by
  by_cases h₀ : p.val = 0
  · have hp : p = 0 := Fin.ext h₀
    rw [hp, node_zero]
    exact old_local S k i _ (S.localSrc i u)
  by_cases h₁ : p.val = k
  · have hp : p = Fin.last k := Fin.ext h₁
    rw [hp, node_last F hk]
    exact old_local S k i _ (S.localDst i u)
  let j : Fin (k-1) := ⟨p.val-1, by have := p.isLt; omega⟩
  have hp : p = ⟨j.val+1, by have := j.isLt; omega⟩ := Fin.ext (by dsimp [j]; omega)
  rw [hp, node_inner]
  exact Or.inr ⟨_, (private_eq S k i (.inr (j,u))).symm⟩

private theorem local_ends (S : Strands F t r a b) (k : ℕ) (hk : 0 < k)
    (i : Fin t) (x : Fin (a+k*b)) :
    Local S k i (src F (edges S k (i,x))) ∧ Local S k i (dst F (edges S k (i,x))) := by
  obtain ⟨u,rfl⟩ := (slotCode a k b).surjective x
  rw [edge_eq]
  rcases u with v | ⟨j,u⟩
  · exact ⟨Or.inl ⟨_, (root_eq S k (.inr (F.side (S.vertices (.inr (i,v)))))).symm⟩,
      Or.inr ⟨_, (private_eq S k i (.inl v)).symm⟩⟩
  · exact ⟨node_local S k hk i u j.castSucc, node_local S k hk i u j.succ⟩

end Lift.Strand

/-- Two additional shared roots, and in each block exactly `a + (k-1)b`
private vertices and `a + kb` distinguished local edges. -/
def lift_strands {F : Pattern} {t r a b : ℕ} (S : Strands F t r a b) (k : ℕ) (hk : 0 < k) :
    Strands (liftPat F k hk) t (r+2) (a+(k-1)*b) (a+k*b) where
  vertices := Lift.Strand.vertices S k
  edges := Lift.Strand.edges S k
  localSrc i x := (Lift.Strand.local_ends S k hk i x).1
  localDst i x := (Lift.Strand.local_ends S k hk i x).2

end E571
