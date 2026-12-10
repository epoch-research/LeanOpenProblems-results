import Submission.FlowerEar
import Submission.AnchorTypes

/-! # Using a complete anchored system of paths to embed an ear extension -/

namespace Erdos571.Flower
open Ear Function SimpleGraph Erdos571.Anchor

/-- A complete two-anchor path system of the indicated order in `B` lifts any
properly two-colored `G` to its extension in `B`. We use `card V` slots on
each side, then keep only slots of the relevant color. -/
theorem system_contains_ear {V W : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (hc : ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w) {l : ℕ} (B : SimpleGraph W)
    (s : System B (l+1) (Fintype.card V) (Fintype.card V)) : EarGraph G c l ⊑ B := by
  classical
  let n := Fintype.card V
  let idx := Fintype.equivFin V
  let ei (e : G.edgeSet) := (idx (ends G c e).1,idx (ends G c e).2)
  have hei : Injective ei := by
    intro e f hef
    obtain ⟨ha,hb⟩ := Prod.mk.inj hef
    apply Subtype.ext
    rw [← ends_spec G c e, ← ends_spec G c f, idx.injective ha, idx.injective hb]
  let T := Bool ⊕ Fin n ⊕ Fin n ⊕ (Fin n × Fin n × Fin l)
  let encode : EarVert G l → T := Sum.elim (fun x ↦ .inl (!x)) (Sum.elim
    (fun v ↦ if c v then .inr (.inr (.inl (idx v))) else .inr (.inl (idx v)))
    (fun p ↦ .inr (.inr (.inr ⟨(ei p.1).1,(ei p.1).2,p.2⟩))))
  have henc : Injective encode := by
    rintro (x | x | ⟨e,i⟩) (y | y | ⟨f,j⟩) h
    all_goals dsimp [encode,T] at h
    · simpa using h
    · cases hy : c y <;> simp [hy] at h
    · simp at h
    · cases hx : c x <;> simp [hx] at h
    · cases hx : c x <;> cases hy : c y <;> simp [hx,hy] at h <;> simp_all
    · cases hx : c x <;> simp [hx] at h
    · simp at h
    · cases hy : c y <;> simp [hy] at h
    · simp only [Sum.inr.injEq,Prod.mk.injEq] at h ⊢
      exact ⟨hei (Prod.ext h.1 h.2.1),h.2.2⟩
  let applyT : T → W := Sum.elim (fun b ↦ if b then s.leftAnchor else s.rightAnchor)
    (Sum.elim s.left (Sum.elim s.right (fun p ↦ s.via p.1 p.2.1 ⟨p.2.2.val+1,by have := p.2.2.isLt; omega⟩)))
  have happ : Injective applyT := s.clean
  let f := applyT ∘ encode
  apply earGraph_contained_of_lift G c B f (happ.comp henc)
  · intro v
    cases hv : c v
    · simpa [f,applyT,encode,base,anchor,hv] using (s.left_adj (idx v)).symm
    · simpa [f,applyT,encode,base,anchor,hv] using (s.right_adj (idx v)).symm
  · intro e j
    have hec := ends_colors G c hc e
    have hpath (i : Fin (l+2)) : f (route G c e i) = s.via (ei e).1 (ei e).2 i := by
      cases i using Fin.cases with
      | zero => simpa [f,applyT,encode,base,Seq.first,hec.1,ei] using
          (s.start (ei e).1 (ei e).2).symm
      | succ i =>
        cases i using Fin.lastCases with
        | last => simpa [f,applyT,encode,base,Seq.last,hec.2,ei] using
            (s.stop (ei e).1 (ei e).2).symm
        | cast i => simp only [route_inner]; rfl
    rw [hpath, hpath]; exact s.linked (ei e).1 (ei e).2 j

end Erdos571.Flower
