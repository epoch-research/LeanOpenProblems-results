import Submission.Upper.LocalDefs
import Submission.Upper.BatchGlue

/-! # Lifting a skeleton drawing to an actual clean-power copy -/

namespace Erdos571.Local
open Finset SimpleGraph Batch Hub Alg

variable {V : Type} {G : SimpleGraph V} {h k t Q : ℕ} {a : Hubs h → ℕ}

/-- Number of vertices needed when lifting all links of a frame. -/
def liftSize (a : Hubs h → ℕ) (k t : ℕ) := Fintype.card (Slots a t) + t * Fintype.card (Link a) * (k-1)

private def slotOrBlock : Root a ⊕ (Fin t × Inner a k) ↪ Slots a t ⊕ (Σ _ : Fin t × Link a, Fin (k-1)) where
  toFun
    | .inl r => .inl (.inl r)
    | .inr (z,.inl i) => .inl (hubSlot z i)
    | .inr (z,.inr (l,j)) => .inr ⟨(z,l),j⟩
  inj' := by
    rintro (r|⟨z,i|⟨l,j⟩⟩) (r'|⟨z',i'|⟨l',j'⟩⟩) e <;>
      simp_all only [hubSlot,Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
        Sigma.mk.inj_iff, heq_eq_eq]

theorem Frame.realize (F : Frame a k t G Q) (hk : 0 < k) (room : liftSize a k t < Q) :
    cleanPower (template a k) t ⊑ G := by
  classical
  choose p ends sep using F.rich
  let cand (e : Fin t × Link a) (i : Fin Q) : Fin (k-1) ↪ V :=
    ⟨fun j => (p e.1 e.2 i).get (j.val+1), fun j l eq => Fin.ext <| by
      have := Segment.inj (by omega : j.val+1 ≤ k) (by omega : l.val+1 ≤ k) eq; omega⟩
  obtain ⟨pick, emb, ebase, eint⟩ := reserve_blocks (fun _ : Fin t × Link a => Fin (k-1)) F.slot cand
    (fun e j l hne u v => sep e.1 e.2 j l hne (u.val+1) (by omega) (by omega) (v.val+1) (by omega) (by omega))
    (by simpa [liftSize] using room)
  let f := slotOrBlock.trans emb
  apply (powerCopyOfSheets f ?_).isContained
  have hubf (z : Fin t) (i : Hubs h) : f (sheet z (hub i)) = F.slot (hubSlot z i) := ebase _
  have shortf (z : Fin t) (i : Hubs h) : f (sheet z (Hub.short i)) = F.slot (shortSlot i) := ebase _
  have dstf (z : Fin t) (l : Link a) : f (sheet z (dst l)) = F.slot (dstSlot z l) := by
    cases l <;> exact ebase _
  have posf (z : Fin t) (l : Link a) (j : ℕ) (hj : j ≤ k) :
      f (sheet z (atPos l j)) = (p z l (pick (z,l))).get j := by
    by_cases h0 : j = 0
    · subst j; rw [atPos_zero,hubf,(ends z l _).1]
    by_cases hh : j = k
    · subst j; rw [atPos_end _ hk,dstf,(ends z l _).2]
    let i : Fin (k-1) := ⟨j-1,by omega⟩
    obtain hidx : i.val+1 = j := by dsimp [i]; omega
    rw [← hidx,atPos_mid]
    exact eint (z,l) i
  have forwardEdge (z : Fin t) {v w : Role a k} (e : forward a k v w) : G.Adj (f (sheet z v)) (f (sheet z w)) := by
    rcases e with ⟨i,rfl,rfl⟩ | ⟨l,j,rfl,rfl⟩
    · rw [hubf,shortf]; exact F.short z i
    · rw [posf _ _ _ j.isLt.le,posf _ _ _ j.isLt]; exact (p z l _).adj j.isLt
  intro z x y e
  exact e.elim (forwardEdge z) (fun h => (forwardEdge z h).symm)

end Erdos571.Local
