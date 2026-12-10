import Submission.EG184.Jobs

/-! # Pairing one fiber of light edges

The endpoint and edge ledgers use multisets before there is any ordering into jobs.
In particular the leftover is an option, not an additional singleton segment.
-/

open SimpleGraph

namespace EG184.Boundary

variable {V : Type*}

/-- Treat an option as a multiset of size zero or one. -/
def residue (o : Option V) : Multiset V := (o.map fun x ↦ ({x} : Multiset V)).getD 0

abbrev ends (m : Multiset (Segment V)) : Multiset V :=
  m.bind fun b ↦ {b.start} + {b.finish}

abbrev edges (m : Multiset (Segment V)) : Multiset (Sym2 V) :=
  m.bind Research184.PathPartition.Piece.edges

abbrev vertices (m : Multiset (Segment V)) : Multiset V :=
  m.bind fun b ↦ (b.walk.support : Multiset V)

/-- All but at most one entry of `F` have been paired at `y`. -/
structure Pairing (y : V) (F : Multiset V) where
  tag : Option V
  segs : Multiset (Segment V)
  ledger : F = residue tag + ends segs
  edgeLedger : F.map (fun x ↦ s(x,y)) = (residue tag).map (fun x ↦ s(x,y)) + edges segs
  shape : ∀ b ∈ segs, b.walk.support = [b.start, y, b.finish]

/-- Take two successive neighbors until at most one is left. No ordering on `V`
is required; it suffices that the neighbor list has no repetitions. -/
private def pairList (y : V) : (l : List V) → l.Nodup → y ∉ l → Pairing y l
  | [], _, _ => ⟨none, 0, rfl, by simp [residue, edges], by simp⟩
  | [x], _, _ => ⟨some x, 0, by simp [residue, ends], by simp [residue, edges], by simp⟩
  | x :: z :: r, hd, hy => by
    have hn : y ≠ x ∧ y ≠ z ∧ y ∉ r := by simpa using hy
    have hxz : x ≠ z := fun e ↦ hd.notMem (List.mem_cons.mpr (.inl e))
    let w : (⊤ : SimpleGraph V).Walk x z := .cons (top_adj .. |>.mpr hn.1.symm)
      (.cons (top_adj .. |>.mpr hn.2.1) .nil)
    let b : Segment V := ⟨x, z, w, Walk.IsPath.mk' (by
      change [x,y,z].Nodup; simp [hn.1.symm, hxz, hn.2.1])⟩
    let p := pairList y r hd.tail.tail hn.2.2
    refine ⟨p.tag, b ::ₘ p.segs, ?_, ?_, ?_⟩
    · change x ::ₘ z ::ₘ (r : Multiset V) = _
      rw [show ends (b ::ₘ p.segs) = ({x} + {z}) + ends p.segs from Multiset.cons_bind ..]
      conv_lhs => rw [← Multiset.singleton_add, ← Multiset.singleton_add, p.ledger]
      ac_rfl
    · change (x ::ₘ z ::ₘ (r : Multiset V)).map _ = _
      rw [Multiset.map_cons, Multiset.map_cons, show edges (b ::ₘ p.segs) = b.edges + edges p.segs from Multiset.cons_bind ..]
      have hb : b.edges = {s(x,y)} + {s(z,y)} := by
        change s(x,y) ::ₘ s(y,z) ::ₘ 0 = _
        rw [Sym2.eq_swap (a := y) (b := z)]; simp
      rw [hb, p.edgeLedger, ← Multiset.singleton_add, ← Multiset.singleton_add]; ac_rfl
    · intro c hc
      rcases Multiset.mem_cons.mp hc with rfl | hc
      · rfl
      · exact p.shape _ hc

noncomputable def pairFiber (y : V) (F : Finset V) (hy : y ∉ F) : Pairing y F.val :=
  F.coe_toList ▸ pairList y F.toList F.nodup_toList (fun h ↦ hy (Finset.mem_toList.mp h))

namespace Pairing

variable {y : V} {F : Multiset V} (p : Pairing y F)

theorem tag_mem {v : V} (h : p.tag = some v) : v ∈ F := by
  rw [p.ledger]; exact Multiset.mem_add.mpr (.inl (by simp [residue, h]))

theorem ends_mem {b : Segment V} (h : b ∈ p.segs) : b.start ∈ F ∧ b.finish ∈ F := by
  have inc {v} (hv : v ∈ ({b.start} + {b.finish} : Multiset V)) : v ∈ F := by
    rw [p.ledger]; exact Multiset.mem_add.mpr (.inr (Multiset.mem_bind.mpr ⟨b,h,hv⟩))
  exact ⟨inc (by simp), inc (by simp)⟩

/-- Each triple charges its two ends and one use of its own center. -/
theorem vertexLedger : vertices p.segs = ends p.segs + Multiset.replicate p.segs.card y := by
  calc vertices p.segs = p.segs.bind (fun b ↦ ({b.start} + {b.finish}) + {y}) := by
         apply Multiset.bind_congr
         intro b hb; rw [p.shape b hb]; simp [← Multiset.cons_coe, ← Multiset.singleton_add, add_comm, add_left_comm]
       _ = _ := by
         rw [Multiset.bind_add, Multiset.bind_singleton]; rw [← Multiset.map_const]; rfl

end Pairing

theorem card_ends (m : Multiset (Segment V)) : (ends m).card = 2*m.card := by
  induction m using Multiset.induction with
  | empty => rfl
  | cons b m ih => simp only [ends, Multiset.cons_bind, Multiset.card_add, Multiset.card_singleton,
      Multiset.card_cons, Nat.mul_succ] at *; omega

end EG184.Boundary
