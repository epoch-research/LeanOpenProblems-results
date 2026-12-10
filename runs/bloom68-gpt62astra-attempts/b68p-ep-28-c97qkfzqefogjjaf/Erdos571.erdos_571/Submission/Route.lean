import Submission.PathDefs
import Submission.RouteLayout
import Submission.RoutePacking
import Submission.RouteTrace

namespace E571.Routing
open SimpleGraph
open scoped Classical
noncomputable section

abbrev Segment (S : Shape) (j : ℕ) := S.E × Fin j
abbrev Place (S : Shape) (l i j : ℕ) := Expanded (Core S i j) (Segment S j) l

variable {S : Shape} {k l i j : ℕ}

private def fromJ (a : Segment S j) : Core S i j := junction a.1 a.2.castSucc
private def toJ (a : Segment S j) : Core S i j := junction a.1 a.2.succ
private def atSeg (a : Segment S j) (r : Fin (l+1)) : Place S l i j := bead fromJ toJ a r

/-- Tags are the required Ports. We run from `dst` back to `src`, so the
slot index decreases as the distance from the child of the hub increases. -/
private def back (k : ℕ) (e : S.E) (t : ℕ) := S.slot k e (k+1-t)

private def readTicket (k l i : ℕ) : Ticket S j → S.Port k
  | .inl v => .inr (.inl v)
  | .inr (e,q) => back k e (i+q.val*l)

private def readCore (k l : ℕ) : Core S i j → S.Port k
  | .inl _ => .inl false
  | .inr (.inl u) => readTicket k l i u
  | .inr (.inr .hub) => .inl true
  | .inr (.inr (.child v)) => .inr (.inl v)
  | .inr (.inr (.arm e d)) => back k e (d.val+1)
  | .inr (.inr .pole) => .inl false
  | .inr (.inr (.leaf u)) => readTicket k l i u

private def readPlace (k : ℕ) : Place S l i j → S.Port k
  | .inl c => readCore k l c
  | .inr ((e,q),r) => back k e (i+q.val*l+r.val.val)

private theorem read_alt (n : ℕ) (u : Ticket S j) :
    readCore k l (alternate (i := i) n u) = readTicket k l i u := by
  by_cases h : n%2 = 0 <;> simp [alternate, h, tree, row, readCore]

private theorem read_apex (c : Bool) : readCore k l (apex (S := S) (i := i) (j := j) c) = .inl c := by
  cases c <;> simp only [apex]
  · split <;> rfl
  · rfl

private theorem read_old (v : S.V) : readCore k l (old (i := i) (j := j) v) = .inr (.inl v) := by
  cases h : S.color v with
  | false => simpa only [old,h,Bool.false_eq_true,if_false,readTicket] using
      (read_alt (k := k) (l := l) (i := i) j (.inl v : Ticket S j))
  | true => simp [old,h,tree,readCore]

private theorem read_arm (e : S.E) (d : ℕ) (hd : d ≤ i) :
    readCore k l (tree (armAt (j := j) e d hd)) = back k e d := by
  cases d with
  | zero => simp [back, armAt, readCore, tree, Shape.slot]
  | succ => rfl

private theorem read_junction (hk : i+j*l = k+1) (e : S.E) (q : Fin (j+1)) :
    readCore k l (junction (i := i) e q) = back k e (i+q.val*l) := by
  by_cases h₀ : q.val = 0
  · simp [junction, h₀, read_arm]
  · simp only [junction, if_neg h₀, read_alt, ticketAt]
    by_cases h : q.val = j
    · simp [h, hk, back, readTicket, Shape.slot]
    · simp [h, readTicket]

private theorem read_segment (hl : 0 < l) (hk : i+j*l = k+1) (a : Segment S j) (r : Fin (l+1)) :
    readPlace k (atSeg (i := i) a r) = back k a.1 (i+a.2.val*l+r.val) := by
  by_cases hz : r = 0
  · subst r; simp [atSeg, readPlace, fromJ, read_junction hk]
  · by_cases he : r = Fin.last l
    · subst r
      simp [atSeg, bead_last hl, readPlace, toJ, read_junction hk, Nat.add_mul, Nat.add_assoc]
    · simp [atSeg, bead, hz, he, readPlace]

/-- Build a trace by first taking the whole arm and then appending one
rich segment at a time. This works without separating the cases `i=0`
and `i>0`: at depth zero the arm consists just of the old vertex. -/
private theorem edge_trace {R : Place S l i j → Place S l i j → Prop}
    (hl : 0 < l) (hj : 0 < j) (hk : i+j*l = k+1) (e : S.E)
    (hArm : ∀ d (hd : d < i), R (.inl (tree (armAt e d hd.le)))
      (.inl (tree (armAt e (d+1) hd))))
    (hSeg : ∀ (a : Segment S j) (r : Fin l), R (atSeg a r.castSucc) (atSeg a r.succ)) :
    Nonempty (Trace R (fun t z => readPlace k z = back k e t) (k+1)
      (.inl (old (S.dst e))) (.inl (old (S.src e)))) := by
  let P (t : ℕ) (z : Place S l i j) := readPlace k z = back k e t
  let joint (n : ℕ) (hn : n ≤ j) : Place S l i j := .inl (junction e ⟨n,by omega⟩)
  have build (n : ℕ) (hn : n ≤ j) : Nonempty (Trace R P (i+n*l) (.inl (old (S.dst e))) (joint n hn)) := by
    induction n with
    | zero =>
      let v (t : Fin (i+1)) : Place S l i j := .inl (tree (armAt e t.val t.is_le))
      have path : Trace R P i (.inl (old (S.dst e))) (joint 0 hn) :=
        Trace.ofFn v (by simp [v, old, S.dst_color, armAt]) rfl
          (fun t => read_arm e t.val t.is_le) (fun t => hArm t.val t.isLt)
      simpa using (⟨path⟩ : Nonempty (Trace R P i _ _))
    | succ n ih =>
      obtain ⟨prev⟩ := ih (by omega)
      let a : Segment S j := (e,⟨n,hn⟩)
      let v (r : Fin (l+1)) : Place S l i j := atSeg a r
      have leg : Trace R (fun t => P (i+n*l+t)) l (joint n (by omega)) (joint (n+1) hn) :=
        Trace.ofFn v (by simp [v,atSeg,a,fromJ,joint]) (by simp [v,atSeg,a,toJ,joint,bead_last hl])
          (fun r => read_segment hl hk a r) (hSeg a)
      simpa only [Nat.succ_mul, Nat.add_assoc] using (⟨prev.append leg⟩ : Nonempty (Trace R P _ _ _))
  have done := build j le_rfl
  change Nonempty (Trace R P (i+j*l) _ (.inl (junction e (Fin.last j)))) at done
  rwa [hk, junction_last hj] at done

private theorem assemble {W : Type} {G : SimpleGraph W} (hl : 0 < l) (hj : 0 < j) (hk : i+j*l = k+1)
    (g : Place S l i j ↪ W)
    (ha : ∀ v, G.Adj (g (.inl (apex (S.color v)))) (g (.inl (old v))))
    (hArm : ∀ e d (hd : d < i), G.Adj (g (.inl (tree (armAt e d hd.le))))
      (g (.inl (tree (armAt e (d+1) hd)))))
    (hSeg : ∀ a (r : Fin l), G.Adj (g (atSeg a r.castSucc)) (g (atSeg a r.succ))) :
    S.Anchored k G := by
  let R (z u : Place S l i j) := G.Adj (g z) (g u)
  let p (e : S.E) := (edge_trace (R := R) hl hj hk e (hArm e) hSeg).some
  let put : S.Port k → Place S l i j := Sum.elim (fun c => .inl (apex c))
    (Sum.elim (fun v => .inl (old v)) (fun er => (p er.1).pt (k-er.2.val)))
  have dec : Function.LeftInverse (readPlace k) put := by
    rintro (c|(v|⟨e,r⟩))
    · exact read_apex c
    · exact read_old v
    · have hr := r.isLt
      calc
        _ = back k e (k-r.val) := (p e).tag _ (by omega)
        _ = _ := by simp [back, show k+1-(k-r.val) = r.val+1 by omega, Shape.slot, hr]
  have slot (e : S.E) (t : ℕ) (ht : t ≤ k+1) : put (S.slot k e t) = (p e).pt (k+1-t) := by
    cases t with
    | zero => simpa only [Shape.slot, if_true, Nat.sub_zero, put, Sum.elim_inr, Sum.elim_inl] using (p e).last.symm
    | succ d =>
      by_cases hd : d < k
      · simp [Shape.slot,hd,put]
      · obtain rfl : d = k := by omega
        simpa only [Shape.slot, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one,
          lt_self_iff_false, dite_false, Nat.sub_self, put, Sum.elim_inr, Sum.elim_inl] using (p e).first.symm
  refine ⟨(⟨put,dec.injective⟩ : S.Port k ↪ _).trans g,ha,?_⟩
  intro e t ht
  change G.Adj (g (put (S.slot k e t))) (g (put (S.slot k e (t+1))))
  rw [slot _ _ (by omega),slot _ _ (by omega),show k+1-t = k-t+1 by omega,
    show k+1-(t+1) = k-t by omega]
  exact ((p e).edge (k-t) (by omega) : G.Adj _ _).symm

end
end E571.Routing

namespace E571
open Routing SimpleGraph

/-- Route each replacement edge through a fan as a path of `k+1` edges,
with all `k` inner vertices private and the two short anchor links intact. -/
theorem route (S : Shape) (k l : ℕ) (hl : 2 ≤ l) (hl' : l ≤ k+1) :
    ∃ M m : ℕ, ∀ (W : Type) [Fintype W] (G : SimpleGraph W), Fan G l M m → S.Anchored k G := by
  classical
  let i := (k+1)%l
  let j := (k+1)/l
  have hpos : 0 < l := by omega
  have hi : i < l := Nat.mod_lt _ hpos
  have hj : 0 < j := Nat.div_pos hl' hpos
  have hk : i+j*l = k+1 := by simpa only [i,j,Nat.mul_comm] using Nat.mod_add_div (k+1) l
  let M := Fintype.card (Core S i j) + Fintype.card (Segment S j) * (l+1) + 1
  refine ⟨M,width S j,?_⟩
  intro W _ G hf
  obtain ⟨T⟩ := layout_of_fan hl hi hf
  obtain ⟨g,hcore,hseg⟩ := expand_paths T.put fromJ toJ (fun a => T.rich_step a.1 a.2)
    (by dsimp only [M]; omega)
  apply assemble hpos hj hk g _ _ hseg
  · intro v; rw [hcore,hcore]; exact T.apex_adj v
  · intro e d hd; rw [hcore,hcore]; exact T.arm_adj e d hd

end E571
