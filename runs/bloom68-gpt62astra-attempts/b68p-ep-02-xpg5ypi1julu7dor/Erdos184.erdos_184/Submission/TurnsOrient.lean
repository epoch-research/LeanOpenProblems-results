import Submission.TurnsSlots
import Submission.TurnsMatch
import Submission.TurnsDirections

/-! Orient the paired incidences and repair their transitions by rotating the slots. -/
namespace EG.Turns
open Finset
open scoped Classical

/-- Each paired slot receives one edge and sends one edge. Reassign the incoming
edge of each backward slot to the outgoing edge of the next backward slot
cyclically, leaving every forward slot unchanged. -/
theorem orient_rows {V : Finset ℕ} {A : Edges} (ho : On A V) (r : Rows V A) :
    ∃ d : Directions A, ∀ v ∈ V, d.localJumps v ≤ 1 := by
  classical
  obtain ⟨f,g,hf,hg,hn⟩ := two_matchings r.Occurs r.two_above (r.two_below ho)
  choose a ha using hf
  choose b hb using hg
  let src (e : A) : ℕ := (g.symm e).1.val
  let dst (e : A) : ℕ := (f.symm e).1.val
  let next := f.symm.trans ((r.repair a b).trans g)
  have fe (e : A) : s(dst e, r.value (f.symm e) (a (f.symm e))) = e.val := by
    simpa only [Rows.edge, dst, Equiv.apply_symm_apply] using congrArg Subtype.val (ha (f.symm e))
  have ge (e : A) : s(src e, r.value (g.symm e) (b (g.symm e))) = e.val := by
    simpa only [Rows.edge, src, Equiv.apply_symm_apply] using congrArg Subtype.val (hb (g.symm e))
  have dist (e : A) : src e ≠ dst e := by
    intro h
    have eq : g.symm e = f.symm e := r.same_slot (e := e) (Subtype.ext h)
      ⟨_, (hb _).trans (g.apply_symm_apply e)⟩ ⟨_, (ha _).trans (f.apply_symm_apply e)⟩
    apply hn (f.symm e)
    rw [← eq, Equiv.apply_symm_apply, eq, Equiv.apply_symm_apply]
  have opp (e : A) : src e = r.value (f.symm e) (a (f.symm e)) ∧
      dst e = r.value (g.symm e) (b (g.symm e)) := by
    have h := (Sym2.eq_iff.mp ((ge e).trans (fe e).symm)).resolve_left (fun h => dist e h.1)
    exact ⟨h.1,h.2.symm⟩
  let d : Directions A := {
    src := src, dst := dst, next := next
    edge_eq := fun e => (opp e).2 ▸ ge e
    follows := fun e => by simp [src, dst, next, Rows.repair] }
  have step (s : r.Slot) : next (f s) = g (r.repair a b s) := by simp [next]
  let cost (s : r.Slot) := jump (r.value s (a s)) (r.value (r.repair a b s) (b (r.repair a b s)))
  have cost_eq (s : r.Slot) : d.edgeJump (f s) = cost s := by
    change jump (src (f s)) (dst (next (f s))) = _
    simp only [step, (opp _).1, (opp _).2, Equiv.symm_apply_apply, cost]
  refine ⟨d, ?_⟩
  intro x hx
  let v : V := ⟨x,hx⟩
  calc
    d.localJumps x = ∑ s : r.Slot, (if dst (f s) = x then d.edgeJump (f s) else 0) :=
      (f.sum_comp fun e => if dst e = x then d.edgeJump e else 0).symm
    _ = ∑ s : r.Slot, if s.1 = v then cost s else 0 := by
      apply sum_congr rfl; intro s _
      simp only [dst, Equiv.symm_apply_apply, cost_eq, Subtype.ext_iff, v]
    _ = ∑ i : Fin (r.k v), cost ⟨v,i⟩ := by
      rw [Fintype.sum_sigma, sum_eq_single_of_mem v (mem_univ _) (by intro w _ hn; simp [hn])]
      simp
    _ ≤ 1 := r.local_bound a b v

end EG.Turns
