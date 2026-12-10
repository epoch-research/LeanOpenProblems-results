import Submission.LightGraph

/-! # Lifting a placement in the branch graph

The flip in `Placed` exchanges the pins and reverses every replacement chain
at once. Simplicity of the diagram makes the path chosen for each edge private.
-/

namespace E571.Light

private theorem pinIdx_inj (s : ℕ) : Function.Injective (pinIdx s) := by
  intro a b h
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp_all [pinIdx]

private theorem pin_ne_branch (s : ℕ) (a b : Bool) : pinIdx s a ≠ branchIdx s b := by
  intro h
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp [pinIdx, branchIdx] at hv

private theorem pin_ne_mid {s : ℕ} (a : Bool) (i : Fin s) : pinIdx s a ≠ midIdx i := by
  intro h
  have hv := congrArg Fin.val h
  cases a <;> simp [pinIdx, midIdx] at hv
  omega

private theorem branch_ne_mid {s : ℕ} (b : Bool) (i : Fin s) : branchIdx s b ≠ midIdx i := by
  intro h
  have hv := congrArg Fin.val h
  cases b <;> simp [branchIdx, midIdx] at hv
  omega

private def order {s : ℕ} (flip : Bool) (i : Fin s) := if flip then i.rev else i

private theorem order_inj {s : ℕ} (flip : Bool) : Function.Injective (order (s := s) flip) := by
  cases flip
  · exact Function.injective_id
  · exact Fin.rev_injective

/-- Position in the *full* sequence, for chain position `j` read in placement order. -/
private def chainPos (s : ℕ) (flip : Bool) (j : ℕ) (hj : j ≤ s+1) : Pos s :=
  ⟨if flip then s+2-j else j+1, by split <;> omega⟩

private theorem chainPos_zero (s : ℕ) (flip : Bool) : chainPos s flip 0 (by omega) = branchIdx s flip := by
  cases flip <;> rfl

private theorem chainPos_end (s : ℕ) (flip : Bool) :
    chainPos s flip (s+1) le_rfl = branchIdx s (!flip) := by
  cases flip <;> apply Fin.ext <;> simp [chainPos, branchIdx]

private theorem chainPos_mid {s : ℕ} (flip : Bool) (i : Fin s) :
    chainPos s flip (i.val+1) (by omega) = midIdx (order flip i) := by
  cases flip <;> apply Fin.ext <;> simp [chainPos, midIdx, order, Fin.val_rev]
  omega

private theorem chainPos_adj {V : Type} {G : SimpleGraph V} {s : ℕ} {p : Full V s}
    (h : IsPath G p) (flip : Bool) (j : ℕ) (hj : j < s+1) :
    G.Adj (p (chainPos s flip j hj.le)) (p (chainPos s flip (j+1) hj)) := by
  cases flip
  · exact h.2 ⟨j+1, by omega⟩
  · let i : Fin (s+3) := ⟨s+2-(j+1), by omega⟩
    have hi : i.succ = chainPos s true j hj.le := Fin.ext (by simp [i, chainPos]; omega)
    rw [← hi]
    exact (h.2 i).symm

namespace Packing
variable {V : Type} {G : SimpleGraph V} {s : ℕ} (P : Packing G s)

/-- Read an undirected branch edge, starting on its offered side. -/
private theorem read_edge {x y : P.W} (h : P.graph.Adj x y) :
    ∃ p : ↥P.family, P.vertex x = p.val (branchIdx s (P.color x)) ∧
      P.vertex y = p.val (branchIdx s (!P.color x)) := by
  rcases ((SimpleGraph.fromRel_adj P.dir x y).mp h).2 with ⟨p,rfl,rfl⟩ | ⟨p,rfl,rfl⟩ <;>
    exact ⟨p,rfl,rfl⟩

private theorem label_pin (b : Bool) : P.label (P.pin b) = pinIdx s b := by
  obtain ⟨p,hp⟩ := P.ne
  rw [← P.pinned p hp b, P.labeled p hp _]

/-- A placement in the branch graph lifts to the original host, with its actual pins. -/
theorem lift_of_placed {H : Diagram} (simpH : H.Simple) (placed : Placed H P.graph P.color) : Lift H s G := by
  classical
  obtain ⟨place, hedges, flip, hside⟩ := placed
  let old (x : H.V) := P.vertex (place x)
  have iOld : Function.Injective old := P.vertex_inj.comp place.injective
  have wit (e : H.E) : ∃ p : ↥P.family, old (H.l e) = p.val (branchIdx s flip) ∧
      old (H.r e) = p.val (branchIdx s (!flip)) := by
    have h := P.read_edge (hedges e)
    simpa only [hside, H.side_l, Bool.false_xor, old] using h
  choose tr hL hR using wit
  have iTr : Function.Injective tr := by
    intro e f hef
    apply simpH
    apply Prod.ext <;> apply iOld
    · rw [hL e, hL f, hef]
    · rw [hR e, hR f, hef]
  let apex (b : Bool) := P.pin (xor b flip)
  let middle (t : H.E × Fin s) := (tr t.1).val (midIdx (order flip t.2))
  let send : LiftV H s → V := Sum.elim apex (Sum.elim old middle)
  have hA (b) : P.label (apex b) = pinIdx s (xor b flip) := P.label_pin _
  have hO (v) : P.label (old v) = branchIdx s (P.color (place v)) := P.label_vertex _
  have hM (t) : P.label (middle t) = midIdx (order flip t.2) := P.labeled _ (tr t.1).property _
  have sep {x y : V} {i j : Pos s} (hx : P.label x = i) (hy : P.label y = j) (hn : i ≠ j) : x ≠ y :=
    fun he => hn (hx.symm.trans ((congrArg P.label he).trans hy))
  have iA : Function.Injective apex := by
    intro a b h
    exact Bool.xor_left_inj.mp (pinIdx_inj _ ((hA a).symm.trans ((congrArg P.label h).trans (hA b))))
  have iM : Function.Injective middle := by
    rintro ⟨e,i⟩ ⟨f,j⟩ h
    obtain ⟨he,hij⟩ := P.mid_inj _ (tr e).property _ (tr f).property (order flip i) (order flip j) h
    exact Prod.ext (iTr (Subtype.ext he)) (order_inj _ hij)
  have isend : Function.Injective send := by
    apply iA.sumElim
    · exact iOld.sumElim iM (fun v t => sep (hO v) (hM t) (branch_ne_mid _ _))
    · intro b x
      cases x with
      | inl v => exact sep (hA b) (hO v) (pin_ne_branch _ _ _)
      | inr t => exact sep (hA b) (hM t) (pin_ne_mid _ _)
  refine ⟨⟨send,isend⟩, ?_, ?_⟩
  · intro x
    change G.Adj (P.pin (xor (H.side x) flip)) (P.vertex (place x))
    rw [← hside x]
    exact P.pin_adj_vertex _
  · have atChain (e : H.E) (j : ℕ) (hj : j ≤ s+1) :
        send (chainAt H s e j) = (tr e).val (chainPos s flip j hj) := by
      cases j with
      | zero => simpa [chainAt, send, chainPos_zero] using hL e
      | succ j =>
        by_cases h : j < s
        · have hs : j+1 ≤ s := h
          simp only [chainAt, Nat.succ_ne_zero, ↓reduceDIte, hs]
          change (tr e).val (midIdx (order flip ⟨j, h⟩)) = _
          exact congrArg (tr e).val (chainPos_mid flip ⟨j,h⟩).symm
        · have he : j = s := by omega
          subst j
          simpa [chainAt, send, chainPos_end] using hR e
    intro e j hj
    change G.Adj (send _) (send _)
    rw [atChain e j hj.le, atChain e (j+1) hj]
    exact chainPos_adj (P.isPath _ (tr e).property) flip j hj

end Packing
end E571.Light
