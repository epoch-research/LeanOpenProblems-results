import Submission.E571.ConstructGlue

/-! Connectivity and edge existence through substitution. -/
namespace E571.Construct
open SimpleGraph

/-- Every prefix of a replacement path is reachable from its old source. -/
lemma reachable_node (P : Pattern) (k : ℕ) (e : P.E) (i : Fin (k+1)) :
    (patch P k).graph.Reachable (old (P.a e)) (node P k e i) := by
  induction i using Fin.induction with
  | zero => rw [node_zero]; exact .rfl
  | succ j ih => exact ih.trans (patch_adj_raw P k (.inr (e,j))).reachable

/-- Even if the old graph was disconnected, one old edge suffices: it joins the two pins'
neighborhoods, and every old vertex has a spoke to its own pin. -/
theorem patch_connected (P : Pattern) {k : ℕ} (hk : 1 ≤ k) (he : Nonempty P.E) :
    (patch P k).graph.Connected := by
  obtain ⟨e⟩ := he
  have spoke (v : P.V) : (patch P k).graph.Reachable (pin P k (P.side v)) (old v) :=
    (patch_adj_raw P k (.inl v)).reachable
  have across := reachable_node P k e (Fin.last k)
  rw [node_last P hk] at across
  have src := spoke (P.a e)
  have dst := spoke (P.b e)
  rw [P.side_a] at src; rw [P.side_b] at dst
  have pins (s : Bool) : (patch P k).graph.Reachable (pin P k false) (pin P k s) := by
    cases s
    · exact .rfl
    · exact (src.trans across).trans dst.symm
  have oldReach (v : P.V) := (pins _).trans (spoke v)
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨pin P k false,?_⟩
  rintro (v|(s|⟨f,j⟩))
  · exact oldReach v
  · exact pins s
  · simpa only [node_middle P k f j] using
      (oldReach _).trans (reachable_node P k f ⟨j.val+1,by omega⟩)

/-- For positive subdivision length the glued power is connected whenever the old power has a
named edge. No hypothesis on the number of slices or old connectivity is required. -/
theorem subst_power_connected {R : Rooted} {k t : ℕ} (hk : 1 ≤ k) (he : Nonempty (R.power t).E) :
    ((subst R k).power t).graph.Connected :=
  (powerIso R k t).connected_iff.2 (patch_connected _ hk he)

/-- A spoke already supplies a named edge of the new power. -/
theorem subst_power_edge {R : Rooted} {k t : ℕ} (he : Nonempty (R.power t).E) :
    Nonempty ((subst R k).power t).E :=
  he.elim fun e => ⟨edgeEquiv R k t (.inl ((R.power t).a e))⟩

lemma hasEdge_iff (P : Pattern) : Nonempty P.E ↔ ∃ u v, P.graph.Adj u v := by
  constructor
  · rintro ⟨e⟩; exact ⟨_,_,e,Or.inl ⟨rfl,rfl⟩⟩
  · rintro ⟨_,_,e,_⟩; exact ⟨e⟩

lemma power_edge_of_edge {R : Rooted} {t : ℕ} (ht : 0 < t) (he : Nonempty R.P.E) :
    Nonempty (R.power t).E := by
  obtain ⟨e⟩ := he
  exact ⟨⟨e,⟨0, by cases R.coreEdge e <;> simp [ht]⟩⟩⟩

end E571.Construct
