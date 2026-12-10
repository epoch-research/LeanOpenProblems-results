import Submission.IterAtom

/-! The canonical inclusion of powers after a rooted iteration, including its colors. -/
namespace E571.Iter
noncomputable section
open Function SimpleGraph

/-- One indexed old block in the expansion of the old power. Both apices and the
old roots are fixed; the block index belongs on the edge too, not just on the vertex. -/
def armQ (A : Atom) (k : ℕ) {p : ℕ} (i : Fin p) : (single A).QV k → (power A p).QV k
  | .inl s => .inl s
  | .inr (.inl v) => .inr (.inl (A.liftV i v))
  | .inr (.inr (e,j)) => .inr (.inr ((i,e),j))

private def armEdge (A : Atom) (k : ℕ) {p : ℕ} (i : Fin p) : (single A).QE k → (power A p).QE k
  | .inl v => .inl (A.liftV i v)
  | .inr (e,j) => .inr ((i,e),j)

private lemma arm_pos (A : Atom) (k : ℕ) {p : ℕ} (i : Fin p) (e : Fin A.b) (t : ℕ) :
    armQ A k i ((single A).pos k e t) = (power A p).pos k (i,e) t := by
  unfold Pattern.pos; split_ifs <;> rfl

private lemma arm_from (A : Atom) (k : ℕ) {p : ℕ} (i : Fin p) (u : (single A).QE k) :
    armQ A k i ((single A).qfrom k u) = (power A p).qfrom k (armEdge A k i u) := by
  rcases u with v|⟨e,j⟩
  · change Sum.inl (A.side v) = Sum.inl (A.side (project A (A.liftV i v))); rw [project_lift]
  · exact arm_pos A k i e j

private lemma arm_to (A : Atom) (k : ℕ) {p : ℕ} (i : Fin p) (u : (single A).QE k) :
    armQ A k i ((single A).qto k u) = (power A p).qto k (armEdge A k i u) := by
  rcases u with v|⟨e,j⟩
  · rfl
  · exact arm_pos A k i e (j+1)

private lemma arm_adj (A : Atom) (k : ℕ) {p : ℕ} (i : Fin p) {x z : (single A).QV k}
    (hh : ((single A).qgraph k).Adj x z) : ((power A p).qgraph k).Adj (armQ A k i x) (armQ A k i z) := by
  obtain ⟨_,⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩⟩ := (fromRel_adj ..).mp hh <;> rw [arm_from,arm_to]
  · exact qadj _ _ _
  · exact (qadj _ _ _).symm

lemma arm_color (A : Atom) (k : ℕ) {p : ℕ} (i : Fin p) (x : (single A).QV k) :
    qcolor (power A p) k (armQ A k i x) = qcolor (single A) k x := by
  rcases x with s|v|⟨e,j⟩
  · rfl
  · change oldColor k (A.side (project A (A.liftV i v))) = oldColor k (A.side v); rw [project_lift]
  · rfl

private def shuffle (A : Atom) (k p : ℕ) : Roots A ⊕ (Fin p × Private A k) ≃ (power A p).QV k where
  toFun
    | .inl (.inl s) => .inl s
    | .inl (.inr r) => .inr (.inl (.inl r))
    | .inr (i,.inl v) => .inr (.inl (.inr (i,v)))
    | .inr (i,.inr (e,j)) => .inr (.inr ((i,e),j))
  invFun
    | .inl s => .inl (.inl s)
    | .inr (.inl (.inl r)) => .inl (.inr r)
    | .inr (.inl (.inr (i,v))) => .inr (i,.inl v)
    | .inr (.inr ((i,e),j)) => .inr (i,.inr (e,j))
  left_inv := by rintro ((s|r)|⟨i,v|⟨e,j⟩⟩) <;> rfl
  right_inv := by rintro (s|(r|⟨i,v⟩)|⟨⟨i,e⟩,j⟩) <;> rfl

/-- There are no lost vertices, even for an unused apex. Only some apex edges are lost. -/
def embedV (A : Atom) (k p : ℕ) : (step A k).PV p ≃ (power A p).QV k :=
  (Equiv.sumCongr (rootCode A).symm (Equiv.prodCongr (Equiv.refl (Fin p)) (privCode A k).symm)).trans
    (shuffle A k p)

lemma embed_lift (A : Atom) (k : ℕ) {p : ℕ} (i : Fin p) (x : (single A).QV k) :
    embedV A k p ((step A k).liftV i (pack A k x)) = armQ A k i x := by
  rcases x with s|(r|v)|⟨e,j⟩
  · change shuffle A k p (.inl ((rootCode A).symm (rootCode A (.inl s)))) = _
    rw [Equiv.symm_apply_apply]; rfl
  · change shuffle A k p (.inl ((rootCode A).symm (rootCode A (.inr r)))) = _
    rw [Equiv.symm_apply_apply]; rfl
  · change shuffle A k p (.inr (i,(privCode A k).symm (privCode A k (.inl v)))) = _
    rw [Equiv.symm_apply_apply]; rfl
  · change shuffle A k p (.inr (i,(privCode A k).symm (privCode A k (.inr (e,j))))) = _
    rw [Equiv.symm_apply_apply]; rfl

/-- Copy of the new labelled power in the full expansion of the old labelled power. -/
def stepCopy (A : Atom) (k p : ℕ) : Copy (power (step A k) p).graph ((power A p).qgraph k) := by
  refine ⟨⟨embedV A k p,?_⟩,(embedV A k p).injective⟩
  have edge (i : Fin p) (u : Fin (step A k).b) :
      ((power A p).qgraph k).Adj
        (embedV A k p ((step A k).liftV i ((step A k).src u)))
        (embedV A k p ((step A k).liftV i ((step A k).dst u))) := by
    change ((power A p).qgraph k).Adj
      (embedV A k p ((step A k).liftV i (pack A k (front (single A) k (stepEdge A k u)))))
      (embedV A k p ((step A k).liftV i (pack A k (back (single A) k (stepEdge A k u)))))
    rw [embed_lift,embed_lift]; exact arm_adj A k i (front_adj_back _ _ _)
  intro x z hh
  obtain ⟨_,⟨⟨i,u⟩,rfl,rfl⟩|⟨⟨i,u⟩,rfl,rfl⟩⟩ := (fromRel_adj ..).mp hh
  · exact edge i u
  · exact (edge i u).symm

lemma stepCopy_color (A : Atom) (k : ℕ) {p : ℕ} (hp : 0 < p) (v : (step A k).PV p) :
    qcolor (power A p) k (stepCopy A k p v) = (power (step A k) p).side v := by
  have aux (i : Fin p) (x : (single A).QV k) :
      qcolor (power A p) k (embedV A k p ((step A k).liftV i (pack A k x))) =
      (step A k).side (project _ ((step A k).liftV i (pack A k x))) := by
    rw [embed_lift,arm_color,project_lift]
    change _ = qcolor (single A) k ((pack A k).symm (pack A k x)); rw [Equiv.symm_apply_apply]
  have all_lifts (i : Fin p) (w : AV (step A k)) := aux i ((pack A k).symm w)
  simp only [Equiv.apply_symm_apply] at all_lifts
  rcases v with r|⟨i,v⟩
  · exact all_lifts ⟨0,hp⟩ (.inl r)
  · exact all_lifts i (.inr v)

end
end E571.Iter
