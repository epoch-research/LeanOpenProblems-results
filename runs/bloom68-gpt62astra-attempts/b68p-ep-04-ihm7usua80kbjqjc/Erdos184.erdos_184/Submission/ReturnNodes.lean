import Submission.Itinerary

/-! The join at a label of an itinerary runs from the previous arrival to the
next departure. At the two external ends it uses the request vertices instead. -/

namespace EG.ReturnConstruction
open SimpleGraph Finset

variable {V I : Type*} [Fintype V] {G : SimpleGraph V} {W S : Finset V} {k : ℕ}
    {R : Routers G W S k} {B : Bridges R} {a b : I → V}
    (D : Blueprint B a b)

abbrev Node := Σ i, Fin (D.steps i + 1)
abbrev Crossing := Σ i, Fin (D.steps i)

abbrev edge (p : Crossing D) := s(D.x p.1 p.2, D.y p.1 p.2)

def src (p : Node D) : V := Fin.cases (a p.1) (D.y p.1) p.2

def dst (p : Node D) : V := Fin.lastCases (b p.1) (D.x p.1) p.2

@[simp] theorem src_zero (i : I) : src D ⟨i, 0⟩ = a i := rfl

@[simp] theorem src_succ (i : I) (j : Fin (D.steps i)) : src D ⟨i, j.succ⟩ = D.y i j := rfl

@[simp] theorem dst_last (i : I) : dst D ⟨i, Fin.last _⟩ = b i := by simp [dst]

@[simp] theorem dst_castSucc (i : I) (j : Fin (D.steps i)) : dst D ⟨i, j.castSucc⟩ = D.x i j := by
  simp [dst]

open Classical in
theorem bridge_adj (i : I) (j : Fin (D.steps i)) : G.Adj (D.x i j) (D.y i j) :=
  G.mem_edgeFinset.mp (mem_filter.mp (B.availSub (D.bridge i j))).1

open Classical in
theorem avail_ends {e : Sym2 V} (he : e ∈ B.avail) : ∀ v ∈ e, v ∈ R.T \ B.A :=
  (mem_filter.mp (B.availSub he)).2

open Classical in
/-- Only the initial join can inherit its source from `a`; every other source
is the far end of an available bridge. -/
theorem src_spec (i : I) (t : Fin (D.steps i + 1)) :
    (src D ⟨i, t⟩ = a i ∨ src D ⟨i, t⟩ ∈ R.T \ B.A) ∧ R.label (src D ⟨i, t⟩) = D.lab i t := by
  induction t using Fin.cases with
  | zero => exact ⟨.inl rfl, (D.start i).symm⟩
  | succ j => exact ⟨.inr (avail_ends (D.bridge i j) _ (Sym2.mem_mk_right ..)), D.target i j⟩

open Classical in
/-- Dually the last join ends at `b`, and every earlier join ends at the near
end of its outgoing bridge. -/
theorem dst_spec (i : I) (t : Fin (D.steps i + 1)) :
    (dst D ⟨i, t⟩ = b i ∨ dst D ⟨i, t⟩ ∈ R.T \ B.A) ∧ R.label (dst D ⟨i, t⟩) = D.lab i t := by
  induction t using Fin.lastCases with
  | last => rw [dst_last]; exact ⟨.inl rfl, (D.stop i).symm⟩
  | cast j => rw [dst_castSucc]; exact ⟨.inr (avail_ends (D.bridge i j) _ (Sym2.mem_mk_left ..)), D.source i j⟩

theorem same_label (p : Node D) : R.label (src D p) = R.label (dst D p) :=
  (src_spec D p.1 p.2).2.trans (dst_spec D p.1 p.2).2.symm

variable [Fintype I] (P : Requests B I) (D : Blueprint B P.a P.b)

theorem src_mem (p : Node D) : src D p ∈ R.T := by
  classical
  rcases p with ⟨i, t⟩
  rcases (src_spec D i t).1 with h | h
  · rw [h]; exact B.subT (P.stays i _ (P.walk i).start_mem_support)
  · exact (mem_sdiff.mp h).1

theorem dst_mem (p : Node D) : dst D p ∈ R.T := by
  classical
  rcases p with ⟨i, t⟩
  rcases (dst_spec D i t).1 with h | h
  · rw [h]; exact B.subT (P.stays i _ (P.walk i).end_mem_support)
  · exact (mem_sdiff.mp h).1

end EG.ReturnConstruction
