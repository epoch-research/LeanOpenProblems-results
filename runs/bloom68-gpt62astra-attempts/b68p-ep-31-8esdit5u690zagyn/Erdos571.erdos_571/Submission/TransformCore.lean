import Submission.TransformPattern

/-! # The component invariant for iteration

We do not assume that isolated roots disappear. All private vertices must
lie in one component. Since every edge touches a private vertex, this also
places the whole support in that component. Old isolated roots and unused
hubs may stay outside it. -/
namespace Erdos571.Work.Pattern
open SimpleGraph Stretch

variable (P : Pattern) {t : ℕ}

/-- One component contains every private vertex of the power. -/
def HasCore (t : ℕ) : Prop :=
  ∃ r : P.V t, ∀ (j : Fin t) (a : P.A), (P.graph t).Reachable r (.inr (j,a))

theorem hasCore_of_connected (h : (P.graph t).Connected) : P.HasCore t := by
  obtain ⟨r⟩ := h.nonempty
  exact ⟨r,fun _ _ => h.preconnected ..⟩

/-- Both ends of every edge are reachable from the same witness. -/
theorem reachable_ends {r : P.V t}
    (hr : ∀ j a, (P.graph t).Reachable r (.inr (j,a))) (j : Fin t) (i : P.E) :
    (P.graph t).Reachable r (P.loc j (P.x i)) ∧ (P.graph t).Reachable r (P.loc j (P.y i)) := by
  have hxy := (P.graph_edge j i).reachable
  rcases P.touch i with ⟨a,ha⟩ | ⟨a,ha⟩
  · have h : (P.graph t).Reachable r (P.loc j (P.x i)) := ha ▸ hr j a
    exact ⟨h,h.trans hxy⟩
  · have h : (P.graph t).Reachable r (P.loc j (P.y i)) := ha ▸ hr j a
    exact ⟨h.trans hxy.symm,h⟩

theorem HasCore.spans_support {P : Pattern} (h : P.HasCore t) :
    ∃ r, ∀ v ∈ (P.graph t).support, (P.graph t).Reachable r v := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,?_⟩
  rintro v ⟨u,j,i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact (P.reachable_ends hr j i).1
  · exact (P.reachable_ends hr j i).2

variable (k : ℕ)

/-- Consecutive points of each labelled subdivision are adjacent. -/
theorem transform_step_adj (j : Fin t) (i : P.E) (d : Fin (k+1)) : ((P.transform k).graph t).Adj
    ((P.transform k).loc j (node i d.castSucc)) ((P.transform k).loc j (node i d.succ)) :=
  P.transform_adj_iff.mpr ⟨j,.inl (i,d),Or.inl ⟨rfl,rfl⟩⟩

theorem transform_spoke_adj (j : Fin t) (a : P.A) : ((P.transform k).graph t).Adj
    (.inl (.inr (P.color (.inr a)))) (.inr (j,.inl a)) :=
  P.transform_adj_iff.mpr ⟨j,.inr a,Or.inl ⟨rfl,rfl⟩⟩

theorem transform_reachable_node (j : Fin t) (i : P.E) (p : Fin (k+2)) :
    ((P.transform k).graph t).Reachable (oldVertex P (P.loc j (P.x i))) ((P.transform k).loc j (node i p)) := by
  induction p using Fin.induction with
  | zero => simp
  | succ d ih => exact ih.trans (P.transform_step_adj k j i d).reachable

theorem transform_reachable_old {a b : P.V t} (h : (P.graph t).Reachable a b) :
    ((P.transform k).graph t).Reachable (oldVertex P a) (oldVertex P b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons he _ ih =>
    apply Reachable.trans _ ih
    obtain ⟨j,i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := he
    · simpa using P.transform_reachable_node k j i (Fin.last (k+1))
    · simpa using (P.transform_reachable_node k j i (Fin.last (k+1))).symm

/-- The common-component invariant survives each two-hub transform at the
same power, including `t=0` and the unsubdivided case `k=0`. -/
theorem HasCore.transform {P : Pattern} (h : P.HasCore t) (k : ℕ) : (P.transform k).HasCore t := by
  obtain ⟨r,hr⟩ := h
  refine ⟨oldVertex P r,?_⟩
  rintro j (a|⟨i,m⟩)
  · exact P.transform_reachable_old k (hr j a)
  · apply (P.transform_reachable_old k (P.reachable_ends hr j i).1).trans
    simpa only [node_mid,middle,loc] using P.transform_reachable_node k j i m.castSucc.succ

/-- One edge rooted at its false endpoint. Its powers are stars. -/
def rootedEdge : Pattern where
  R := Unit
  A := Unit
  E := Unit
  color := Sum.isRight
  x _ := .inl ()
  y _ := .inr ()
  hx _ := rfl
  hy _ := rfl
  inj := fun _ _ _ => Subsingleton.elim ..
  touch _ := Or.inr ⟨(),rfl⟩

@[simp] theorem rootedEdge_hasCore (t : ℕ) : rootedEdge.HasCore t := by
  refine ⟨.inl (),?_⟩
  rintro j ⟨⟩
  exact (rootedEdge.graph_edge j ()).reachable

end Erdos571.Work.Pattern
