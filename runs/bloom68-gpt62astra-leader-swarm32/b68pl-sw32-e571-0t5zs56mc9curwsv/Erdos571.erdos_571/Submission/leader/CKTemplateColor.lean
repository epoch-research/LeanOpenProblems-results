import Submission.CKTemplateDef

/-! Coloring and connectedness of mixed anchored subdivisions. -/
open SimpleGraph
namespace Erdos571.CK
variable {R I : Type*} (T : SimpleGraph (R ⊕ I)) (c : R ⊕ I → Bool) (l : ℕ)

/-- On vertices of the original graph, the coloration is unchanged for odd
path length and identically `false` for even path length. Each subdivision
vertex is colored by the parity of its distance from the old left endpoint. -/
def transColor : CV T c l → Bool
  | .inl (.inl r) => c (.inl r) && decide ((l+1)%2=1)
  | .inl (.inr s) => !(s.1 && decide ((l+1)%2=1))
  | .inr (.inl i) => c (.inr i) && decide ((l+1)%2=1)
  | .inr (.inr (_,j)) => decide ((j.val+1)%2=1)

@[simp] theorem transColor_old (x) : transColor T c l (old T c l x) =
    (c x && decide ((l+1)%2=1)) := by cases x <;> rfl

@[simp] theorem transColor_anchor (s) : transColor T c l (anchor T c l s) =
    !(s.1 && decide ((l+1)%2=1)) := rfl

@[simp] theorem transColor_subv (e) (i) : transColor T c l (subv T c l e i) =
    decide ((i.val+1)%2=1) := rfl

@[simp] theorem transColor_chain (e : OE T c) (i : Fin (l+2)) :
    transColor T c l (chain T c l e i) = decide (i.val%2=1) := by
  induction i using Fin.cases with
  | zero => simp [e.2.2.1]
  | succ j =>
    induction j using Fin.lastCases with
    | last => simp [e.2.2.2]
    | cast i => simp

theorem transColor_proper {x y} (h : (transform T c l).Adj x y) :
    transColor T c l x ≠ transColor T c l y := by
  obtain ⟨z,hz⟩ := (transform_adj T c l).mp h
  rcases z with ⟨e,j⟩ | i
  · change s(chain T c l e j.castSucc, chain T c l e j.succ) = s(x,y) at hz
    rcases Sym2.eq_iff.mp hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp <;> omega
  · change s(old T c l (.inr i), anchor T c l (sideOf c i)) = s(x,y) at hz
    rcases Sym2.eq_iff.mp hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [transColor_old, transColor_anchor] <;> simp [sideOf] <;> grind

private theorem chain_reach (e : OE T c) (j : Fin (l+2)) :
    (transform T c l).Reachable (chain T c l e 0) (chain T c l e j) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => exact ih.trans (adj_chain T c l e j).reachable

theorem transform_connected (hc : ∀ {x y}, T.Adj x y → c x ≠ c y)
    (h : T.Connected) : (transform T c l).Connected := by
  let H := transform T c l
  have hLR {a b} (hadj : T.Adj a b) (ha : c a = false) (hb : c b = true) :
      H.Reachable (old T c l a) (old T c l b) := by
    let e : OE T c := ⟨(a,b),hadj,ha,hb⟩
    simpa [e, H] using chain_reach T c l e (Fin.last (l+1))
  have hadj {a b} (hab : T.Adj a b) : H.Reachable (old T c l a) (old T c l b) := by
    have hne := hc hab
    cases ha : c a <;> cases hb : c b
    all_goals first | exact hLR hab ha hb | exact (hLR hab.symm hb ha).symm | simp_all
  have hreach (a b) : H.Reachable (old T c l a) (old T c l b) := by
    obtain ⟨p⟩ := h.preconnected a b
    induction p with
    | nil => rfl
    | cons hab w ih => exact (hadj hab).trans ih
  obtain ⟨a⟩ := h.nonempty
  refine (connected_iff_exists_forall_reachable _).mpr ⟨old T c l a, fun w => ?_⟩
  rcases w with (r|s)|(i|⟨e,j⟩)
  · exact hreach a (.inl r)
  · obtain ⟨i,hi⟩ := s.2
    have hs : sideOf c i = s := Subtype.ext hi
    exact (hreach a (.inr i)).trans (hs ▸ (adj_anchor T c l i).reachable)
  · exact hreach a (.inr i)
  · apply (hreach a e.1.1).trans
    simpa [subv, H] using chain_reach T c l e j.castSucc.succ

end Erdos571.CK
