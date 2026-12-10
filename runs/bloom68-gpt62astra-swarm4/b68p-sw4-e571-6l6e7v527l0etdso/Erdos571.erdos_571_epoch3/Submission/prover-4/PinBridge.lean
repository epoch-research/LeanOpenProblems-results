import Submission.PinPattern
import Submission.PinCore

/-! The ordinary two-pin estimate applies to the edge list of each positive power. -/

namespace Erdos571.PinCore

open LowerTemplate SimpleGraph
open scoped Sym2

variable {r a b : ℕ}

def powerPattern (I : Pattern r a b) (h : ℕ) : TwoPin.Pattern (Node r a h) (Fin h × Fin b) where
  left e := lift e.1 (I.T.left e.2)
  right e := lift e.1 (I.T.right e.2)
  side v := finTwoEquiv.symm (I.color (project v))
  side_left := by intro e; simp [I.left_false]; rfl
  side_right := by intro e; simp [I.right_true]; rfl
  edge_inj := by
    intro u v he
    apply finProdFinEquiv.injective
    apply I.T.edgeList_injective h
    rw [I.T.edgeList_finProdFinEquiv u.1 u.2, I.T.edgeList_finProdFinEquiv v.1 v.2]
    apply Sym2.eq_iff.mpr
    exact Or.inl ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

@[simp] theorem graph_powerPattern (I : Pattern r a b) (h : ℕ) :
    (powerPattern I h).graph = I.T.power h := by
  ext x y
  rw [TwoPin.Pattern.graph_adj, I.T.power_adj]
  constructor
  · rintro (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩) <;> use finProdFinEquiv u
    · exact I.T.edgeList_finProdFinEquiv u.1 u.2
    · exact (I.T.edgeList_finProdFinEquiv u.1 u.2).trans (Sym2.eq_swap)
  · rintro ⟨idx,he⟩
    set u := (finProdFinEquiv (m := h) (n := b)).symm idx with hu
    have he' : s(lift u.1 (I.T.left u.2),lift u.1 (I.T.right u.2)) = s(x,y) := he
    rcases Sym2.eq_iff.mp he' with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inl ⟨u,hl.symm,hr.symm⟩
    · exact Or.inr ⟨u,hl.symm,hr.symm⟩

private def incl {r a b s h : ℕ} : PNode r a b s h ≃ TwoPin.Node (Node r a h) (Fin h × Fin b) s :=
  Equiv.sumCongr finTwoEquiv.symm (Equiv.refl _)

private theorem incl_chain (I : Pattern r a b) (s : ℕ) {h : ℕ} (i : Fin h) (t : Fin b)
    (q : Fin (s+2)) : incl (chain I.T s i t q) = (powerPattern I h).point s (i,t) q := by
  refine Fin.cases ?_ (fun j ↦ ?_) q
  · rw [chain_zero, TwoPin.Pattern.point_zero]; rfl
  · refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · change incl (chain I.T s i t (Fin.last (s+1))) = (powerPattern I h).point s (i,t) (Fin.last (s+1))
      rw [chain_last, TwoPin.Pattern.point_last]; rfl
    · rw [chain_interior, TwoPin.Pattern.point_mid]; rfl

private theorem map_forward (I : Pattern r a b) (s h : ℕ) {x y : PNode r a b s h}
    (hne : x ≠ y) (hh : Forward I s h x y) :
    ((powerPattern I h).pinned s).Adj (incl x) (incl y) := by
  rw [TwoPin.Pattern.pinned, fromRel_adj]
  refine ⟨incl.injective.ne hne, Or.inl ?_⟩
  cases hh with
  | step i t j => exact Or.inr ⟨(i,t),j,incl_chain I s i t j.castSucc,incl_chain I s i t j.succ⟩
  | pole v => exact Or.inl ⟨v,rfl,rfl⟩

/-- Rename the pole enumeration (`Bool` versus `Fin 2`); all chains have the same directed order. -/
theorem full_contained_pinned (I : Pattern r a b) (s h : ℕ) :
    full I s h ⊑ (powerPattern I h).pinned s := by
  refine ⟨⟨⟨incl,?_⟩,incl.injective⟩⟩
  intro x y hxy
  rcases hxy.2 with hxy' | hyx'
  · exact map_forward I s h hxy.1 hxy'
  · exact (map_forward I s h hxy.1.symm hyx').symm

/-- Handoff theorem: a connected edge-indexed ordinary upper yields the precise
operation used by the rooted rational induction. -/
theorem pinEstimate_of_estimate
    (upper : ∀ {U E : Type} [Fintype U] [Fintype E] (p : TwoPin.Pattern U E)
      (s : ℕ) (β : ℝ), 0 ≤ β → β < 1 → p.graph.Connected → Upper p.graph β →
      Upper (p.pinned s) (1/((s:ℝ)+2-β))) : PinEstimate := by
  intro r a b I s h hh β hβ₀ hβ₁ he
  have hc := I.connected h hh
  rw [← graph_powerPattern I h] at he hc
  obtain ⟨C,hC,hb⟩ := upper (powerPattern I h) s β hβ₀ hβ₁ hc he
  exact ⟨C,hC,fun n ↦ (Nat.cast_le (α:=ℝ)).mpr ((full_contained_pinned I s h).extremalNumber_le (n:=n)) |>.trans (hb n)⟩

end Erdos571.PinCore
