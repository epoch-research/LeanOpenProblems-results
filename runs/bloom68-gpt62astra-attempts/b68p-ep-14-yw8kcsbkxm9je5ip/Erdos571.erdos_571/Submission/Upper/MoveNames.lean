import Submission.Upper.MoveGap

/-! Root names in a move. The old labelling is not assumed to be the product
of any particular sequence of cuts; the `Legal` invariant alone suffices. -/

namespace Erdos571.Hub.Mark.Transition
open Finset
variable {h k : ℕ} {a : Hubs h → ℕ} {M C : Finset (Hubs h)} {B : Interval h}
variable {lab : Root a → Role a k} {hk : 2 ≤ k}

def cutLab (B : Interval h) (hk : 2 ≤ k) : Root a → Role a k := Sum.elim (B.shortName hk) B.termName

def updateLab (B : Interval h) (hk : 2 ≤ k) (C : Finset (Hubs h)) (lab : Root a → Role a k) (r : Root a) :=
  if home r ∈ C then cutLab B hk r else lab r

def labelSlot (B : Interval h) : (r : Root a) → home r ∈ B.inside → B.Label a
  | .inl i, hi => .inl ⟨i,hi⟩
  | .inr t, ht => .inr ⟨t,B.mem_terms.mpr ht⟩

def rootOf (B : Interval h) : B.Label a → Root a := Sum.elim (.inl ·.val) (.inr ·.val)

@[simp] theorem rootOf_slot (r : Root a) (hr : home r ∈ B.inside) : rootOf B (labelSlot B r hr) = r := by
  cases r <;> rfl

theorem name_slot (r : Root a) (hr : home r ∈ B.inside) : B.labelName hk (labelSlot B r hr) = cutLab B hk r := by
  cases r <;> rfl

abbrev ShortOK (M : Finset (Hubs h)) (i : Hubs h) (v : Role a k) := v = Hub.short i ∨
  ∃ (e : Fin h) (j : Fin (k-1)), (i = e.castSucc ∨ i = e.succ) ∧ e.castSucc ∈ M ∧ e.succ ∈ M ∧ v = mid (.inl e) j
abbrev TermOK (M : Finset (Hubs h)) (t : Term a) (v : Role a k) := v = terminal t ∨
  ∃ e : Fin h, t.1 = e.castSucc ∧ t.2.val = 0 ∧ e.castSucc ∈ M ∧ e.succ ∈ M ∧ v = hub e.succ

theorem cut_short (g : Gap M B) (i : Hubs h) (hc : i ∈ C) : ShortOK (M ∪ C) i (B.shortName (a:=a) hk i) := by
  have cases' : B.shortName (a:=a) hk i = Hub.short i ∨ ∃ l j, B.shortName (a:=a) hk i = mid l j := by
    unfold Interval.shortName; split
    · exact Or.inr ⟨_,_,rfl⟩
    · split
      · exact Or.inr ⟨_,_,rfl⟩
      · exact Or.inl rfl
  rcases cases' with hor|⟨l,j,he⟩; exact Or.inl hor
  rcases B.short_mid_origin hk he with ⟨p,hi,rfl,hj⟩|⟨p,_,hi,rfl,hj⟩
  · have hs := hi.trans (B.succ_leftEdge p).symm
    exact Or.inr ⟨_,_,Or.inr hs,mem_union_left _ (g.onLeft p), mem_union_right _ (hs ▸ hc), he⟩
  · have hs := hi.trans (B.castSucc_rightEdge p).symm
    exact Or.inr ⟨_,_,Or.inl hs,mem_union_right _ (hs ▸ hc), mem_union_left _ (g.onRight p), he⟩

theorem cut_term (g : Gap M B) (t : Term a) (hc : t.1 ∈ C) : TermOK (M ∪ C) t (B.termName (k:=k) t) := by
  by_cases p : B.switched t
  · let e := B.rightEdge p.1.2.1
    have hs : t.1 = e.castSucc := p.2.1
    exact Or.inr ⟨e,hs,p.2.2,mem_union_right _ (hs ▸ hc),mem_union_left _ (g.onRight _),B.termName_borrowed p⟩
  · exact Or.inl (B.termName_true p)

theorem old_original (L : Legal M lab) {r : Root a} (hn : home r ∉ M) : lab r = .inl r := by
  rcases r with i|t
  · rcases L.shorts i with ho|⟨e,j,hi,h₀,h₁,_⟩; exact ho
    exact False.elim (hn (hi.elim (fun he ↦ he ▸ h₀) (fun he ↦ he ▸ h₁)))
  · rcases L.terms t with ho|⟨e,hi,_,h₀,_,_⟩; exact ho
    exact False.elim (hn (show t.1 ∈ M from hi ▸ h₀))

theorem old_core (L : Legal M lab) {s : Root a} {e : Fin h} {j : Fin (k-1)} (he : lab s = mid (.inl e) j) :
    e.castSucc ∈ M ∧ e.succ ∈ M := by
  rcases s with i|t
  · rcases L.shorts i with ho|⟨f,b,_,h₀,h₁,hf⟩
    · rw [ho] at he; cases he
    · have eq := Sum.inr.inj (Sum.inr.inj (hf.symm.trans he))
      obtain rfl : f = e := Sum.inl.inj (congrArg Prod.fst eq)
      exact ⟨h₀,h₁⟩
  · rcases L.terms t with ho|⟨f,_,_,_,_,ho⟩ <;> rw [ho] at he <;> cases he

/-- Inverting an old hub credit recovers its terminal, including the zero index. -/
theorem old_borrower (L : Legal M lab) {s : Root a} {y : Hubs h} (he : lab s = hub y) :
    ∃ (u : Term a) (e : Fin h), s = .inr u ∧ u.1 = e.castSucc ∧ u.2.val = 0 ∧
      e.succ = y ∧ e.castSucc ∈ M ∧ e.succ ∈ M := by
  rcases s with i|u
  · rcases L.shorts i with ho|⟨e,j,_,_,_,ho⟩ <;> rw [ho] at he <;> cases he
  · rcases L.terms u with ho|⟨e,hi,hz,h₀,h₁,hb⟩
    · rw [ho] at he; cases he
    · exact ⟨u,e,rfl,hi,hz,Sum.inl.inj (Sum.inr.inj (hb.symm.trans he)),h₀,h₁⟩

/-- An old credit at the very same far hub is necessarily the same terminal.
The history invariant puts its owner immediately to the left, with index zero;
it can therefore be read back as a borrower in this cut as well. -/
theorem eq_borrower (L : Legal M lab) {s : Root a} {t : Term a} (p : B.switched t)
    (he : lab s = B.termName t) : s = .inr t := by
  obtain ⟨u,e,rfl,hi,hz,hy,_,_⟩ := old_borrower L (he.trans (B.termName_borrowed p))
  obtain rfl : e = B.rightEdge p.1.2.1 := Fin.succ_injective _ hy
  have q : B.switched u := ⟨p.1,hi,hz⟩
  exact congrArg Sum.inr (B.same_borrower (k:=k) (B.termName_borrowed q) (B.termName_borrowed p))

/-- Comparing a newly chosen label with any old one, not merely the marked
part of the old labelling. -/
theorem cut_eq_old (g : Gap M B) (sub : C ⊆ B.inside) (L : Legal M lab) {r s : Root a}
    (hc : home r ∈ C) (he : cutLab B hk r = lab s) : r = s := by
  have hn := g.unmarked (sub hc)
  have keep (ho : cutLab B hk r = .inl r) : r = s := L.inj ((old_original L hn).trans (ho.symm.trans he))
  rcases r with i|t
  · rcases cut_short (a:=a) (hk:=hk) g i hc with ho|⟨e,j,hi,_,_,hm⟩
    · exact keep ho
    · obtain ⟨h₀,h₁⟩ := old_core L (he.symm.trans hm)
      exact False.elim (hn (show i ∈ M from hi.elim (fun eq ↦ eq ▸ h₀) (fun eq ↦ eq ▸ h₁)))
  · by_cases p : B.switched t
    · exact (eq_borrower L p he.symm).symm
    · exact keep (B.termName_true p)

theorem update_injective (g : Gap M B) (sub : C ⊆ B.inside) (L : Legal M lab) :
    Function.Injective (updateLab B hk C lab) := by
  intro r s he
  by_cases hr : home r ∈ C <;> by_cases hs : home s ∈ C <;> simp only [updateLab,hr,hs,if_true,if_false] at he
  · have hi := B.labelName_injective hk (((name_slot r (sub hr)).trans he).trans (name_slot s (sub hs)).symm)
    simpa only [rootOf_slot] using congrArg (rootOf B) hi
  · exact cut_eq_old g sub L hr he
  · exact (cut_eq_old g sub L hs he.symm).symm
  · exact L.inj he

theorem update_legal (g : Gap M B) (sub : C ⊆ B.inside) (L : Legal M lab) : Legal (M ∪ C) (updateLab B hk C lab) := by
  refine ⟨update_injective g sub L,?_,?_⟩
  · intro i; by_cases hc : i ∈ C
    · change ShortOK _ i (if i ∈ C then _ else _); rw [if_pos hc]
      exact cut_short g i hc
    · change ShortOK _ i (if i ∈ C then _ else _); rw [if_neg hc]
      rcases L.shorts i with ho|⟨e,j,hi,h₀,h₁,he⟩; exact Or.inl ho
      exact Or.inr ⟨e,j,hi,mem_union_left _ h₀,mem_union_left _ h₁,he⟩
  · intro t; by_cases hc : t.1 ∈ C
    · change TermOK _ t (if t.1 ∈ C then _ else _); rw [if_pos hc]
      exact cut_term g t hc
    · change TermOK _ t (if t.1 ∈ C then _ else _); rw [if_neg hc]
      rcases L.terms t with ho|⟨e,hi,hz,h₀,h₁,he⟩; exact Or.inl ho
      exact Or.inr ⟨e,hi,hz,mem_union_left _ h₀,mem_union_left _ h₁,he⟩

/-- Old leaves lie wholly in the frozen caps, including switched leaves. For
an old short mid the *left endpoint* of its physical edge is already marked. -/
theorem old_in_caps (g : Gap M B) (L : Legal M lab) {r : Root a} (hm : home r ∈ M) :
    lab r ∈ B.leftCap ∨ lab r ∈ B.rightCap := by
  rcases r with i|t
  · rcases L.shorts i with he|⟨e,j,_,h₀,_,he⟩ <;> rw [he]
    · exact g.outside hm
    · exact (g.outside h₀).imp_right Or.inl
  · rcases L.terms t with he|⟨e,_,_,_,h₁,he⟩ <;> rw [he]
    · exact g.outside hm
    · exact g.outside h₁

theorem update_frozen (g : Gap M B) (sub : C ⊆ B.inside) (L : Legal M lab) {r : Root a}
    (hu : home r ∈ M ∪ C) : updateLab B hk C lab r ∈ B.frozen hk := by
  apply (B.mem_frozen hk).mpr
  by_cases hc : home r ∈ C
  · rw [updateLab,if_pos hc]; exact Or.inl ((B.mem_roots hk).mpr ⟨_,name_slot r (sub hc)⟩)
  · rw [updateLab,if_neg hc]; exact Or.inr (old_in_caps g L ((mem_union.mp hu).resolve_right hc))

/-- A physical hub name used by any updated root is an *old* marked hub,
never an unmarked hub or one just now becoming private. -/
theorem update_hit_hub (g : Gap M B) (L : Legal M lab) {r : Root a} {i : Hubs h}
    (he : updateLab B hk C lab r = hub i) : i ∈ M := by
  by_cases hc : home r ∈ C
  · rw [updateLab,if_pos hc] at he
    rcases r with y|t
    · exact False.elim (B.short_ne_hub hk y i he)
    · have p := (B.borrowed_from_left he).1
      have eq := Sum.inl.inj (Sum.inr.inj ((B.termName_borrowed (k:=k) p).symm.trans he))
      exact eq ▸ g.onRight p.1.2.1
  · rw [updateLab,if_neg hc] at he
    obtain ⟨u,e,_,_,_,hy,_,h₁⟩ := old_borrower L he
    exact hy ▸ h₁

end Erdos571.Hub.Mark.Transition
