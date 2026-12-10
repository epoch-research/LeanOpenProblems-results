import FormalConjecturesUtil

/-! # A rooted-branch induction for masks in a forest -/

namespace Erdos548.MaskInd

open SimpleGraph

variable {W : Type*} [DecidableEq W]

/-- Split a nontrivial finite mask at a prescribed root of an ambient forest. Only the
edge joining the prescribed roots can go between the two pieces (if the mask is disconnected,
the two roots need not actually be adjacent). -/
theorem exists_split (T : SimpleGraph W) (hT : T.IsAcyclic) (S : Finset W) (r : W)
    (hr : r ∈ S) (hn : S ≠ {r}) :
    ∃ (A B : Finset W) (s : W), r ∈ A ∧ s ∈ B ∧ Disjoint A B ∧ A ∪ B = S ∧
      ∀ x ∈ A, ∀ y ∈ B, T.Adj x y → x = r ∧ y = s := by
  classical
  by_cases h : ∃ s ∈ S, T.Adj r s
  · obtain ⟨s, hs, hrs⟩ := h
    let D := T.deleteEdges {s(r,s)}
    let B := S.filter (D.Reachable s)
    let A := S \ B
    have hB : B ⊆ S := Finset.filter_subset _ _
    have hsep : ¬D.Reachable r s := isBridge_iff.mp
      ((isAcyclic_iff_forall_adj_isBridge.mp hT) hrs)
    have hrA : r ∈ A := Finset.mem_sdiff.mpr ⟨hr, fun hbr ↦
      hsep (Finset.mem_filter.mp hbr).2.symm⟩
    have hsB : s ∈ B := Finset.mem_filter.mpr ⟨hs, Reachable.refl _⟩
    refine ⟨A, B, s, hrA, hsB, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hB, ?_⟩
    intro x hx y hy hxy
    have heq : s(x,y) = s(r,s) := by
      by_contra hne
      have ha : D.Adj x y := deleteEdges_adj.mpr ⟨hxy, by simpa using hne⟩
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hx).1, (Finset.mem_filter.mp hy).2.trans ha.symm.reachable⟩)
    rcases Sym2.eq_iff.mp heq with h | ⟨hx',_⟩
    · exact h
    · exact False.elim ((Finset.mem_sdiff.mp hx).2 (hx' ▸ hsB))
  · obtain ⟨s, hs, hsne⟩ : ∃ s ∈ S, s ≠ r := by
      by_contra! hall
      exact hn (Finset.ext fun x ↦ by simpa [Finset.mem_singleton] using
        (show x ∈ S ↔ x = r from ⟨hall x, fun e ↦ e ▸ hr⟩))
    refine ⟨{r}, S.erase r, s, by simp, Finset.mem_erase.mpr ⟨hsne,hs⟩, by simp,
      by simp [hr], ?_⟩
    intro x hx y hy hxy
    have : x = r := Finset.mem_singleton.mp hx
    exact (h ⟨y, (Finset.mem_erase.mp hy).2, this ▸ hxy⟩).elim

/-- To prove a predicate for every nonempty mask of an acyclic graph, rooted anywhere in
the mask, it suffices to prove it for singletons, for adjoining a new parent, and for
gluing pieces meeting in one common root. -/
theorem forest_induction (T : SimpleGraph W) (hT : T.IsAcyclic) (P : Finset W → W → Prop)
    (point : ∀ r, P {r} r)
    (plant : ∀ (B : Finset W) r s, r ∉ B → s ∈ B → (∀ y ∈ B, T.Adj r y → y = s) →
      P B s → P (insert r B) r)
    (merge : ∀ (A B : Finset W) r, r ∈ A → r ∈ B → A ∩ B = {r} →
      (∀ x ∈ A, ∀ y ∈ B, T.Adj x y → x = r ∨ y = r) →
      P A r → P B r → P (A ∪ B) r)
    (S : Finset W) (r : W) (hr : r ∈ S) : P S r := by
  classical
  by_cases h : S = {r}
  · simpa [h] using point r
  obtain ⟨A, B, s, hrA, hsB, hd, hu, hcross⟩ := exists_split T hT S r hr h
  have hrn : r ∉ B := Finset.disjoint_left.mp hd hrA
  have hA : A.card < S.card := by
    rw [← hu, Finset.card_union_of_disjoint hd]
    have := Finset.card_pos.mpr ⟨s,hsB⟩
    omega
  have hB : B.card < S.card := by
    rw [← hu, Finset.card_union_of_disjoint hd]
    have := Finset.card_pos.mpr ⟨r,hrA⟩
    omega
  have pA := forest_induction T hT P point plant merge A r hrA
  have pB := forest_induction T hT P point plant merge B s hsB
  have pB' := plant B r s hrn hsB (fun y hy ha ↦ (hcross r hrA y hy ha).2) pB
  have hcap : A ∩ insert r B = {r} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx,h'⟩ ↦ h'.elim id (fun hx' ↦ (Finset.disjoint_left.mp hd hx hx').elim),
      fun he ↦ ⟨he ▸ hrA, Or.inl he⟩⟩
  have hcross' (x) (hx : x ∈ A) (y) (hy : y ∈ insert r B) (ha : T.Adj x y) : x = r ∨ y = r :=
    (Finset.mem_insert.mp hy).elim Or.inr (fun hy' ↦ Or.inl (hcross x hx y hy' ha).1)
  have hres := merge A (insert r B) r hrA (Finset.mem_insert_self _ _) hcap hcross' pA pB'
  have eq' : A ∪ insert r B = S := by
    rw [← hu]; ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    exact ⟨fun e ↦ e.elim Or.inl (fun g ↦ g.elim (fun eq ↦ Or.inl (eq ▸ hrA)) Or.inr),
      fun e ↦ e.elim Or.inl (fun g ↦ Or.inr (Or.inr g))⟩
  simpa [eq'] using hres
termination_by S.card

end Erdos548.MaskInd
