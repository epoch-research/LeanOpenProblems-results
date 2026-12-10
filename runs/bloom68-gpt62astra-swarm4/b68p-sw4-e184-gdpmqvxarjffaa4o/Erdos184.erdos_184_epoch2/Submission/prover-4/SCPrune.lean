import Submission.SCBounds

/-! # Peeling long cycles with an edge budget -/

namespace EG.SC

variable {V : Type*} [DecidableEq V]

/-- Each listed vertex starts an edge in the path obtained by appending `z`. -/
private theorem starts_subset_verts (z : V) (l : List V) :
    l.toFinset ⊆ verts (pathEdges (l ++ [z])) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have h : pathEdges ((x :: t) ++ [z]) =
        insert s(x, t.headD z) (pathEdges (t ++ [z])) := by cases t <;> rfl
    rw [List.toFinset_cons, h, verts, Finset.biUnion_insert]
    exact Finset.insert_subset
      (Finset.mem_union_left _ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)))
      (ih.trans Finset.subset_union_right)

/-- The vertices of a nodup cycle are distinct, and each edge accounts for at most two. -/
private theorem length_le_twice_edges {l : List V} (hl : l.Nodup) :
    l.length ≤ 2 * (cycEdges l).card := by
  have hs : l.toFinset ⊆ verts (cycEdges l) := by
    cases l with
    | nil => simp
    | cons a t => exact starts_subset_verts a (a :: t)
  calc
    l.length = l.toFinset.card := (List.toFinset_card_of_nodup hl).symm
    _ ≤ (verts (cycEdges l)).card := Finset.card_le_card hs
    _ ≤ ∑ e ∈ cycEdges l, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ cycEdges l, 2 := Finset.sum_le_sum fun e _ ↦ by
      rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

/-- Delete one long cycle at a time, charging its cost to its removed edges. -/
theorem peels {V : Type*} [DecidableEq V] : Peels V := by
  classical
  intro E L _
  induction hcard : E.card using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    subst n
    by_cases h : ∀ l : List V, l.Nodup → 3 ≤ l.length → cycEdges l ⊆ E → l.length ≤ L
    · refine ⟨E, Finset.Subset.rfl, ?_, h⟩
      calc
        cost (E \ E) * L ≤ (E \ E).card * L := Nat.mul_le_mul_right _ (cost_le_card _)
        _ ≤ _ := by simp
    · push Not at h
      obtain ⟨l, hl, hlen, hC, hlong⟩ := h
      let C := cycEdges l
      let R := E \ C
      change C ⊆ E at hC
      have hsize : l.length ≤ 2 * C.card := length_le_twice_edges hl
      have hcount : R.card + C.card = E.card := Finset.card_sdiff_add_card_eq_card hC
      obtain ⟨H, hHR, hpaid, hcirc⟩ := ih R.card (by omega) R rfl
      have hsplit : C ∪ (R \ H) = E \ H := by
        simpa only [R, Finset.sdiff_sdiff_eq_self hC] using
          Finset.sdiff_union_sdiff_cancel (show R ⊆ E from Finset.sdiff_subset) hHR
      have hd : Disjoint C (R \ H) := Finset.disjoint_sdiff.mono_right Finset.sdiff_subset
      have hone : cost C ≤ 1 := cost_le_one_of_good (.inr ⟨l, hl, hlen, rfl⟩)
      have hcost : cost (E \ H) ≤ 1 + cost (R \ H) := by
        rw [← hsplit]
        exact (cost_union_le hd).trans (Nat.add_le_add_right hone _)
      refine ⟨H, hHR.trans Finset.sdiff_subset, ?_, hcirc⟩
      calc
        cost (E \ H) * L ≤ (1 + cost (R \ H)) * L := Nat.mul_le_mul_right _ hcost
        _ = L + cost (R \ H) * L := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ 2 * C.card + 2 * R.card := Nat.add_le_add (hlong.le.trans hsize) hpaid
        _ = 2 * E.card := by omega

end EG.SC
