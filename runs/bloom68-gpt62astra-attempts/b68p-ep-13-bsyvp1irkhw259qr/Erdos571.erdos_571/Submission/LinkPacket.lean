import Submission.RouteBase

/-! Greedy thinning of an anchored packet: pay once for the pole pair and once
per internal position. Different positions are already separated by `Lists`. -/
namespace T571.PairedLink
open Finset

abbrev Raw (X : Type) (m : ℕ) := Seq X (m+3)

def poleIdx (m : ℕ) : Bool → Fin (m+3+1)
  | false => 1
  | true => ⟨m+2, by omega⟩

def midIdx {m : ℕ} (i : Fin m) : Fin (m+3+1) := ⟨i.val+2, by omega⟩

variable {X : Type} {m : ℕ}

def Rooted (P : Finset (Raw X m)) (G : SimpleGraph X) (u v : X) : Prop :=
  ∀ p ∈ P, IsPath G p ∧ p 0 = u ∧ p (Fin.last (m+3)) = v

def ByPosition (P : Finset (Raw X m)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ i j, p i = q j → i = j

def Conflict (p q : Raw X m) : Prop :=
  (p (poleIdx m false) = q (poleIdx m false) ∧ p (poleIdx m true) = q (poleIdx m true)) ∨
    ∃ i : Fin m, p (midIdx i) = q (midIdx i)

def Thinned (Q : Finset (Raw X m)) : Prop := ∀ p ∈ Q, ∀ q ∈ Q, Conflict p q → p = q

open Classical in
private theorem greedy {α : Type} (P : Finset α) (R : α → α → Prop)
    (refl : ∀ p, R p p) (sym : ∀ p q, R p q → R q p) (F : ℕ)
    (cap : ∀ p ∈ P, (P.filter (fun q ↦ R q p)).card ≤ F) :
    ∃ Q ⊆ P, (∀ p ∈ Q, ∀ q ∈ Q, R p q → p = q) ∧ P.card ≤ F * Q.card := by
  classical
  have go (S : Finset α) : S ⊆ P →
      ∃ Q ⊆ S, (∀ p ∈ Q, ∀ q ∈ Q, R p q → p = q) ∧ S.card ≤ F * Q.card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hS
      rcases S.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
      · exact ⟨∅, Subset.rfl, by simp, by simp⟩
      let B := P.filter (fun q ↦ R q p)
      have hB : p ∈ B := mem_filter.mpr ⟨hS hp, refl p⟩
      have hlt : S \ B ⊂ S := (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨p, hp, fun h ↦ (mem_sdiff.mp h).2 hB⟩
      obtain ⟨Q, hQ, hclean, hsize⟩ := ih _ hlt (sdiff_subset.trans hS)
      have avoid (q) (hq : q ∈ Q) : ¬ R q p := fun h ↦
        (mem_sdiff.mp (hQ hq)).2 (mem_filter.mpr ⟨hS (mem_sdiff.mp (hQ hq)).1, h⟩)
      refine ⟨insert p Q, insert_subset hp (hQ.trans sdiff_subset), ?_, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with heqa | haQ <;> rcases mem_insert.mp hb with heqb | hbQ
        · exact heqa.trans heqb.symm
        · exact False.elim (avoid _ hbQ (heqa ▸ sym _ _ hab))
        · exact False.elim (avoid _ haQ (heqb ▸ hab))
        · exact hclean _ haQ _ hbQ hab
      · have hout : p ∉ Q := fun h ↦ avoid p h (refl p)
        rw [card_insert_of_notMem hout, Nat.mul_add, Nat.mul_one]
        exact card_le_card_sdiff_add_card.trans (Nat.add_le_add hsize (cap p (hS hp)))
  exact go P Subset.rfl

open Classical in
/-- A subpacket with a distinct pole pair per path and no two paths hitting
one internal slot at the same point. -/
theorem thin (P : Finset (Raw X m)) (C : ℕ)
    (pairCap : ∀ x y : X,
      (P.filter (fun p ↦ p (poleIdx m false) = x ∧ p (poleIdx m true) = y)).card ≤ C)
    (hitCap : ∀ (i : Fin m) (z : X), (P.filter (fun p ↦ p (midIdx i) = z)).card ≤ C) :
    ∃ Q ⊆ P, Thinned Q ∧ P.card ≤ ((m+1)*C) * Q.card := by
  classical
  refine greedy P Conflict (fun _ ↦ Or.inl ⟨rfl,rfl⟩) ?_ ((m+1)*C) ?_
  · intro p q h
    rcases h with ⟨hx,hy⟩ | ⟨i,hi⟩
    · exact Or.inl ⟨hx.symm,hy.symm⟩
    · exact Or.inr ⟨i,hi.symm⟩
  · intro p _
    let A := P.filter (fun q ↦ q (poleIdx m false) = p (poleIdx m false) ∧
      q (poleIdx m true) = p (poleIdx m true))
    let H (i : Fin m) := P.filter (fun q ↦ q (midIdx i) = p (midIdx i))
    have hsub : P.filter (fun q ↦ Conflict q p) ⊆ A ∪ univ.biUnion H := by
      intro q hq
      obtain ⟨hq,eq⟩ := mem_filter.mp hq
      rcases eq with h | ⟨i,hi⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hq,hi⟩⟩)
    have hH : (univ.biUnion H).card ≤ m*C := by
      simpa using card_biUnion_le_card_mul (univ : Finset (Fin m)) H C
        (fun i _ ↦ hitCap i (p (midIdx i)))
    calc
      _ ≤ (A ∪ univ.biUnion H).card := card_le_card hsub
      _ ≤ A.card + (univ.biUnion H).card := card_union_le ..
      _ ≤ C + m*C := Nat.add_le_add (pairCap _ _) hH
      _ = _ := by ring

end T571.PairedLink
