import Submission.Gate

/-! A nonconstant labelling of a row of size `d` supplies at least `d-1` differently
labelled unordered pairs. We keep each pair in exactly its enabled (sorted) order. -/

namespace E713.Peak
open Gate Finset
noncomputable section

open Classical in
def unequalPairs {X : Type*} (s : Finset (Fin 8)) (L : Fin 8 → X) :=
  (s ×ˢ s).filter fun ij => ij.1 < ij.2 ∧ L ij.1 ≠ L ij.2

@[simp] theorem mem_unequalPairs {X : Type*} {s : Finset (Fin 8)} {L : Fin 8 → X} {i j} :
    (i,j) ∈ unequalPairs s L ↔ (i ∈ s ∧ j ∈ s) ∧ i < j ∧ L i ≠ L j := by
  classical simp [unequalPairs]

def Determined {X : Type*} (L : Fin 8 → X) (p : Fin 7) :=
  ∃ i ∈ row p, ∃ j ∈ row p, L i ≠ L j

theorem unequalPairs_bound {X : Type*} {L : Fin 8 → X} {p : Fin 7} (h : Determined L p) :
    (row p).card ≤ (unequalPairs (row p) L).card + 1 := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := h
  let A := (row p).filter fun i => L i = L a
  let B := (row p).filter fun i => L i ≠ L a
  have ha' : a ∈ A := mem_filter.mpr ⟨ha,rfl⟩
  have hb' : b ∈ B := mem_filter.mpr ⟨hb,Ne.symm hab⟩
  have hAB : A.card + B.card = (row p).card := card_filter_add_card_filter_not _
  let sort (u : Fin 8 × Fin 8) := if u.1 < u.2 then u else u.swap
  have hh {i j} (hi : i ∈ A) (hj : j ∈ B) : L i ≠ L j :=
    fun he => (mem_filter.mp hj).2 (he.symm.trans (mem_filter.mp hi).2)
  have hs : (A ×ˢ B).card ≤ (unequalPairs (row p) L).card := by
    apply card_le_card_of_injOn sort
    · rintro ⟨i,j⟩ hmem
      obtain ⟨hi,hj⟩ := mem_product.mp hmem
      have hij := hh hi hj
      change (if i < j then (i,j) else (j,i)) ∈ unequalPairs (row p) L
      by_cases hlt : i < j
      · rw [if_pos hlt]
        exact mem_unequalPairs.mpr
          ⟨⟨(mem_filter.mp hi).1,(mem_filter.mp hj).1⟩,hlt,hij⟩
      · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (fun h => hij (h ▸ rfl))
        rw [if_neg hlt]
        exact mem_unequalPairs.mpr
          ⟨⟨(mem_filter.mp hj).1,(mem_filter.mp hi).1⟩,hji,hij.symm⟩
    · rintro ⟨i,j⟩ hmem ⟨i',j'⟩ hmem' he
      obtain ⟨hi,hj⟩ := mem_product.mp hmem
      obtain ⟨hi',hj'⟩ := mem_product.mp hmem'
      dsimp [sort] at he
      split_ifs at he with h h' h'
      · exact he
      · exact False.elim (hh hi hj' (congrArg L (congrArg Prod.fst he)))
      · exact False.elim (hh hi' hj (congrArg L (congrArg Prod.fst he).symm))
      · exact congrArg Prod.swap he
  have hA := card_pos.mpr (show A.Nonempty from ⟨_,ha'⟩)
  have hB := card_pos.mpr (show B.Nonempty from ⟨_,hb'⟩)
  rw [card_product] at hs
  obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero hA.ne'
  obtain ⟨y,hy⟩ := Nat.exists_eq_succ_of_ne_zero hB.ne'
  rw [hx,hy] at hAB hs
  nlinarith only [hAB,hs,Nat.zero_le (x*y)]

theorem row_card (p : Fin 7) : (row p).card = if p = 5 then 4 else 3 := by
  revert p
  decide

theorem row_nonempty (p : Fin 7) : (row p).Nonempty := by
  apply card_pos.mp
  rw [row_card]; split <;> decide

theorem pairCount_le (k : ℕ) (p : Fin 7) : pairCount k p ≤ 62*k^4 := by
  dsimp [pairCount]; split <;> omega

/-- Packing into the slots of the gate preserves the two line indices and the batch index. -/
def pack (k : ℕ) (p : Fin 7) : ((Fin 8 × Fin 8) × Fin (pairCount k p)) ↪ Test k where
  toFun := fun ⟨⟨i,j⟩,b⟩ => .inr (p,i,j,b.castLE (pairCount_le k p))
  inj' := by
    rintro ⟨⟨i,j⟩,b⟩ ⟨⟨i',j'⟩,b'⟩ he
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at he
    obtain ⟨rfl,rfl,hh⟩ := he
    exact congrArg _ (Fin.ext (congrArg (fun x : Fin (62*k^4) => x.val) hh) : b = b')

def batch {X : Type*} (k : ℕ) (L : Fin 8 → X) (p : Fin 7) : Finset (Test k) :=
  ((unequalPairs (row p) L) ×ˢ univ).map (pack k p)

theorem batch_role {k : ℕ} {X : Type*} {L : Fin 8 → X} {p t} (ht : t ∈ batch k L p) : role t = p := by
  obtain ⟨⟨⟨i,j⟩,b⟩,_,rfl⟩ := mem_map.mp ht
  rfl

theorem batch_lower {k : ℕ} {X : Type*} {L : Fin 8 → X} {p} (h : Determined L p) :
    (if p = 5 then 93 else 124) * k^4 ≤ (batch k L p).card := by
  have hcnt := unequalPairs_bound h
  simp only [batch,card_map,card_product,card_univ,Fintype.card_fin]
  rw [row_card] at hcnt
  by_cases hp : p = 5
  · simp [hp,pairCount] at hcnt ⊢
    have h3 : 3 ≤ (unequalPairs (row 5) L).card := by omega
    calc
      _ = 3 * (31*k^4) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h3
  · simp [hp,pairCount] at hcnt ⊢
    have h2 : 2 ≤ (unequalPairs (row p) L).card := by omega
    calc
      _ = 2 * (62*k^4) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h2

end
end E713.Peak
