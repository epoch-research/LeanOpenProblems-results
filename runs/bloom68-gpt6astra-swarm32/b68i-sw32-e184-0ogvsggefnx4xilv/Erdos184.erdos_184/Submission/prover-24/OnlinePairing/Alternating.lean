import Submission.OnlinePairing.Matching
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Alternate edges of an even simple cyclic ordering -/

namespace OnlinePairing

open SimpleGraph
open scoped Classical

variable {A B : Type*}

lemma MatchingOn.map {M : SimpleGraph A} {S : Finset A}
    (h : MatchingOn M S) (f : A ↪ B) : MatchingOn (M.map f) (S.map f) := by
  classical
  constructor
  · intro a b hab
    obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj f M a b).mp hab
    exact Finset.mem_map.mpr ⟨u, h.mem_of_adj huv, rfl⟩
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, huv, hv⟩ := h.exists_unique u hu
    refine ⟨f v, SimpleGraph.map_adj_apply.mpr huv, ?_⟩
    intro b hb
    obtain ⟨x, y, hxy, hxu, rfl⟩ := (SimpleGraph.map_adj f M _ b).mp hb
    have hxu' := f.injective hxu
    subst x
    exact congrArg f (hv y hxy)

/-- Pair positions `0,1`, then `2,3`, and so on. -/
def evenMate {n : ℕ} (he : Even n) (i : Fin n) : Fin n :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
    have hi := i.isLt
    have hn := Nat.even_iff.mp he
    split <;> omega⟩

lemma evenMate_involutive {n : ℕ} (he : Even n) : Function.Involutive (evenMate he) := by
  intro i
  apply Fin.ext
  dsimp [evenMate]
  split_ifs <;> omega

lemma evenMate_ne {n : ℕ} (he : Even n) (i : Fin n) : evenMate he i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [evenMate] at hv
  split_ifs at hv <;> omega

/-- The matching on an even cyclic index set. -/
def evenIndexMatching {n : ℕ} (he : Even n) : SimpleGraph (Fin n) where
  Adj i j := evenMate he i = j
  symm.symm := by
    intro i j h
    rw [← h, evenMate_involutive]
  loopless.irrefl := evenMate_ne he

lemma evenIndexMatching_on {n : ℕ} (he : Even n) :
    MatchingOn (evenIndexMatching he) Finset.univ := by
  constructor
  · intro a b hab
    exact Finset.mem_univ _
  · intro a ha
    exact ⟨evenMate he a, rfl, fun b hb => (show evenMate he a = b from hb).symm⟩

lemma finRotate_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases hi : i = Fin.last n
    · subst i
      simp
    · rw [coe_finRotate_of_ne_last hi, Nat.mod_eq_of_lt]
      have := Fin.val_lt_last hi
      omega

lemma evenMate_adjacent {n : ℕ} (he : Even n) (i : Fin n) :
    evenMate he i = finRotate n i ∨ i = finRotate n (evenMate he i) := by
  by_cases hi : i.val % 2 = 0
  · left
    apply Fin.ext
    rw [finRotate_val]
    have hn := Nat.even_iff.mp he
    have hil := i.isLt
    simp only [evenMate, if_pos hi]
    rw [Nat.mod_eq_of_lt (by omega)]
  · right
    apply Fin.ext
    rw [finRotate_val]
    have hil := i.isLt
    simp only [evenMate, if_neg hi]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Alternate cyclic edges are a perfect matching on exactly the prescribed
support. This also applies when the surrounding graph has additional edges. -/
theorem exists_alternate_matching {n : ℕ} (H : SimpleGraph A) (v : Fin n ↪ A)
    (he : Even n) (ha : ∀ i, H.Adj (v i) (v (finRotate n i))) :
    ∃ P : SimpleGraph A, P ≤ H ∧ MatchingOn P (Finset.univ.map v) := by
  refine ⟨(evenIndexMatching he).map v, ?_, (evenIndexMatching_on he).map v⟩
  intro a b hab
  obtain ⟨i, j, hij, rfl, rfl⟩ := (SimpleGraph.map_adj v _ a b).mp hab
  change evenMate he i = j at hij
  subst j
  rcases evenMate_adjacent he i with hi | hi
  · rw [hi]
    exact ha i
  · have h := (ha (evenMate he i)).symm
    rw [← hi] at h
    exact h

end OnlinePairing
