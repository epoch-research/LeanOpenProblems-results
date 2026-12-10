import Submission.Slices
import Submission.Cuts

/-!
# Adding a logical column

For each earlier color matrix and each tag, a cone over the whole corresponding
slice tests a new column of colors. Assign a private tag to each packet. The
vertex installed on a history is a twin at the tag of its *second* block, so
among histories obeying their tapes it sees exactly the required first blocks.
-/

namespace Erdos595.Construction

universe u

variable {I : Type u} [LinearOrder I] {B : Base I} {U : Arena B} [Nonempty U.V]
  [Nonempty (Hist B)] {c : U.V → U.V → ℕ}

theorem advance (safe : Safe U c) (j : I) (F : Past U j) (ok : Sound c F) :
    ∃ L : Layer B U j, Valid c j F L := by
  classical
  have level {i : I} (hi : i < j) (w : Hist B) : U.lev (old F i w) = i := by
    rw [old_of_lt F hi, (ok i hi).lev]
  obtain ⟨apex, distinct, stage, inc, twins⟩ := U.spawn c j (old F) (slice F)
    (fun _ _ w hw => (level hw.1 w).trans_lt hw.1) (slice_tri F ok)
  let ref := Classical.arbitrary (Hist B)
  let req (w : Hist B) : Request B := (record F w, w.2 j)
  let h (w : Hist B) (i : I) := c (old F i w) (apex (req w) ref)
  have edge {i : I} (hi : i < j) {w : Hist B} (hw : live F w) :
      U.g.Adj (old F i w) (apex (req w) ref) :=
    (inc _ _ _ ((level hi w).trans_lt hi)).mpr ⟨i, w, ⟨hi, hw, rfl, rfl⟩, rfl⟩
  -- Failure of the same old pair at matching histories of one slice is impossible.
  have compat (i k : I) (hik : i < k) (hkj : k < j) (w z : Hist B)
      (hw : live F w) (hz : live F z) (hd : record F w = record F z)
      (ht : w.2 j = z.2 j) (hpq : B.p k w.1 = B.q k z.1)
      (hi : (F k hkj).h w i = h w i) (hk : (F k hkj).h w i = h z k) : False := by
    have eq : req w = req z := Prod.ext hd ht
    obtain ⟨link, col⟩ := past_link F ok hik hkj hw hd
    have e₂ := edge (hik.trans hkj) hw
    rw [eq] at e₂
    apply safe _ _ _ (link.mpr hpq) e₂ (edge hkj hz)
    · rw [col hpq, hi]; exact congrArg (fun t => c (old F i w) (apex t ref)) eq
    · exact (col hpq).trans hk
  obtain ⟨key, cut, privateKey, loss⟩ := choose_keys F h compat
  let dest (z : Hist B) : Request B := (record F z, key (B.q j z.1))
  let L : Layer B U j := { u := fun z => apex (dest z) z, h := h, key := key, cut := cut }
  refine ⟨L, fun w => stage _ _, ?_, ?_, loss⟩
  · intro w z eq
    exact congrArg Prod.snd (distinct (a₁ := (dest w,w)) (a₂ := (dest z,z)) eq)
  · intro i hi w z hw hd ht
    rw [← old_of_lt F hi]
    change (U.g.Adj (old F i w) (apex (dest z) z) ↔ _) ∧ (_ → _ = h w i)
    have he : U.lev (old F i w) < j := (level hi w).trans_lt hi
    let inN := ∃ k y, slice F (dest z) k y ∧ old F k y = old F i w
    have iffN : inN ↔ B.p j w.1 = B.q j z.1 := by
      constructor
      · rintro ⟨k, y, hy, eq⟩
        have ki : k = i := (level hy.1 y).symm.trans ((congrArg U.lev eq).trans (level hi w))
        subst k
        rw [old_of_lt F hi, old_of_lt F hi] at eq
        have yw := (ok i hi).inj eq
        subst y
        exact privateKey (ht.symm.trans hy.2.2.2)
      · intro pq
        exact ⟨i, w, ⟨hi, hw, hd, ht.trans (congrArg key pq)⟩, rfl⟩
    refine ⟨(inc _ _ _ he).trans iffN, ?_⟩
    intro pq
    have td : req w = dest z := Prod.ext hd (ht.trans (congrArg key pq))
    have ec := (twins (dest z) z ref (old F i w)).resolve_right (not_not_intro (iffN.mpr pq))
    change _ = c (old F i w) (apex (req w) ref)
    rwa [td]

end Erdos595.Construction
