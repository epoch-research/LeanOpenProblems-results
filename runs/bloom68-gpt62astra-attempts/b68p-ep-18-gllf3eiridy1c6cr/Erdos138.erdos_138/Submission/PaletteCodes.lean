import Submission.Interfaces

/-! # Counting one-fiber words by finite codes -/

namespace VDW.PaletteProof

open Finset
open scoped Classical

/-- The entire coarse word determines the positions of the chosen label. To
determine the local word it therefore suffices to specify a code determining
the symbols on those positions. This also covers the all-`none` word. -/
lemma local_card_of_code {k : ℕ} {V Z F C : Type} [Fintype V] [Fintype Z] [Fintype C]
    (w : V → Fin k → Z) (f : V → Fin k → F) (code : V → Z → C)
    (det : ∀ v v' a j, w v j = a → w v' j = a → code v a = code v' a → f v j = f v' j) :
    (localSet w f).card ≤ (wordSet w).card * Fintype.card Z * Fintype.card C := by
  let pack (i : V × Z) : ↥(wordSet w) × Z × C :=
    (⟨w i.1, mem_image_of_mem w (mem_univ i.1)⟩, i.2, code i.1 i.2)
  let loc (i : V × Z) := localWord (w i.1) (f i.1) i.2
  have hf : loc.FactorsThrough pack := by
    rintro ⟨v, a⟩ ⟨v', a'⟩ he
    have hw : w v = w v' := congrArg (fun t ↦ t.1.val) he
    have ha : a = a' := congrArg (fun t ↦ t.2.1) he
    subst a'
    have hc : code v a = code v' a := congrArg (fun t ↦ t.2.2) he
    funext j
    by_cases hj : w v j = a
    · have hj' := (congrFun hw j).symm.trans hj
      simp only [loc, localWord, if_pos hj, if_pos hj', det v v' a j hj hj' hc]
    · have hj' : w v' j ≠ a := fun e ↦ hj ((congrFun hw j).trans e)
      simp only [loc, localWord, if_neg hj, if_neg hj']
  obtain ⟨decode, hdecode⟩ := (Function.factorsThrough_iff loc).mp hf
  change (univ.image loc).card ≤ _
  rw [hdecode]
  calc
    _ ≤ (univ.image decode).card := by
      apply card_le_card
      intro y hy
      obtain ⟨i, -, rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem decode (mem_univ (pack i))
    _ ≤ Fintype.card (↥(wordSet w) × Z × C) := card_image_le.trans_eq card_univ
    _ = _ := by simp [Nat.mul_assoc]

/-- A common range for both signed and unsigned parameters. Translation by the
bound is injective on the allowed interval. -/
def signedDigit {M : ℕ} (hM : 0 < M) (x : ℤ) (hx : x.natAbs ≤ M) : Fin (4*M) :=
  ⟨(x + (M : ℤ)).toNat, by omega⟩

lemma signedDigit_inj {M : ℕ} (hM : 0 < M) {x y : ℤ} (hx : x.natAbs ≤ M) (hy : y.natAbs ≤ M)
    (h : signedDigit hM x hx = signedDigit hM y hy) : x = y := by
  have e : (x + (M : ℤ)).toNat = (y + (M : ℤ)).toNat := congrArg Fin.val h
  omega

/-- Code an element of a variable prime field in a common finite range. -/
def residueDigit {q M : ℕ} (hq : q.Prime) (hm : q ≤ M) (x : ZMod q) : Fin M :=
  haveI : NeZero q := ⟨hq.ne_zero⟩
  ⟨x.val, x.val_lt.trans_le hm⟩

lemma residueDigit_injective {q M : ℕ} (hq : q.Prime) (hm : q ≤ M) :
    Function.Injective (residueDigit hq hm) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  exact fun _ _ h ↦ ZMod.val_injective q (congrArg Fin.val h)

end VDW.PaletteProof
