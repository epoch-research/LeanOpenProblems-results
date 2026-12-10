import Submission.Proof66.Work66.SlotGuard

/-! Splitting and counting pairs in a mixed-radix block. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Radix
open Erdos66.SlotGuard
open scoped Classical

/-- Products of blocks with the first factor least significant. -/
def pack (a b : ℕ) : Fin a × Fin b ≃ Fin (a*b) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _)))

@[simp] lemma pack_val {a b : ℕ} (r : Fin a) (s : Fin b) :
    ((pack a b (r,s)):ℕ) = r.val + a*s.val := rfl

@[simp] lemma unpack_lo {a b : ℕ} (i : Fin (a*b)) :
    ((pack a b).symm i).1.val = i.val % a := rfl

@[simp] lemma unpack_hi {a b : ℕ} (i : Fin (a*b)) :
    ((pack a b).symm i).2.val = i.val / a := rfl

/-- Count of pairs in two digit predicates, with a fixed target and both carries specified. -/
abbrev PairSol {m : ℕ} (P Q : Fin m → Prop) (t : Fin m) (c d : Bit) :=
  {z : Fin m × Fin m // P z.1 ∧ Q z.2 ∧ z.1.val+z.2.val+c.val=t.val + m*d.val}

def zipPred {a b : ℕ} (P : Fin a → Prop) (Q : Fin b → Prop) (x : Fin (a*b)) : Prop :=
  P ((pack a b).symm x).1 ∧ Q ((pack a b).symm x).2

/-- Splitting a block into a lower and upper part introduces exactly one intermediate carry. -/
noncomputable def pairEquiv {a b : ℕ} (P Q : Fin a → Prop) (P' Q' : Fin b → Prop)
    (r : Fin a) (s : Fin b) (c d : Bit) :
    PairSol (zipPred P P') (zipPred Q Q') (pack a b (r,s)) c d ≃
    ((v : Bit) × PairSol P Q r c v × PairSol P' Q' s v d) := by
  let f (z : PairSol (zipPred P P') (zipPred Q Q') (pack a b (r,s)) c d) :=
    ((pack a b).symm z.val.1, (pack a b).symm z.val.2)
  have spl (z : PairSol (zipPred P P') (zipPred Q Q') (pack a b (r,s)) c d) :
      matchDigit (f z).1.1 (f z).2.1 r c ∧
      (f z).1.2.val+(f z).2.2.val+(outCarry (f z).1.1 (f z).2.1 c).val=s.val+b*d.val := by
    apply (peel ..).1
    dsimp [f]
    have e := z.property.2.2
    change _ = (r.val+a*s.val)+a*b*d.val at e
    simpa only [unpack_hi, unpack_lo, Nat.mod_add_div, Nat.mul_assoc, Nat.mul_add, Nat.add_assoc] using e
  refine {
    toFun := fun z => ⟨outCarry (f z).1.1 (f z).2.1 c,
      ⟨((f z).1.1,(f z).2.1),z.property.1.1,z.property.2.1.1,(matchDigit_iff ..).1 (spl z).1⟩,
      ⟨((f z).1.2,(f z).2.2),z.property.1.2,z.property.2.1.2,(spl z).2⟩⟩
    invFun := fun z => ⟨(pack a b (z.2.1.val.1,z.2.2.val.1),pack a b (z.2.1.val.2,z.2.2.val.2)),
      by simp [zipPred,z.2.1.property.1,z.2.2.property.1],
      by simp [zipPred,z.2.1.property.2.1,z.2.2.property.2.1], ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · simp only [pack_val]
    have h₁ := z.2.1.property.2.2
    have h₂ := z.2.2.property.2.2
    linarith [congrArg (a*·) h₂]
  · intro z; apply Subtype.ext; apply Prod.ext <;> simp only [f,Prod.mk.eta, Equiv.apply_symm_apply]
  · rintro ⟨e, ⟨⟨a1,b1⟩,h1,h2,h3⟩,⟨⟨a2,b2⟩,h4,h5,h6⟩⟩
    have he := ((exact_iff a1 b1 r c e).1 h3).2
    subst e
    simp [f]
    have aux {u v : Bit} (h : u = v)
        (z : PairSol P Q r c u × PairSol P' Q' s u d)
        (z' : PairSol P Q r c v × PairSol P' Q' s v d)
        (h₁ : z.1.val=z'.1.val) (h₂ : z.2.val=z'.2.val) : z ≍ z' := by
      subst v; exact heq_of_eq (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
    apply aux
    · simp [f]
    · rfl
    · rfl

noncomputable def cnt {m : ℕ} (P Q : Fin m → Prop) (t : Fin m) (c d : Bit) :=
  Fintype.card (PairSol P Q t c d)

lemma cnt_zip {a b : ℕ} (P Q : Fin a → Prop) (P' Q' : Fin b → Prop)
    (t : Fin (a*b)) (c d : Bit) :
    cnt (zipPred P P') (zipPred Q Q') t c d =
    ∑ v : Bit, cnt P Q ((pack a b).symm t).1 c v * cnt P' Q' ((pack a b).symm t).2 v d := by
  obtain ⟨⟨r,s⟩,rfl⟩ := (pack a b).surjective t
  simp only [Equiv.symm_apply_apply]; simpa [cnt] using
    Fintype.card_congr (pairEquiv P Q P' Q' r s c d)

end E66.Radix
