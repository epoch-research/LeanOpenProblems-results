import Submission.Proof.DelMeso18
import Submission.Proof.BookFace20

/-! Convert an actual hosted population into the finite dense-arm input. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.HostArm20
open Finset Brun18 Brun18.MesoVar Brun18.DelMeso

lemma book_feed (w N Q U : ℕ) (L : Finset Brun18.DelMeso.Form) (T E : Finset ℕ)
    (B : Finset (ℕ×ℕ)) (h : ℚ) (δ : ℝ) (C r : ℕ→ℤ)
    (hw : 2≤w) (hN : 0<N) (hdepth : w^384≤N)
    (hB : B ⊆ survivors N N w.primesLE ×ˢ E)
    (hlive : 0<(survivors N N w.primesLE).card*E.card)
    (hdense : δ*(survivors N N w.primesLE).card*E.card ≤ (hosted C L T B h).card)
    (hC : Brun18.DelMeso.Compatible C) (hr : ∀p : ℕ, p.Prime → Int.ModEq p (r p) (C p))
    (hL : ∀ f∈L, 0<f.1 ∧ f.1≤U) (hT : ∀q∈T, 0<q ∧ q≤Q) :
    Feed δ w N Q U C r h (survivors N N w.primesLE) E (hosted C L T B h) := by
  classical
  refine ⟨card_pos.mp (Nat.pos_of_mul_pos_right hlive), card_pos.mp (Nat.pos_of_mul_pos_left hlive),
    ?_, ?_, ?_, ?_, ?_, hdense, ?_⟩
  · intro d hd; obtain ⟨hlo,hhi⟩ := mem_Ico.mp (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨(Nat.succ_le_of_lt hN).trans hlo, by omega⟩
  · exact (deep_survivors N N w w.primesLE hw (fun p hp ↦ ⟨(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hp).1⟩) hdepth).1
  · intro d hd; exact (mem_filter.mp hd).2
  · intro d _ p hp hpd
    rw [show C d-r p = (C d-C p)+(C p-r p) by ring]
    exact dvd_add (hC p d hpd) (hr p hp).dvd
  · intro x hx; exact hB (mem_filter.mp hx).1
  · intro x hx
    obtain ⟨f,hf,hfh,_,q,hq,hdiv,hdel⟩ := (mem_filter.mp hx).2
    refine ⟨f.2,f.1,q,(hL f hf).1,(hL f hf).2,?_,(hT q hq).1,(hT q hq).2,hdiv,hdel⟩
    simpa only [Brun18.DelMeso.ratio, Rat.divInt_eq_div,Int.cast_natCast] using hfh.symm

end Erdos970.HostArm20
