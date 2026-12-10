import Submission.PinExist
import Submission.HeavyModel

/-! # Heavy short paths in graphs excluding an anchored power -/
namespace Erdos571
open SimpleGraph Finset

/-- In a host with no anchored power, a clean family of short paths has few members
 whose endpoints support many other paths of the family. Otherwise one can pin the second
 vertex, find a rich rectangle opposite the pinned pole, and fill the anchored model. -/
theorem few_exceptional_of_anchor {R U I : Type} [Fintype R] [Fintype U] [Fintype I] [Nonempty R]
    (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m : ℕ) (hI : Nonempty I)
    (hc : ∀ ⦃x y⦄, T.Adj x y → c x ≠ c y) (K : ℕ) (hK : 1 ≤ K) :
    CleanAbund.FewExceptional (m+1) K (rootedPower (Anchor.graph T c m) I) := by
  classical
  letI : Fintype T.edgeSet := Fintype.ofFinite _
  let N := Fintype.card (PowV R U I)
  have hN : 0 < N := Fintype.card_pos
  let budget := N + 2 + Fintype.card I * Fintype.card T.edgeSet * (m+1)
  intro j hj hjk B r
  let C := K^j*r*(B*B)
  let B' := pinnedBudget C N (m+1) budget
  let f := (j+1)*B'*(B*B)
  refine ⟨f,4*C*N+1,?_⟩
  intro V _ _ G _ _ hfree d hd hdeg S hw hb
  by_contra! hmass
  let Rel (x y : V) := f < (endFiber S x y).card
  obtain ⟨w,hpin⟩ := pin_from_exceptional G j r B f d K hj S hw hb hmass
  have hsub : ProperSegBound S B := fun a t h _ ht x y => hb a t h (by omega) x y
  have hrich (x y : V) (h : Rel x y) : RichPath G j x y B' :=
    rich_of_endFiber_large hw hsub x y h
  have hdd : d ≤ K*d := by simpa using Nat.mul_le_mul_right d hK
  have hD : 0 < K*d := by omega
  have hsize : 4*C*N ≤ K*d := by omega
  obtain ⟨X,hX,Xw,b,Y,bw,bX,hY,wY,_,hXY,Yb,hrich'⟩ :=
    anchored_fat_of_pinned G w Rel j (m+1) N C (K*d) budget hj hjk hN hD hsize
      (fun v => by convert! (hdeg v).2) hpin (fun x _ y _ h => hrich x y h)
  obtain ⟨M⟩ := Anchor.model_of_rich (I := I) T c hc m G w b X Y
    bw bX wY hXY Xw Yb hX.ge hY.ge le_rfl hrich'
  exact hfree (M.contained hI)

end Erdos571
