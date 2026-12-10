import Submission.Interfaces
import Submission.HeavyScaffold

/-! The heavy-path bound from the rich rectangle and terminal broom laws. -/

open Finset SimpleGraph

namespace Erdos571.Work

open HeavyAux

/-- If heavy paths were too numerous, the farm would supply a rich rectangle.
The two stars and the packed alternating routes inside that rectangle would
then realize the forbidden two-apex augmentation. -/
theorem heavy (farm : FarmLaw) (broom : BroomLaw) : HeavyLaw := by
  classical
  intro J m j K L U hj hjm hK hL hU
  let r := (m+1)/j
  let s := (m+1)%j
  have hj0 : 0 < j := by omega
  have hr : 0 < r := Nat.div_pos hjm hj0
  have hs : s+1 ≤ j := Nat.mod_lt _ hj0
  have hlen : r*j+s = m+1 := Nat.div_add_mod' _ _
  let h := Fintype.card J.V + Fintype.card J.E + 1
  have hh : 0 < h := Nat.succ_pos _
  obtain ⟨iv⟩ : Nonempty (J.V ↪ Fin h) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; dsimp only [h]; omega)
  obtain ⟨ie⟩ : Nonempty (J.E ↪ Fin h) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; dsimp only [h]; omega)
  let B := Fintype.card (BroomV h s)
  -- The first summands provide enough choices after excluding a whole broom.
  -- The others pay for the embedded scaffold, previous edges, and the current chain.
  let M := B+h+1 + Fintype.card (AugV J s) + Fintype.card J.E*(r*j+1) + r*(j+2) + 2
  have hM : 0 < M := by dsimp only [M]; omega
  obtain ⟨C,dF,hC,hfarm⟩ := farm j K L U M hj hK hL hU hM
  obtain ⟨Qr,right⟩ := broom j h s (B+1) hs hh
  obtain ⟨Ql,left⟩ := broom j h 0 (B+1) (by omega) hh
  let Q := Qr+Ql
  -- In particular, the richness threshold is chosen *after* the farm constant C.
  let T := Q*K^(j-1)*C + M*(j-1)*L^2 + 1
  refine ⟨T,max dF (C*M),Nat.succ_pos _,?_⟩
  intro W _ G _ d S hd hfree hD hS htails hit
  by_contra hbad
  obtain ⟨v,X,Y,hX,hCY,_,hv,_,hadj,hrich⟩ :=
    hfarm W G d T S ((le_max_left ..).trans hd) hD hS htails (lt_of_not_ge hbad)
  have hY : M ≤ Y.card := Nat.le_of_mul_le_mul_left
    ((le_max_right ..).trans (hd.trans ((Nat.le_self_pow (by omega : j-1 ≠ 0) d).trans hCY))) hC
  have hcount : Q*(K*d)^(j-1) ≤ T*Y.card := calc
    _ = (Q*K^(j-1))*d^(j-1) := by rw [mul_pow,Nat.mul_assoc]
    _ ≤ (Q*K^(j-1))*(C*Y.card) := Nat.mul_le_mul_left _ hCY
    _ = (Q*K^(j-1)*C)*Y.card := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [T]; omega)
  have trees (x) (hx : x ∈ X) (Z : Finset W) (hxZ : x ∉ Z) (hZ : Z.card ≤ B+1) :
      Nonempty (Broom (G:=G) h s Y Z) ∧ Nonempty (Broom (G:=G) h 0 Y Z) := by
    obtain ⟨A,hA,hmany⟩ := broom_inputs (hM.trans_le hY) hS (hrich x hx) hcount
    have hrQ : Qr ≤ Q := by dsimp only [Q]; omega
    have hlQ : Ql ≤ Q := by dsimp only [Q]; omega
    exact ⟨right W G (K*d) x Y Z A hD hxZ hZ hA ((Nat.mul_le_mul_right _ hrQ).trans_lt hmany),
      left W G (K*d) x Y Z A hD hxZ hZ hA ((Nat.mul_le_mul_right _ hlQ).trans_lt hmany)⟩
  obtain ⟨A,hstart,hterm⟩ := obtain_scaffold J (r:=r) hh iv ie hv
    (show B+h+1 ≤ X.card from (show B+h+1 ≤ M by dsimp only [M]; omega).trans hX) hadj trees
  have link (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (Z : Finset W) (hZ : Z.card ≤ M) :
      Clean G j x y Z := by
    apply rich_clean hj0 hS hit (hrich x hx y hy) Z
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hZ)).trans
      (show M*(j-1)*L^2 ≤ T by dsimp only [T]; omega)
  apply hfree
  apply contains_of_scaffold hlen A
  intro e Z hZ
  exact chain hj0 hX hY link hr (hstart e) (hterm e) (A.ends_ne e) Z (by dsimp only [M]; omega)

end Erdos571.Work
