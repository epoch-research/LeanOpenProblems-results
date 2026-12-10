import Submission.Upper.PoolFrame
import Submission.Upper.PoolLifts

/-! For `2*j ≤ k`, a bounded list of pins shares a pool on the full
`D^(j-1)` scale. In its last-edge board put the star blocks with the
appropriate parity. Each requested link admits two `j`-lifts and a movable
ordinary residual arm, all fresh off its ends. -/

namespace Erdos571.Local.Pool
open Finset SimpleGraph Batch Hub Bounce

variable {h k t m : ℕ} (a : Hubs h → ℕ)

theorem few_long (hm : 0 < m) (hk : (m+1)+(m+1) ≤ k)
    (prev : ∀ d, 2 ≤ d → d ≤ m → Few (Alg.cleanPower (template a k) t) d) :
    Few (Alg.cleanPower (template a k) t) (m+1) := by
  classical
  apply few_of_rectangles prev
  intro C
  let j := m+1
  let r := k-(j+j)
  have len : j+j+r = k := Nat.add_sub_of_le hk
  let Q := liftSize a k t+1
  let L := k*Q+r
  let M := L+3+Fintype.card (StarPos (Root a) (t+1))
  let g := L+3
  let b := (2*(2*C))*g+1
  let c := (2*(2*C))*2^b
  let s := (c+1)*M+L+j+2
  refine ⟨s,(2*C)*b,?_⟩
  intro n D G _ hD deg E
  let R := RichEnds G j s
  obtain ⟨U,_,big,high⟩ := popular E.left E.right R E.left_le E.right_le E.mass
  have hb : b < U.card := Nat.lt_of_mul_lt_mul_left (hD.trans_lt big)
  obtain ⟨sample,sub,eq⟩ := exists_subset_card_eq hb.le
  have pos : sample.Nonempty := card_pos.mp (by rw [eq]; exact Nat.succ_pos _)
  obtain ⟨P,_,Y,_,np,ny,cross⟩ := pattern sample E.right R pos E.right_le (fun x hx ↦ high x (sub hx))
  rw [eq] at np ny
  have ng : g < P.card := Nat.lt_of_mul_lt_mul_left (show (2*(2*C))*g < (2*(2*C))*P.card by omega)
  obtain ⟨pin,hp⟩ := card_pos.mp (Nat.zero_le g |>.trans_lt ng)
  have nonemptyY : Y.Nonempty := by by_contra! hn; simp [hn] at ny
  obtain ⟨B⟩ := last_board hm deg pin Y nonemptyY (cross pin hp) ny.le (show (c+1)*M < s by dsimp [s]; omega)
  let side (u : Root a) := if color u then parity r else false
  obtain ⟨S,ls,_⟩ := B.stars side ∅ (show (∅ : Finset (Fin n)).card + Fintype.card (StarPos (Root a) (t+1)) < M by simp [M])
  apply Frame.realize (Q := Q) _ (by omega) (Nat.lt_succ_self _)
  apply S.frame
  intro u v hu hv i l
  let x := S.name (u,some i)
  let y := S.name (v,some l)
  have hx : x ∈ Y := B.ports (by simpa only [side,hu,Bool.false_eq_true,if_false] using ls u i)
  have hy : y ∈ B.side (parity r) := by simpa only [side,hv,if_true] using ls v l
  have ne : x ≠ y := by
    intro eq
    obtain rfl : u = v := congrArg Prod.fst (S.name.injective eq)
    simp_all
  apply pack_draw
  intro T hT
  have draw := B.extend (b := j+j) (x := x) (L := L) (by dsimp [M]; omega) (fun z hz nz F hF ↦
    double_draw cross hx (B.ports hz) nz (Nat.succ_pos _) F (by dsimp [g] at ng; omega) (by dsimp [s]; omega)) r hy ne T
      (by dsimp [L]; omega)
  simpa only [len] using draw

end Erdos571.Local.Pool
