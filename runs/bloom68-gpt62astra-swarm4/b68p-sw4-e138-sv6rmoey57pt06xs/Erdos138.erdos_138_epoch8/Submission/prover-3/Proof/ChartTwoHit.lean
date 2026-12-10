import Submission.Proof.ChartDefs

/-! The full address has multiplicity at most two on every ordinary row;
the slots witnessing a hypothetical third hit need not be consecutive. -/
namespace Erdos138.Bootstrap
open Finset FiberTransfer

theorem chart_two_hit {m Λ R k L : ℕ} (hΛ : 0<Λ) (hR : 0<R) (hsize : Λ*L < R^m)
    {a d : ℕ} (hf : Fits L k a d) (x : ChartLabel m) :
    (univ.filter (fun j : Fin k ↦ chartTag m Λ R k (a+j.val*d) = x)).card ≤ 2 := by
  classical
  let S := univ.filter fun j : Fin k ↦ chartTag m Λ R k (a+j.val*d) = x
  change S.card ≤ 2
  by_contra! h
  have h3 : 3 ≤ S.card := by omega
  let e := S.orderEmbOfCardLe h3
  let n (j : Fin k) := Λ*(a+j.val*d)
  have htag (i : Fin 3) : chartTag m Λ R k (a+(e i).val*d) = x :=
    (mem_filter.mp (S.orderEmbOfCardLe_mem h3 i)).2
  have hcoord (u v : Fin 3) (i : ℕ) (hi : 0 < i) (him : i < m) :
      mesh (8*k) (n (e u)) R i = mesh (8*k) (n (e v)) R i := by
    let b : Fin (m-1) := ⟨i-1, by omega⟩
    have hh := congrFun (congrArg Prod.fst ((htag u).trans (htag v).symm)) b
    change mesh _ _ _ (i-1+1) = mesh _ _ _ (i-1+1) at hh
    rwa [show i-1+1=i by omega] at hh
  have hnorm (u v : Fin 3) : digitNorm (n (e u)) R m = digitNorm (n (e v)) R m :=
    congrArg Prod.snd ((htag u).trans (htag v).symm)
  have hlt (j : Fin k) : n j < R^m := (Nat.mul_le_mul_left Λ (mem_Icc.mp (hf.2 j)).2).trans_lt hsize
  have h01 : (e 0).val < (e 1).val := e.strictMono (by decide : (0:Fin 3)<1)
  have h12 : (e 1).val < (e 2).val := e.strictMono (by decide : (1:Fin 3)<2)
  have hne : n (e 0) ≠ n (e 2) := (Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (h01.trans h12) hf.1) _) hΛ).ne
  apply not_three_equal hR (a:=(e 2).val-(e 1).val) (b:=(e 1).val-(e 0).val)
    (by omega) (by omega) (K:=8*k) (by have := (e 2).isLt; omega)
    (hlt _) (hlt _) (hlt _) hne ?_ (hcoord 0 1) (hcoord 2 1) ⟨hnorm 0 1, hnorm 2 1⟩
  dsimp only [n]
  zify [h12.le,h01.le]
  ring

end Erdos138.Bootstrap
