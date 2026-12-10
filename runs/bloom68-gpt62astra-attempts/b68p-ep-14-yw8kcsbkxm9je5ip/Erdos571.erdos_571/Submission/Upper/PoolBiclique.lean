import Submission.Upper.PoolGroups
import Submission.Upper.PoolLifts

/-! Grouped biclique at length two. Freeze one ordinary neighborhood (in
fact only the rectangle bounds are needed). High-degree candidates rich to
one anchor have a last-edge board. Sample entire padded two-level groups
there and fix the trace of a common column on their leaves. Trimming gives
fresh grouped ports on the first side and leaves a full-scale second pool
with its own ordinary last-edge board. -/

namespace Erdos571.Local.Pool
open Finset SimpleGraph Batch

/-- All padding, packing and minimum-degree requirements precede the host.
No minimum host degree or lower bound on the size of a codegree fiber in an
arbitrarily restricted set is assumed. -/
theorem grouped (N : Type) [Fintype N] (w d M C : ℕ) :
    ∃ s₀ : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s D : ℕ},
      s₀ ≤ s → (∀ v, G.degree v ≤ D) → Rectangle G 1 s D C →
      ∃ Y : Finset V, ∃ W : Twigs G N w d, Nonempty (Board G Y M) ∧
        ∀ i j l, ∀ y ∈ Y, RichEnds G 2 s (W.leaf i j l) y := by
  classical
  let A := 2*(2*C)
  let c₀ := (2*C)*A
  let b := (2*(2*A))*(Fintype.card N+w+d+1)+1
  let M₀ := Fintype.card (TwigPos (Fin b) b b)+1
  let c := A * 2^(b*(b*b))
  refine ⟨(c₀+1)*M₀+(c+1)*M+1,?_⟩
  intro V _ G _ s D hs deg E
  let R := RichEnds G 2 s
  have rights : E.right.card ≤ D := by simpa only [pow_one] using E.right_le
  obtain ⟨U,_,big,high⟩ := popular E.left E.right R E.left_le rights (by simpa only [pow_one] using E.mass)
  have nU : U.Nonempty := by by_contra! hn; simp [hn] at big
  have revmass : D*U.card < (2*C)*∑ y ∈ E.right, (nbr U (Function.swap R) y).card := by
    rw [← sum_swap,mul_sum,Nat.mul_comm D]; simpa using sum_lt_sum_of_nonempty nU high
  obtain ⟨P,_,np,okay⟩ := popular E.right U (Function.swap R) rights le_rfl revmass
  obtain ⟨y,hy⟩ : P.Nonempty := by by_contra! hn; simp [hn] at np
  let U₀ := nbr U (Function.swap R) y
  have lin : D < c₀*U₀.card := big.trans_le <| (Nat.mul_le_mul_left _ (okay y hy).le).trans_eq (Nat.mul_assoc ..).symm
  have pos : U₀.Nonempty := by by_contra! hn; simp [hn] at lin
  obtain ⟨B₀⟩ := last_board (m := 1) (by decide) deg y U₀ pos (fun _ hz ↦ Middle.rich_reverse (mem_nbr.mp hz).2)
    (by simpa only [pow_one] using lin.le) (show (c₀+1)*M₀ < s by omega)
  obtain ⟨W,win⟩ := B₀.twigs (show Fintype.card (TwigPos (Fin b) b b) < M₀ from Nat.lt_succ_self _)
  let J := Fin b × Fin b × Fin b
  let leaf (p : J) := W.leaf p.1 p.2.1 p.2.2
  let _ : NeZero b := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨T,_,Y,_,tSize,poolSize,complete⟩ := pattern (univ : Finset J) E.right (fun p y ↦ R (leaf p) y)
    univ_nonempty rights (fun p _ ↦ high (leaf p) (mem_nbr.mp (win p.1 p.2.1 p.2.2)).1)
  have sizeJ : (univ : Finset J).card = b*(b*b) := by simp [J]
  rw [sizeJ] at tSize poolSize
  have gt : (2*A)*Fintype.card N ≤ b := by dsimp [b]; nlinarith only [Nat.zero_le ((2*A)*(w+d+1)),Nat.zero_le ((2*A)*(Fintype.card N+w+d+1))]
  have bt : (2*(2*A))*w ≤ b := (Nat.mul_le_mul_left _ (by omega : w ≤ Fintype.card N+w+d+1)).trans (Nat.le_succ _)
  have lt : (2*(2*A))*d ≤ b := (Nat.mul_le_mul_left _ (by omega : d ≤ Fintype.card N+w+d+1)).trans (Nat.le_succ _)
  obtain ⟨Z,hZ⟩ := trim W T tSize gt bt lt
  obtain ⟨p,hp⟩ : T.Nonempty := by by_contra! hn; simp [hn] at tSize
  have nY : Y.Nonempty := by by_contra! hn; simp [hn] at poolSize
  obtain ⟨B⟩ := last_board (m := 1) (by decide) deg (leaf p) Y nY (complete p hp)
    (by simpa only [pow_one] using poolSize.le) (show (c+1)*M < s by omega)
  refine ⟨Y,Z,⟨B⟩,?_⟩
  intro i j l y hy
  obtain ⟨p,hp,eq⟩ := hZ i j l
  rw [eq]; exact complete p hp y hy

end Erdos571.Local.Pool
