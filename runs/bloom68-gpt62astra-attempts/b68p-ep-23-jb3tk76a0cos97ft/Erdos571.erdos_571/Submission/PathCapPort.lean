import Submission.PathCapSuffix
import Submission.PathCapFresh
import Submission.PathCapExtend
import Submission.PathCapSide

/-! # The long-path cap on one active port

`B` is the caller's final avoidance budget. The internal work budget covers
the corrected endpoints and the two new labels in every even move. The scale
for typicality and the size of the neighbour pool is independent of `B,A,M`.
-/
namespace E571.PathCap
open Finset SimpleGraph
noncomputable section
variable {n j ℓ B A d K L M : ℕ} {H : Host n}

open scoped Classical in
/-- Reusable output. `ample` quantifies over forbidden sets *inside* the
quantifier over the chosen pool, with no need to exclude the endpoints. -/
structure Port (H : Host n) (ℓ B d C : ℕ) (s : Bool) (E : Finset (Fin n)) where
  anchor : Fin n
  mark : Fin n
  Y : Finset (Fin n)
  typical : anchor ∉ E
  distinct : mark ≠ anchor
  neighbors : Y ⊆ H.G.neighborFinset anchor
  many : d ≤ C * #Y
  permanent : mark ∉ Y
  anchor_side : H.side anchor = !s
  mark_side : H.side mark = Chain.turn s ℓ
  active_side : ∀ y ∈ Y, H.side y = s
  ample : ∀ y ∈ Y, Ample H ℓ B y mark

def workBudget (ℓ B : ℕ) := B+ℓ+2

def degreeFloor (K L j ℓ B : ℕ) := workBudget ℓ B * scale K L j

def tupleFloor (j ℓ B A : ℕ) := 2*((j+1)*workBudget ℓ B*A)

/-- Version with independent minimum-degree and endpoint-fibre thresholds.
`ℓ = j+a+b+2*t` records the actual even padding and permits `ℓ = j`. -/
theorem cap_of_padding (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K) (hj : 3 ≤ j)
    (F : Finset (Path H j)) (s : Bool) (oriented : ∀ p ∈ F, H.side (p.pt 0) = s)
    (dense : n*d^j ≤ L*#F) (pin : OnePin F A) (heavy : Heavy F M)
    (enoughD : degreeFloor K L j ℓ B ≤ d) (enoughM : tupleFloor j ℓ B A ≤ M)
    {a b t : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (sep : a+1 < j-b) (len : ℓ = j+a+b+2*t)
    (E : Finset (Fin n)) (small : scale K L j * #E ≤ n) :
    Nonempty (Port H ℓ B d (scale K L j) (Chain.turn s a) E) := by
  classical
  obtain ⟨S,hS,rich,mass⟩ := prune_dense reg F (by omega) dense heavy
  have clean := rich.clean (U := workBudget ℓ B) (fun x => (reg x).2.trans (by gcongr; omega)) (pin.mono hS)
    (by unfold tupleFloor at enoughM; omega) ((Nat.le_div_iff_mul_le (scale_pos ..)).mpr enoughD)
  obtain ⟨p,hp,typ,Y,many,ato⟩ := select_suffix hn hd reg S mass (a := a) (by omega) E small
  let v := p.pt (a+1)
  let z := p.pt (j-b)
  let active := Chain.turn s a
  have props (y) (hy : y ∈ Y) : H.G.Adj v y ∧ H.side y = active ∧ y ≠ z ∧ Ample H ℓ B y z := by
    obtain ⟨q,hq,hy',same⟩ := ato y hy
    have qv : q.pt (a+1) = v := same _ le_rfl (by omega)
    have qz : q.pt (j-b) = z := same _ sep.le (Nat.sub_le ..)
    refine ⟨qv ▸ hy' ▸ (q.next a (by omega)).symm,?_,?_,?_⟩
    · rw [← hy',q.side_pt (by omega),oriented q (hS hq)]
    · intro he; have := q.pt_inj (by omega) (Nat.sub_le ..) (hy'.trans (he.trans qz.symm)); omega
    · intro X hX; rw [← hy',← qz,len]; exact clean.corrected_route (by omega) q hq ha hb (by omega) t X
        (by unfold workBudget; omega)
  have ne : 0 < #Y := by
    by_contra! h; have hz : #Y = 0 := Nat.eq_zero_of_le_zero h
    rw [hz,Nat.mul_zero] at many; omega
  obtain ⟨y,hy⟩ := card_pos.mp ne
  have h := props y hy
  obtain ⟨r,first,last,_⟩ := h.2.2.2 ∅ (by simp)
  exact ⟨{
    anchor := v, mark := z, Y := Y, typical := typ,
    distinct := fun e => by have := p.pt_inj (Nat.sub_le ..) (by omega) e; omega
    neighbors := fun y hy => (H.G.mem_neighborFinset v y).mpr (props y hy).1
    many := many, permanent := fun hz => (props z hz).2.2.1 rfl
    anchor_side := (show ∀ u w : Bool, u ≠ w → u = !w by decide) _ _ (fun e => H.apart h.1 (e.trans h.2.1.symm))
    mark_side := by rw [← last,r.side_pt le_rfl,first,h.2.1]
    active_side := fun y hy => (props y hy).2.1
    ample := fun y hy => (props y hy).2.2.2 }⟩

end
end E571.PathCap
