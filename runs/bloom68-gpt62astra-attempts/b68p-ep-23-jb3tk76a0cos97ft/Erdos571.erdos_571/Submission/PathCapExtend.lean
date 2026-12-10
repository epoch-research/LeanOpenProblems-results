import Submission.PathCapFamily
import Submission.PathCapRoute

/-! # Lengthening at parity-corrected marks

The recursive call is on an *occurring* endpoint pair. Its left end has
been moved by two new edges: first choose the interior (and hence the
parent) afresh, then refill the leaf at that very parent. For the initial
odd corrections keep both parent labels and replace the odd ends at once.
-/
namespace E571.PathCap
open Finset SimpleGraph
variable {n j U : ℕ} {H : Host n} {S : Finset (Path H j)}

namespace Clean
/-- All even padding can be allocated on the left. The forbidden set can
include either endpoint. No edge from the original observation is assumed fresh. -/
theorem even_route (C : Clean S U) (hj : 2 ≤ j) (t : ℕ) (p : Path H j) (hp : p ∈ S)
    (X : Finset (Fin n)) (room : #X+2*t ≤ U) : Route H (j+2*t) (p.pt 0) (p.pt j) X := by
  induction t generalizing p X with
  | zero =>
    obtain ⟨q,_,he,hq⟩ := C.interior p hp X (by omega)
    simpa only [Nat.mul_zero,Nat.add_zero] using
      (show Route H j (p.pt 0) (p.pt j) X from ⟨q,congrArg Prod.fst he,congrArg Prod.snd he,hq⟩)
  | succ t ih =>
    let x := p.pt 0
    let z := p.pt j
    let X₁ := insert x X
    have size₁ : #X₁ ≤ #X+1 := card_insert_le ..
    obtain ⟨q,hq,he,fresh⟩ := C.interior p hp X₁ (by omega)
    have q₀ : q.pt 0 = x := congrArg Prod.fst he
    have qj : q.pt j = z := congrArg Prod.snd he
    let u := q.pt 1
    have xu : H.G.Adj x u := q₀ ▸ q.next 0 (by omega)
    have hu : u ∉ X := fun h => fresh 1 (by omega) (by omega) (mem_insert_of_mem h)
    have uz : u ≠ z := fun e => by have := q.pt_inj (by omega) le_rfl (e.trans qj.symm); omega
    let X₂ := insert u X₁
    have size₂ : #X₂ ≤ #X₁+1 := card_insert_le ..
    obtain ⟨s,hs,frameEq,left,_⟩ := C.refill q hq 1 0 le_rfl (by omega) (by omega) X₂ (by omega)
    have same := (frame_eq_iff _).mp frameEq
    have s₁ : s.pt 1 = u := same 1 le_rfl (by omega)
    have sj : s.pt j = z := (same j (by omega) (by omega)).trans qj
    have us : H.G.Adj u (s.pt 0) := s₁ ▸ (s.next 0 (by omega)).symm
    have hs₀ : s.pt 0 ∉ X₁ := fun h => left rfl (mem_insert_of_mem h)
    have tailPath := ih s hs X₂ (by omega)
    rw [sj] at tailPath
    have path₁ : Route H (j+2*t+1) u z X₁ := tailPath.cons us uz hs₀
    have xz : x ≠ z := fun e => by have := p.pt_inj (Nat.zero_le _) le_rfl e; omega
    simpa only [show j+2*(t+1) = j+2*t+1+1 by omega] using path₁.cons xu xz hu

/-- Both odd ends are refilled off a *common* frame. Even ends stay put.
Only the new odd ends and edges to their respective marks are retained;
old frame interiors may meet `X`. -/
theorem corrected_route (C : Clean S U) (hj : 2 ≤ j) (p : Path H j) (hp : p ∈ S)
    {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (sep : a < j-b) (t : ℕ) (X : Finset (Fin n))
    (room : #X+2*t+2 ≤ U) : Route H (j+a+b+2*t) (p.pt a) (p.pt (j-b)) X := by
  let y := p.pt a
  let z := p.pt (j-b)
  let X₁ := insert z X
  let X₂ := insert y X₁
  have bound₁ : #X₁ ≤ #X+1 := card_insert_le ..
  have bound₂ : #X₂ ≤ #X₁+1 := card_insert_le ..
  obtain ⟨q,hq,he,lf,rt⟩ := C.refill p hp a b ha hb (by omega) X₂ (by omega)
  have same := (frame_eq_iff _).mp he
  have active : q.pt a = y := same a le_rfl sep.le
  have permanent : q.pt (j-b) = z := same _ sep.le le_rfl
  have tailPath := C.even_route hj t q hq X₂ (by omega)
  have path₁ : Route H (j+2*t+a) y (q.pt j) X₁ := by
    by_cases h : a = 0
    · rw [← active,h,Nat.add_zero]; exact tailPath.mono (subset_insert ..)
    · have h₁ : a = 1 := by omega
      have edge : H.G.Adj y (q.pt 0) := by rw [← active,h₁]; exact (q.next 0 (by omega)).symm
      have apart : y ≠ q.pt j := fun e => by have := q.pt_inj (by omega) le_rfl (active.trans e); omega
      rw [h₁]; exact tailPath.cons edge apart (fun hx => lf h₁ (mem_insert_of_mem hx))
  change Route H _ y z X
  rw [show j+a+b+2*t = j+2*t+a+b by omega]
  by_cases h : b = 0
  · rw [h,Nat.add_zero]; rw [h,Nat.sub_zero] at permanent; rw [← permanent]; exact path₁.mono (subset_insert ..)
  · have h₁ : b = 1 := by omega
    have edge : H.G.Adj (q.pt j) z := by
      rw [← permanent]; simpa only [show j-b+1 = j by omega] using (q.next (j-b) (by omega)).symm
    have apart : z ≠ y := fun e => by have := p.pt_inj (Nat.sub_le ..) (by omega) e; omega
    rw [h₁]; exact path₁.snoc edge apart (fun hx => rt h₁ (mem_insert_of_mem (mem_insert_of_mem hx)))

end Clean
end E571.PathCap
