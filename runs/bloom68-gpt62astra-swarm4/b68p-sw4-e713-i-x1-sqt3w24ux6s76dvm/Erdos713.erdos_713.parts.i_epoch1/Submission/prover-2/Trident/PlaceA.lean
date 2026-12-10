import Submission.Trident.PlaceLocal
import Submission.Trident.Reserve

/-!
# Placement from heavy pairs (§2A)

Write `N = Fintype.card T.Vertex`. The center estimate needs only
`D < (B-N)*(U.card-N)`, *not* `D < U.card`. Thus a pool of order `c√n` matches a degree
bound `K√n` by choosing a sufficiently large **fixed** `B`. No request cap is needed here.
-/

namespace Trident.Place
open SimpleGraph Finset

variable {V : Type*} [Fintype V] {r b p : ℕ} (T : Fan r b p) (G : SimpleGraph V)

open Classical in
/-- Finite heavy-pair placement. All red images are fixed in advance. -/
theorem placeA_copy (red : Fin r ↪ V) (U : Finset V) (B D : ℕ)
    (hdeg : ∀ v, G.degree v ≤ D) (hweight : ∀ i u, u ∈ U → B ≤ w G (red i) u)
    (hB : 2 * Fintype.card T.Vertex + 3 ≤ B) (hsize : Fintype.card T.Vertex < U.card)
    (hslack : D < (B - Fintype.card T.Vertex) * (U.card - Fintype.card T.Vertex)) :
    PoolCopy T G red U := by
  classical
  let N := Fintype.card T.Vertex
  apply copy_of_blocks
  intro q F hF
  let W := U \ F
  have hWcard : U.card - N ≤ W.card := (Nat.sub_le_sub_left hF _).trans (le_card_sdiff F U)
  have hW : W.Nonempty := card_pos.mp ((Nat.sub_pos_iff_lt.mpr hsize).trans_le hWcard)
  obtain ⟨H⟩ := exists_head T G red W F hW (fun z => by
    obtain ⟨l,hl,hfresh,htrace⟩ := Reserve.exists_fresh_trace G (red (T.owner z)) W F B D 1
      (hdeg _) (fun u hu => hweight _ _ (mem_sdiff.mp hu).1)
      (by rw [one_mul]; exact hslack.trans_le (Nat.mul_le_mul (Nat.sub_le_sub_left hF _) hWcard))
    exact ⟨l,(G.mem_neighborFinset _ _).mp hl,hfresh,htrace⟩) q
  let S := F ∪ (univ.map H.blue) ∪ (univ.map H.center)
  have hS : S.card ≤ N + 3 := by
    have h₁ := card_union_le F (univ.map H.blue)
    have h₂ := card_union_le (F ∪ univ.map H.blue) (univ.map H.center)
    simp only [card_map,card_univ] at h₁ h₂
    have hb := blue_card T q
    have hc := center_card T q
    change F.card ≤ N at hF
    dsimp only [S]; omega
  let L (a : Lows T q) := cn G (red a.1) (H.blue a.2.1) \ S
  obtain ⟨lo,hlo⟩ := allocate L (by
    intro a
    have hw := hweight a.1 (H.blue a.2.1) (mem_sdiff.mp (H.mem a.2.1)).1
    change B ≤ (cn G (red a.1) (H.blue a.2.1)).card at hw
    apply le_trans _ (le_card_sdiff S _)
    have ht : Fintype.card (Lows T q) ≤ N := lows_card T q
    change 2*N+3 ≤ B at hB
    omega)
  apply finish_block T G H sdiff_subset (fun _ hu => (mem_sdiff.mp hu).2) lo
    (fun a => (mem_sdiff.mp (hlo a)).1)
  · intro a ha
    exact (mem_sdiff.mp (hlo a)).2 (mem_union_left _ (mem_union_left _ ha))
  · intro a j h
    exact (mem_sdiff.mp (hlo a)).2 (mem_union_left _ (mem_union_right _
      (mem_map.mpr ⟨j,mem_univ _,h.symm⟩)))
  · intro a z h
    exact (mem_sdiff.mp (hlo a)).2 (mem_union_right _ (mem_map.mpr ⟨z,mem_univ _,h.symm⟩))

/-- One fixed budget usable in both `Reserve.reserveA_ready` and `Reserve.reserveB_ready`. -/
def budget : ℕ := 2 * Fintype.card T.Vertex + 3

open Classical in
/-- Adapter for the exact finite inequalities produced by `Reserve.reserveA_ready`. -/
theorem placeA_of_reserve {red : Fin r ↪ V} {U : Finset V} {B P K D : ℕ} {x : V}
    (h : Reserve.MasterReserve G B P K D x red U) (hdeg : ∀ v, G.degree v ≤ D)
    (hsize : 2 * budget T < U.card)
    (hslack : budget T * D < (B - budget T) * (U.card - budget T)) : PoolCopy T G red U := by
  classical
  have hN : Fintype.card T.Vertex ≤ budget T := by unfold budget; omega
  have hB : budget T < B := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn,zero_mul] at hslack
    omega
  apply placeA_copy T G red U B D hdeg (fun i u hu => (h.cross i u hu).2) hB.le (by omega)
  calc
    D ≤ budget T * D := Nat.le_mul_of_pos_left D (by unfold budget; omega)
    _ < _ := hslack
    _ ≤ _ := Nat.mul_le_mul (Nat.sub_le_sub_left hN _) (Nat.sub_le_sub_left hN _)

end Trident.Place
