import Submission.Proof.Group127Transfer

/-! # Selected-group packet supply as a single interface

The nonemptiness and weight of the prime bank are *conclusions*. The
slot alphabet only has to bound `2*S_i`. It is not an upper bound on q,
the common modulus, the forced defect or the global representative. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 Packet126 LinePack125
open scoped BigOperators
noncomputable section
variable (F : Family)

theorem alphabet {g : Key F.r} (pos : ∀ i, 0<g.S i) {V : ℕ} (ub : ∀ i, 2*g.S i ≤ V) (i) (x : Fin ((population g pos).len i)) :
    (population g pos).name i x < V := by
  have hx : x.val < g.S i := x.isLt
  change g.S i+x.val<V; have := ub i; omega

theorem selected_high {J V : ℕ} [NeZero J] {N b k H R : ℕ} {P δ : ℝ} {g : Key F.r} {I O : Finset ℕ}
    (sel : Selected F N b (k+1) H R O δ g I) (dt : 0<δ) (pp : 0<P) (hV : 0<V)
    (ub : ∀ i, 2*g.S i ≤ V) (owners : ∀ p ∈ I, p.Prime ∧ F.cap<p ∧ P≤p ∧ (p:ℝ)<2*P ∧ 2*H<p)
    (mesh : gridError N b (k+1) J g.h g.Q ≤ δ) :
    let pos := (box_spec F (group_box F sel.group)).2.1; let bd := alphabet F pos ub
    let w := glyph g.m R; let W := ruleWeight (J:=J) F N b (k+1) H P g
    6*δ*g.Q ≤ ((targets F g).card:ℝ) ∧ ∃ ne : (targets F g).Nonempty, ∀ p ∈ I,
      5*δ ≤ ‖𝔼 q ∈ ints g.Q, ginner (J:=J) F N b (k+1) H R P g p q‖ ∧
      5*δ ≤ ∑ q ∈ (bank F ne).Q, ((bank F ne).weight q:ℝ) * ‖𝔼 y, (population g pos).integrand bd
        (crtRule g.h W) g.m g.h (gridLabel (J:=J) P p) (residueDigits hV (fun s => w s p)) (fun s => w s p) q y‖ := by
  obtain ⟨p,hp⟩ := sel.ne
  have dn := density F sel.group (owners p hp).2.2.2.2 (sel.absolute p hp)
  have ne := card_pos.mp (Nat.cast_pos.mp ((mul_pos (by positivity : 0<6*δ) (Nat.cast_pos.mpr (box_spec F (group_box F sel.group)).1)).trans_le dn))
  refine ⟨dn,ne,?_⟩; intro p hp
  obtain ⟨pr,ab,lo,hi,sp⟩ := owners p hp
  exact ⟨grid_unsplit F N b k H R pp sel.group pr ab lo hi sp (sel.unsplit p hp) mesh,
    packet_high F N b k H R pp dt sel.group _ _ hV pr ab lo hi sp (sel.absolute p hp) mesh ne⟩

end
end Erdos970.Research.Group127
