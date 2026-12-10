import Submission.MenuToFrames9
import Submission.WireMenu13
import Submission.PaletteParams16
import Submission.PacketCore31
import Submission.MacroRoots27

/-! # A full rich-menu copy from an embedded set of routable logical roots -/

namespace Erdos713.MenuCompletion
open Finset SimpleGraph Collar Reroute RichInterface
open scoped Classical
variable {I X Y V : Type*} [Fintype I] [Fintype X] [Fintype Y] [Fintype V]

/-- Use unconditional rich menus at every vertex of the point-side and light menus
at every vertex of the line-side. Good endpoint branches can then be completed
along the non-Fano incidences with disjoint labelled packets and all required collars. -/
theorem copy_from_branches (xend : I → Fin 7) (yend : I → Fin 9)
    (hrow : ∀e, xend e ∈ DRC.NFrows (yend e)) (hI : Fintype.card I ≤ 63)
    (G : SimpleGraph V) (R : X → Y → Prop) (ix : X ↪ V) (iy : Y ↪ V)
    (sub : ∀ ⦃x y⦄, R x y → G.Adj (ix x) (iy y)) (sides : ∀ x y, ix x ≠ iy y)
    (b T L₀ d J cap : ℕ) (hcap : (16 + 3 * Fintype.card I)*(1+J) ≤ cap)
    (hJ : ∀v, (PaletteParams.conf G T v).card ≤ J)
    (br : DRC.Branches (PacketCore.endpoints R cap) ix iy (PaletteParams.conf G T))
    (mx : ∀x, Nonempty (Menu G (2*b+10001) T L₀ d (ix x) False))
    (my : ∀y, Nonempty (Menu G (2*b+10001) T L₀ d (iy y) True))
    (hsmall : Fintype.card (Ctr (Fin 7) (Fin 9) I)^2 *
      (2*(2*b+10001)+1+Fintype.card (Ctr (Fin 7) (Fin 9) I⊕I))*(L₀+T) < d)
    (hfill : fillBound (Fin 7) (Fin 9) I (width b) ≤ T) : gadget xend yend (width b) ⊑ G := by
  classical
  let C := Ctr (Fin 7) (Fin 9) I
  let _ : Nontrivial C := nontrivial_of_ne (Ctr.point (P:=Fin 7) (L:=Fin 9) (I:=I) 0) (.line 0) (by intro h; cases h)
  obtain ⟨a,l,hiai,far₀,links⟩ := br
  obtain ⟨port,post,hinj,h1,h2,h3,hsep⟩ := WireFill.assemble xend yend R ix iy sides
    (PaletteParams.conf G T) (fun _ _ h ↦ (PaletteParams.conf_symm).mp h) hJ
    (show _ ≤ cap by simpa [Nat.mul_comm 3] using hcap) a l
    (fun i j h ↦ ⟨fun he ↦ h (hiai he),far₀ _ _ h⟩) (by
      intro e A B ha hb
      have hroute := (PacketCore.mem_endpoints R).mp (links (xend e) (yend e) (hrow e))
      obtain ⟨p,u,v,hp,hu,hv,_,_,_,hne,hxu,hxv,hpu,hpv,hpl⟩ := hroute A B ha hb
      exact ⟨p,u,v,hp,hu,hv,hne,hxu,hxv,hpu,hpv,hpl⟩)
  obtain ⟨leg,split,ew⟩ := WireFill.wire_arcs xend yend sub h1 h2 h3
  let root := WireFill.rootLabel ix iy a l post
  let core : C⊕I → V := Sum.elim root (ix ∘ port)
  let r := 2*b+10001
  let MM (v:V) (g:Prop) := Menu G r T L₀ d v g
  have weaken {v:V} {A B:Prop} (h : B → A) (m:MM v A) : MM v B :=
    {m with few := fun hB ↦ m.few (h hB)}
  let m := WireFill.atCtrPaired (Menu:=MM) (@weaken) ix iy a l post
    (fun x ↦ (mx x).some) (fun y ↦ (my y).some)
  apply copy_of_menus G xend yend core hinj leg split ew WireFill.mate WireFill.mate_mate
    (PaletteParams.support G T) r T (width b) L₀ d ((r+3)/4) _ _ m
    (by simpa [r,Nat.mul_right_comm] using hsmall) (by omega)
    (WireFill.nf_width_budget b hI) hfill
  · intro x w _ h
    apply mem_insert_of_mem
    apply (HeavyKST.mem_partners G (T + 1) x w).2
    simpa only [HeavyKST.codeg_eq_card_filter, Reroute.cn] using Nat.succ_le_of_lt h
  · intro i j hij hp
    exact PaletteParams.not_conf_disjoint (hsep i j (Ne.symm hij) hp).2

end Erdos713.MenuCompletion
