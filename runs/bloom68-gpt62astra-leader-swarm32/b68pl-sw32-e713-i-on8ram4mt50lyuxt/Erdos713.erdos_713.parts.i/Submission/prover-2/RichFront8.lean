import Submission.BookMenus1
import Submission.BookLayout12
import Submission.PacketCoreBridge8

/-! # Rich directed core or small deletion to book-freeness -/

namespace Erdos713.RichFront

open Finset SimpleGraph
open scoped Classical

/-- Package the finite branch split after degree truncation. Here `r` is the
largest *allowed* book; palettes along the directed core have `r + 1` pages.
The returned menus are heavy at tails and light at heads as required. -/
theorem clean_or_core {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r T d D : ℕ) (loss : ℝ) (hD : ∀ v, G.degree v ≤ D)
    (hscale : (16 : ℝ) * d * (Fintype.card V : ℝ) ≤ loss) :
    (∃ J : SimpleGraph V, J ≤ G ∧ BookCount.BookFree J r ∧
      (G.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + loss) ∨
    ∃ (X Y : Finset V) (R : X → Y → Prop), Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      (∀ x y, R x y → G.Adj x.val y.val) ∧
      (∀ x : X, d ≤ (PacketCore.N R x).card ∧ (PacketCore.N R x).card ≤ D) ∧
      (∀ y : Y, d ≤ (PacketCore.P R y).card ∧ (PacketCore.P R y).card ≤ D) ∧
      loss < 16*(X.card : ℝ)*D ∧ loss < 16*(Y.card : ℝ)*D ∧
      (∀ x : X, Nonempty (RichInterface.Menu G (r+1) T (3*(r+1)+1) d x.val False)) ∧
      (∀ y : Y, Nonempty (RichInterface.Menu G (r+1) T (3*(r+1)+1) d y.val True)) := by
  classical
  obtain ⟨C,E,hCG,hNo,hCE,hE,hS⟩ := BookOrient.delete_or_menus G (r+1) T
  by_cases hC : (C.card : ℝ) ≤ loss
  · left
    refine ⟨G.deleteEdges C, deleteEdges_le _, (BookCount.bookFree_iff_noBook _ _).mpr hNo, ?_⟩
    have hm : (G.deleteEdges C).edgeFinset.card + C.card = G.edgeFinset.card := by
      rw [edgeFinset_deleteEdges, card_sdiff_of_subset hCG]
      exact Nat.sub_add_cancel (card_le_card hCG)
    calc (G.edgeFinset.card : ℝ) = (G.deleteEdges C).edgeFinset.card + C.card := by exact_mod_cast hm.symm
         _ ≤ _ := add_le_add_right hC _
    gcongr
  · right
    have hCE' : (C.card : ℝ) ≤ 2 * (E.card : ℝ) := by exact_mod_cast hCE
    have hl : loss < 2 * (E.card : ℝ) := (lt_of_not_ge hC).trans_le hCE'
    have hEpos : 0 < E.card := by
      have : 0 < (E.card : ℝ) := by
        have hnon : (0:ℝ) ≤ 16*(d:ℝ)*(Fintype.card V : ℝ) := by positivity
        linarith
      exact_mod_cast this
    have hd : 8 * (d * Fintype.card V) ≤ E.card := by
      have : (8:ℝ) * ((d:ℝ) * Fintype.card V) ≤ (E.card : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨X,Y,hXY,hX,hY,hx,hy,-,hmX,hmY⟩ :=
      PacketCoreBridge8.exists_packet_core_rows G E d D hE hEpos hd hD
    let R := OrientedCore.coreRel E X Y
    have hR : ∀ x y, R x y → (x.val,y.val) ∈ E := fun _ _ ↦ id
    obtain ⟨hmx,hmy⟩ := BookOrient.menus_of_cut (d:=d) hS R hR
      (fun x ↦ by
        convert! (hx x).1 using 2)
      (fun y ↦ by
        convert! (hy y).1 using 2)
    refine ⟨X,Y,R,hXY,hX,hY, fun x y h ↦ hE _ (hR x y h), hx,hy,?_,?_,hmx,hmy⟩
    · have he : (E.card:ℝ) ≤ 8*((X.card:ℝ)*D) := by exact_mod_cast hmX
      linarith
    · have he : (E.card:ℝ) ≤ 8*((Y.card:ℝ)*D) := by exact_mod_cast hmY
      linarith

end Erdos713.RichFront

