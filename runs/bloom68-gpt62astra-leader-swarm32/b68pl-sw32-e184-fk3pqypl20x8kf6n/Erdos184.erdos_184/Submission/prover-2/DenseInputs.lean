import Submission.DensePartition
import Submission.DenseBudget

/-! # Capacity and order bounds for the actual core links

`prepare` instantiates the incidence bounds and small-heavy-set budget on the sets used by
the dense seed. The formula for `shrink` is on the order after adjoining one new portal.
-/
namespace Erdos184.DenseInputs
open Finset SimpleGraph DensePartition DenseBudget

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The particular high-load set and link set selected from an enlarged seed `C ∪ P`. -/
abbrev H (C P : Finset V) (A : ℕ) : Finset V :=
  heavy G C (C ∪ P)ᶜ (scale (Fintype.card V) A 20)

abbrev L (C P : Finset V) (A : ℕ) := links G C (C ∪ P) (H G C P A)

/-- All estimates for the dense post-seed construction on the actual ambient graph. -/
structure Bounds (C P : Finset V) (s A M : ℕ) : Prop where
  room : Room (Fintype.card V) A
  q1_le : scale (Fintype.card V) A 1 ≤ s
  q1_le_core : scale (Fintype.card V) A 1 ≤ C.card
  core_pos : 0 < C.card
  hc_sub : H G C P A ⊆ C
  ce_sub : C ⊆ C ∪ P
  gray_card : (C ∪ P).card ≤ (1+M)*C.card
  heavy_card : (H G C P A).card ≤ scale (Fintype.card V) A 79
  mass : (L G C P A).card ≤ Fintype.card V * scale (Fintype.card V) A 100
  outer_load : ∀ r, ((L G C P A).filter fun e ↦ e.1 = r).card ≤ scale (Fintype.card V) A 20
  inner_load : ∀ b, ((L G C P A).filter fun e ↦ e.2 = b).card ≤ scale (Fintype.card V) A 20
  bins : 3*scale (Fintype.card V) A 20 + (L G C P A).card / scale (Fintype.card V) A 10 + 1
    ≤ scale (Fintype.card V) A 18
  bins_core : 3*scale (Fintype.card V) A 20 + (L G C P A).card / scale (Fintype.card V) A 10 + 1
    ≤ C.card
  shrink : 2*((retained C (H G C P A)).card+1) + C.card ≤ 2*Fintype.card V

/-- Thin-link estimates, directly parameterized by the fields supplied by a `DenseSeed` witness;
no arithmetic side condition beyond the construction's explicit scales is imposed. -/
theorem prepare {C P : Finset V} {s A M : ℕ}
    (room : Room (Fintype.card V) A) (strength : Fintype.card V ≤ A*s)
    (size : s ≤ C.card) (gray_size : P.card ≤ M*C.card)
    (exterior : ∀ y ∉ C ∪ P, degTo G C y ≤ scale (Fintype.card V) A 100) :
    Bounds G C P s A M := by
  let q := Fintype.card V
  let Q := scale q A
  let E := C ∪ P
  let Hi := H G C P A
  let m := (L G C P A).card
  have hHC : Hi ⊆ C := heavy_subset G ..
  have hCE : C ⊆ E := subset_union_left
  have h1 : Q 1 ≤ s := by simpa [Q, q] using (Nat.div_le_of_le_mul strength)
  have hc := h1.trans size
  have hs := DenseBudget.scale_pos room (show 1 ≤ 100 by decide)
  have hCC : C.card ≤ q := card_le_univ _
  have hmt : m ≤ q * Q 100 := links_card_le G hCE exterior
  have hcross : (G.interedges C Eᶜ).card ≤ q * Q 100 :=
    (card_interedges_le_of_degrees G C Eᶜ fun y hy ↦ exterior y (mem_compl.mp hy)).trans
      (Nat.mul_le_mul_right _ (card_le_univ _))
  have hh : Hi.card ≤ Q 79 := DenseBudget.heavy_le room hcross (calc
    _ ≤ Hi.card*(Q 20 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ ≤ _ := heavy_card_mul_succ_le G ..)
  have rb : (retained C Hi).card + 1 ≤ q - C.card + Hi.card + 1 := by
    have := retained_card hHC; omega
  have sh := residual_shrink room hc hCC hh rb
  have hbins := bins_le room hmt
  refine ⟨room,h1,hc,hs.trans_le hc,hHC,hCE,?_,hh,hmt,?_,?_,hbins,
    hbins.trans ((scale_antitone room (show 1 ≤ 18 by decide)).trans hc),?_⟩
  · exact (card_union_le C P).trans (by simpa [Nat.add_mul] using Nat.add_le_add_left gray_size C.card)
  · exact fun r ↦ (link_external_load G exterior r).trans (scale_antitone room (show 20 ≤ 100 by decide))
  · exact link_core_load G C (C ∪ P) (Q 20)
  · change 2*((retained C Hi).card+1)+C.card ≤ 2*q
    omega

universe u z
variable {W : Type u} [Fintype W] [DecidableEq W] {G' : SimpleGraph W} [DecidableRel G'.Adj]

/-- The order bound in the sum-type presentation of the reduced problem. -/
theorem Bounds.shrink_portal {C P : Finset W} {s A M : ℕ} (b : Bounds G' C P s A M) :
    2*Fintype.card (↥(retained C (H G' C P A)) ⊕ PUnit.{z+1})+C.card ≤ 2*Fintype.card W := by
  simpa only [Fintype.card_sum,Fintype.card_coe,Fintype.card_punit] using b.shrink

/-- Concrete residual-core room for the expansion-cost theorem at denominator `4*A`. -/
theorem Bounds.residual_room {C P : Finset W} {s A M R : ℕ} (b : Bounds G' C P s A M)
    (room : A^(2*R+1) ≤ Fintype.card W) : (4*A)^R ≤ C.card := by
  exact posterior_power (b.room.largeA.trans' (by decide : 4 ≤ 64)) room b.q1_le_core

end Erdos184.DenseInputs
