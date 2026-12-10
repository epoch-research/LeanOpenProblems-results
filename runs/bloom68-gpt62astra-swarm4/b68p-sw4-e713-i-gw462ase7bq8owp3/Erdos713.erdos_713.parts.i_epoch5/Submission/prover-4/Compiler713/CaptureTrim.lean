import Submission.Compiler713.CaptureBudget
import Submission.Compiler713.ExcellentCapture

/-! # Isolating labels in the sparse corner relation costs little wedge mass

Only the auxiliary label graph changes here: every common neighborhood and
every codegree is taken in the original host. The diagonal h=p is excluded
from the covering family even if it meets Z, as required by the tail bound. -/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Bare

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Isolate a set in an auxiliary label graph, keeping its underlying type. -/
def shield (J : SimpleGraph V) (Z : Finset V) : SimpleGraph V where
  Adj r s := J.Adj r s ∧ r∉Z ∧ s∉Z
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The off-diagonal terminal pairs whose common neighborhood meets Z. -/
noncomputable def through (Z : Finset V) : Finset (V×V) :=
  (Z.biUnion fun z => G.neighborFinset z ×ˢ G.neighborFinset z).filter fun p => p.1≠p.2

private theorem through_card (Z : Finset V) {Δ : ℕ} (deg : ∀v,G.degree v≤Δ) : (through G Z).card≤ Z.card*Δ^2 := by
  calc _ ≤ _ := card_filter_le ..
       _ ≤ ∑z∈Z,(G.neighborFinset z ×ˢ G.neighborFinset z).card := card_biUnion_le
       _ ≤ ∑_z∈Z,Δ^2 := sum_le_sum <| fun z _ => by
         simpa only [card_product,G.card_neighborFinset_eq_degree,←sq] using Nat.pow_le_pow_left (deg z) 2
       _ = _ := by simp

/-- Linear control on the change of the combined pair + wedge error. This
works with an arbitrary relation J, port subset X, set of labels Z and
terminal truncation level R, and does not require forbidden-subgraph freeness. -/
theorem shield_loss (J : SimpleGraph V) (Z X : Finset V) (R Δ : ℕ) (deg : ∀v,G.degree v≤Δ) :
    (∑p∈cliqueFails G (shield J Z) X,(1+co G p)) ≤ (∑p∈cliqueFails G J X,(1+co G p)) +
      (R+1)*Z.card*Δ^2 + Pinned.tail G R := by
  classical
  let E := cliqueFails G J X
  let P := through G Z
  let T := cliqueFails G (shield J Z) X
  have sub : T ⊆ E ∪ P := by
    intro p hp
    obtain ⟨dist,hx,bad⟩ := (mem_filter.mp hp).2
    by_cases h : ∃ r∈common G p.1 p.2, r∈Z
    · obtain ⟨r,hr,hz⟩ := h
      have hs := mem_inter.mp hr
      apply mem_union_right
      apply mem_filter.mpr
      refine ⟨mem_biUnion.mpr ⟨r,hz,mem_product.mpr ⟨?_,?_⟩⟩,dist⟩
      · exact (G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hs.1).symm
      · exact (G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hs.2).symm
    · refine mem_union_left _ (show p∈E from mem_filter.mpr ⟨mem_univ _,dist,hx,?_⟩)
      intro cl
      exact bad (fun r hr s hs ne => ⟨cl hr hs ne,fun hZ => h ⟨r,hr,hZ⟩,fun hZ => h ⟨s,hs,hZ⟩⟩)
  have union_le : (∑p∈E∪P,(1+co G p)) ≤ (∑p∈E,(1+co G p)) + ∑p∈P,(1+co G p) := by
    have e := sum_union_inter (f:=fun p => 1+co G p) (s₁:=E) (s₂:=P)
    omega
  have hM := mass_le_cut_add_tail G R P (fun _ h => (mem_filter.mp h).2)
  have extra : (∑p∈P,(1+co G p)) ≤ (R+1)*Z.card*Δ^2 + Pinned.tail G R := by
    rw [sum_add_distrib]; simp only [sum_const,smul_eq_mul,mul_one]
    have sz : P.card ≤ Z.card*Δ^2 := through_card G Z deg
    nlinarith [Nat.mul_le_mul_left R sz]
  exact (sum_le_sum_of_subset sub).trans (union_le.trans ((Nat.add_le_add_left extra _).trans_eq (Nat.add_assoc _ _ _).symm))

end Compiler713.Bare
