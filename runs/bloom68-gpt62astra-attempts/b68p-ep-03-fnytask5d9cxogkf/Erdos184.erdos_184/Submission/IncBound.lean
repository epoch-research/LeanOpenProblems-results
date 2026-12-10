import Submission.IncBoundRows

/-!
# One-sided bipartite cycle packing

First spend at most `|S|` units on long cycles. A longest path ending on the target
side of the residual bounds the degeneracy of its target-pair shadow. The signed
row-template packing then uses only `6 (|S| + K³ |shadow|)` units, including all
unmatched physical edges. This gives the absolute exponent five.
-/
namespace EG
open Finset IncTools
universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

private theorem rowGraph_eq {E : Ed V} {S R : Finset V} (hb : Between E S R) :
    rowGraph S (nbr E) = E := by
  ext e; constructor
  · intro he; obtain ⟨v,hv,he⟩ := mem_biUnion.mp he; obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    exact mem_nbr.mp hw
  · induction e using Sym2.ind with | h a b =>
      intro he; rcases hb a b he with ⟨ha,hb⟩ | ⟨hb,ha⟩
      · exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨b,mem_nbr.mpr he,rfl⟩⟩
      · exact mem_biUnion.mpr ⟨b,hb,mem_image.mpr ⟨a,mem_nbr.mpr (Sym2.eq_swap ▸ he),Sym2.eq_swap⟩⟩

private theorem row_nbr_sub {E : Ed V} {S R : Finset V} (hb : Between E S R) (hs : Disjoint S R)
    (w : V) (hw : w ∈ S) : nbr E w ⊆ R := by
  intro y hy; rcases hb w y (mem_nbr.mp hy) with h | h
  · exact h.2
  · exact (Finset.disjoint_left.mp hs hw h.2).elim

/-- Explicit, uniform one-sided incidence bound. -/
theorem incBound_five : IncBound.{u} 48 5 := by
  intro V _ _ S R E K hK hsep hb hdeg
  have hcard : E.card ≤ S.card*K := rowGraph_eq hb ▸ rowGraph_card S (nbr E) K hdeg
  obtain ⟨F,hF,k,hpay,hk,hshort⟩ := delete_long K (by omega) E
  have hk' := Nat.le_of_mul_le_mul_right (hk.trans hcard) (by omega : 0 < K)
  have hb' : Between F S R := fun a b he => hb a b (hF he)
  have hd' (w : V) (hw : w ∈ S) : (nbr F w).card ≤ K :=
    (card_le_card (show nbr F w ⊆ nbr E w from fun y hy => mem_nbr.mpr (hF (mem_nbr.mp hy)))).trans (hdeg w hw)
  have hsub := row_nbr_sub hb' hsep
  let q := (shadow S (nbr F)).card
  have hq := shadow_le F hK hshort S R (nbr F) hsep hsub (fun _ _ _ hy => mem_nbr.mp hy) hd'
  change q ≤ _ at hq
  have hq' : q ≤ 8*K^2*R.card := by
    apply hq.trans; apply Nat.mul_le_mul_right
    have h₁ : K+1 ≤ 2*K := by omega
    have h₂ := Nat.mul_le_mul h₁ h₁
    nlinarith
  have pf : Pay F (6*(S.card + K^3*q)) := rowGraph_eq hb' ▸ pay_rows S R (nbr F) K hK hsep hsub hd'
  have he := Pay.union_sdiff hF pf hpay
  apply he.mono
  have hq'' : K^3*q ≤ 8*(K^5*R.card) := (Nat.mul_le_mul_left (K^3) hq').trans_eq (by ring)
  omega

/-- Existence form of the incidence bound. -/
theorem exists_incBound : ∃ C p, IncBound.{u} C p := ⟨48,5,incBound_five⟩

end EG
