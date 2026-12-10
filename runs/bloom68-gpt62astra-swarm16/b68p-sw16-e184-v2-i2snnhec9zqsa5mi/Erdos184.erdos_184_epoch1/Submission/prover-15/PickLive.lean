import Submission.Bridges
import Submission.Target

/-! # Sampling live non-hub targets -/

namespace Erdos184.Bridge
open SimpleGraph Finset
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]

open scoped Classical in
/-- Discard the high boundary-degree vertices and then sample. At least `2⁻¹⁷` of the
original designated vertices survive when the exceptional classes account for at most half. -/
theorem choose_patch_target (G : SimpleGraph V) (S U : Finset V) (part : V → I)
    (T D t : ℕ) (hU : U ⊆ S)
    (hloss : 2 * ((S \ U).card + (Fintype.card I)^2*T/D) ≤ S.card)
    (hD : 0 < D)
    (ht : 2^16 * ((Fintype.card V)^2 + 2*Fintype.card V * (Fintype.card I)^2) < 2^t) :
    ∃ A ⊆ U, S.card ≤ 2^17*A.card ∧
      (∀ x ∈ A, (weak G U part T).degree x < D) ∧
      (∀ x y, (G.neighborFinset x ∩ G.neighborFinset y).card ≤
        2 * ((G.neighborFinset x ∩ G.neighborFinset y) \ A).card + 2*t) ∧
      ∀ i j, (links G U part i j).card ≤
        2 * (Reservoir.arrowsOutside (links G U part i j) A).card + 4*Fintype.card V*t := by
  classical
  let H := weak G U part T
  let X := Finset.univ.filter (fun x => D ≤ H.degree x)
  have hx : X.card ≤ (Fintype.card I)^2*T/D :=
    (Nat.le_div_iff_mul_le hD).mpr (by simpa only [Nat.mul_comm X.card D] using bound_hubs G U part T D)
  have hXU := card_le_card_sdiff_add_card (s := U) (t := X)
  have hSU := card_sdiff_add_card_eq_card hU
  have hhalf : S.card ≤ 2 * (U \ X).card := by omega
  let J := (Finset.univ : Finset (I × I))
  let Q := fun p : I×I => links G U part p.1 p.2
  obtain ⟨A,hA,ha,hq,hr⟩ := Reservoir.exists_target (U \ X) (fun v => G.neighborFinset v)
    J Q t (by simpa [J, Fintype.card_prod, pow_two (Fintype.card I)] using ht)
  refine ⟨A,hA.trans sdiff_subset,?_,?_,hq,fun i j => hr (i,j) (by simp [J])⟩
  · omega
  · intro x h
    have := (mem_sdiff.mp (hA h)).2
    simpa [X,H,not_le] using this

end Erdos184.Bridge
