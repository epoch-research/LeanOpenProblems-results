import Submission.DonorSelect
import Submission.BlockSpec

/-! Obtain a large admissible retirement set and its stocked interfaces
from the robust block data at the local integer scale. -/
namespace Erdos184.Retire
open SimpleGraph Finset
open scoped Classical
set_option exponentiation.threshold 10001
variable {V : Type*} [Fintype V]

/-- Choice of labels, admissible vertices and donor pools for the robust covering family. -/
theorem select_robust (G : SimpleGraph V) {L : ℕ} (S : Finset V) (b : Blocks.RobustData G L)
    (hL : 10000 ≤ L) (hn₀ : L^10000 ≤ Fintype.card V) (hn₁ : Fintype.card V ≤ L^10001)
    (hS : Fintype.card V ≤ 6 * S.card) :
    ∃ (label : V → b.parts) (A : Finset V), A ⊆ S ∧ S.card ≤ 64*A.card ∧
      (∀ (i : b.parts) v, v ∈ i.val → label v = i) ∧
      (∀ v ∈ A, v ∈ (label v).val) ∧ Disjoint A b.R ∧
      Nonempty (Ports G Subtype.val label A b.R (4*Fintype.card V) (L^7000)) := by
  classical
  let U := b.parts.biUnion id
  let bad := (univ \ U) ∪ b.R
  let sel := S \ bad
  have h0 : 1 ≤ L := by omega
  have hpow : L^9850 ≤ L^9960 := pow_le_pow_right₀ h0 (by decide)
  have hsmall : 24 * L^9960 ≤ Fintype.card V := calc
    _ ≤ L^1 * L^9960 := Nat.mul_le_mul_right _ (by simpa using (show 24 ≤ L by omega))
    _ = L^9961 := (pow_add L 1 9960).symm
    _ ≤ L^10000 := pow_le_pow_right₀ h0 (by decide)
    _ ≤ _ := hn₀
  have hbad : bad.card ≤ 2*L^9960 := (card_union_le _ _).trans (by
    have h₁ : (univ \ U).card ≤ L^9960 := b.missing
    have h₂ := b.cardR; omega)
  have hsel₀ : S.card ≤ 2*sel.card := by
    have hr : S.card ≤ sel.card + bad.card := card_le_card_sdiff_add_card
    omega
  have hsel : Fintype.card V ≤ 16*sel.card := by omega
  have hn : 0 < Fintype.card V := (pow_pos (by omega : 0 < L) _).trans_le hn₀
  have hm {v : V} (hv : v ∈ sel) : v ∈ U ∧ v ∉ b.R := by
    have := (mem_sdiff.mp hv).2
    simpa [bad] using this
  obtain ⟨w, hw⟩ : sel.Nonempty := card_pos.mp (by omega)
  have ex {v : V} (hv : v ∈ U) : ∃ i : b.parts, v ∈ i.val := by
    obtain ⟨t,ht,hvt⟩ := mem_biUnion.mp hv
    exact ⟨⟨t,ht⟩,hvt⟩
  let label (v : V) : b.parts := if h : ∃ i : b.parts, v ∈ i.val then h.choose else (ex (hm hw).1).choose
  have hl (i : b.parts) (v) (hv : v ∈ i.val) : label v = i := by
    have h : ∃ j : b.parts, v ∈ j.val := ⟨i,hv⟩
    simp only [label,dif_pos h]
    exact Subtype.ext (b.disj.elim h.choose.property i.property
      (fun hd ↦ disjoint_left.mp hd (h.choose_spec) hv))
  have helig (v) (hv : v ∈ sel) : v ∈ (label v).val ∧ v ∉ b.R := by
    obtain ⟨i,hi⟩ := ex (hm hv).1
    exact ⟨hl i v hi ▸ hi, (hm hv).2⟩
  have hI : Fintype.card (↑b.parts) ≤ L^4 := by simpa using b.count
  obtain ⟨A,hA,hcard,hports⟩ := DonorSelect.exists_ports_of_size G (fun i : b.parts ↦ i.val) label b.R sel hL helig hn₀ hn₁ hI hsel
  exact ⟨label,A,hA.trans sdiff_subset,by omega,hl,fun v hv ↦ (helig v (hA hv)).1,
    disjoint_left.mpr fun {v} hv ↦ (helig v (hA hv)).2, hports⟩

end Erdos184.Retire
