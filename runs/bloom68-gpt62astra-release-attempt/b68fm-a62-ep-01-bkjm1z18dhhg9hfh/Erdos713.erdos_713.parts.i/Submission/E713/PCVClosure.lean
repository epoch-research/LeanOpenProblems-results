import Submission.E713.PCVTriples
import Submission.E713.PCVRadius

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! On a radius-two clean neighborhood, every reverse pair gives a candidate
through the original operands. Unambiguity forces a single three-set. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PCV
variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma Block.dom {U S : Finset V} (b : Block G U S) {p : V × V} (hp : p ∈ U.offDiag) : Dom G p.1 p.2 := by
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
  obtain ⟨z,he⟩ := third_exists b.left_size hx hy hn
  exact ⟨z,S,he ▸ b⟩

lemma dom_of_clean {p : V × V} (hc : Clean₂ G p) (single : ¬Amb G p) : Dom G p.1 p.2 := by
  let S := hood G p
  have bp : Base G p := hc.1.1
  have sz : S.card = 3 := (hood_card G p).trans bp.2.1
  have cand (q : V × V) (hq : q ∈ S.offDiag) : Candidate G (hood G q) := by
    have bq := hc.2 q hq
    exact ⟨(hood_card G q).trans bq.1.2.1,fun r hr ↦ (bq.2 r hr).2.1,⟨q,bq.1.1,rfl⟩⟩
  have triple (q : V × V) (hq : q ∈ S.offDiag) : ∃ z, hood G q = {p.1,p.2,z} := by
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp (reverse_mem G bp.1 hq)
    exact third_exists (cand q hq).size hx hy hn
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let q₀ := (u,v)
  have h₀ : q₀ ∈ S.offDiag := mem_offDiag.mpr ⟨hu,hv,hn⟩
  let U := hood G q₀
  obtain ⟨z,hz⟩ := triple q₀ h₀
  have back (q : V × V) (hq : q ∈ S.offDiag) : hood G q = U := by
    obtain ⟨w,hw⟩ := triple q hq
    have eq : z = w := by
      by_contra ne
      exact single ⟨z,w,ne,hz ▸ cand q₀ h₀,hw ▸ cand q hq⟩
    exact hw.trans (eq ▸ hz.symm)
  have forward (r : V × V) (hr : r ∈ U.offDiag) : hood G r = S := by
    apply Eq.symm; apply eq_of_subset_of_card_le
    · intro s hs
      have hlt : ({s} : Finset V).card < S.card := by rw [card_singleton,sz]; decide
      obtain ⟨t,ht,hout⟩ := exists_mem_notMem_of_card_lt_card hlt
      have eq := back (s,t) (mem_offDiag.mpr ⟨hs,ht,fun h ↦ hout (mem_singleton.mpr h.symm)⟩)
      rw [← eq] at hr
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hr
      exact (mem_hood G).mpr ⟨((mem_hood G).mp ha).1.symm,((mem_hood G).mp hb).1.symm⟩
    · rw [hood_card,(cand q₀ h₀).degrees r hr,sz]
  have block : Block G U S := ⟨(cand q₀ h₀).size,sz,forward,back⟩
  exact block.dom (reverse_mem G bp.1 h₀)

end Erdos713Partial.Prism.PCV
