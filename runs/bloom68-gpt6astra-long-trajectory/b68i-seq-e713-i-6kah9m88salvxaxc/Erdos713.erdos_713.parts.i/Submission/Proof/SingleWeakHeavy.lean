import Submission.Proof.SingleWeakSource
import Submission.Proof.SingleWeakList

/-! The actual heavy alternative, discharged using the fixed redundant-middle
lemma. Cross-block collisions are paid by one cumulative used set. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector WeakSector.SourcePlan Subdivision
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable listFintype
variable {V : Type*} [Fintype V]

lemma slot_anchor : ∀ j k, anchorSlot (slot j k) = anchorBlock j := by decide +kernel

/-- No physical pair cap or greedy fixed-center port bound is a premise. -/
theorem seed_of_heavy_clique (G K : SimpleGraph V) (C H : ℕ) (χ : V → Bool)
    (role : V → Fin 4) (halign : Aligned χ role) (B : Lists V) {J : Finset V}
    (hJ : (markedHeavy (listGamma G K C H role B) (univ.filter fun v => role v = 0)
      (firstMiddle B) heavyThreshold).IsNClique 8 J) :
    Nonempty (OrientedSeed K {v | χ v = false}) := by
  let Γ := listGamma G K C H role B
  let P := univ.filter fun v => role v = 0
  have hJP : J ⊆ P := clique_subset_shore (H := markedHeavy Γ P (firstMiddle B) heavyThreshold)
    (by decide : 2 ≤ 8) (fun h => h.2.1) hJ
  obtain ⟨p,hp,hpJ,hpair⟩ := enumerate_clique hJ
  have hpRole (i : Fin 8) : role (p i) = 0 := (mem_filter.1 (hJP (hpJ i))).2
  let S := univ.image p
  have hS : S.card ≤ 8 := card_image_le.trans (by simp)
  let Good (j : Fin 8) (v : Fin 5 → V) := BlockCertificate K {v | χ v = false}
    (p (anchorBlock j)) (p (otherSlot (slot j 0))) (p (otherSlot (slot j 1))) v
  obtain ⟨f,hgood,hfresh,hfi⟩ := fresh_batches (p 0) S 8 8 5 hS Good (by
    intro j W _ hW
    let x := p (anchorBlock j)
    let y := p (otherSlot (slot j 0))
    let z := p (otherSlot (slot j 1))
    let U := common Γ x y
    let Z := common Γ x z
    have hx : role x = 0 := hpRole _
    have hU : heavyThreshold ≤ U.card := by
      have h := (hpair (slot_endpoints_distinct (slot j 0))).2.2.2.2
      simpa only [slot_anchor] using h
    have hZ : heavyThreshold ≤ Z.card := by
      have h := (hpair (slot_endpoints_distinct (slot j 1))).2.2.2.2
      simpa only [slot_anchor] using h
    have hadj (A : V) (hA : A ∈ U ∪ Z) : Γ.Adj x A := by
      rcases mem_union.1 hA with h | h <;> exact ((mem_common Γ).1 h).1
    have hgoodA (A : V) (hA : A ∈ U ∪ Z) : GoodIncidence G K C H role B x A :=
      (listGamma_at_P G K C H role B hx).1 (hadj A hA)
    obtain ⟨A₀,hA₀⟩ := card_pos.1 (show 0 < U.card from lt_of_lt_of_le (by norm_num [heavyThreshold]) hU)
    let M : Fin middleCount → V := fun i => B (x,i)
    let g : V → Fin middleCount → V := fun A i => canonicalCenter G K C H role x A (B (x,i))
    have hc (A : V) (hA : A ∈ U ∪ Z) (i : Fin middleCount) :=
      (mem_centers G K C H role (fun p => B (p,i)) _ _ _).1 (good_center_mem G K C H role B (hgoodA A hA) i)
    have hMW : Function.Injective M := good_middle_injective G K C H role B (hgoodA A₀ (mem_union_left _ hA₀))
    have hmdata (i : Fin middleCount) : role (M i) = 3 ∧ K.Adj x (M i) := by
      have hi := hc A₀ (mem_union_left _ hA₀) i
      exact ⟨hi.2.2.2.2,hi.1.2.2.2.1⟩
    have hgdata (A : V) (hA : A ∈ U ∪ Z) : role A = 2 ∧ K.Adj x A ∧ Function.Injective (g A) ∧
        ∀ i, role (g A i) = 1 ∧ g A i ∈ {v | χ v = false} ∧ K.Adj (g A i) A ∧ K.Adj (g A i) (M i) := by
      have hi := hc A hA 0
      refine ⟨hi.2.2.2.1,hi.1.2.2.1,(hgoodA A hA).2,?_⟩
      intro i
      have hh := hc A hA i
      exact ⟨hh.2.2.1,halign.1 _ (Or.inr hh.2.2.1),hh.1.2.2.2.2.1,hh.1.2.2.2.2.2.1⟩
    have hw : W.card ≤ 160 := by have := j.isLt; omega
    have ht : 3*160+2 ≤ middleCount := by norm_num [middleCount]
    have hU' : 160+2+middleCount.choose 2 ≤ U.card := by rw [← heavyThreshold_eq]; exact hU
    have hZ' : 160+2+middleCount.choose 2 ≤ Z.card := by rw [← heavyThreshold_eq]; exact hZ
    exact fresh_two_port_block K {v | χ v = false} role x y z 160 middleCount ht U Z W hw hU' hZ'
      M g hMW hmdata hgdata
      (fun A hA => listGamma_le G K C H role B ((mem_common Γ).1 hA).2)
      (fun A hA => listGamma_le G K C H role B ((mem_common Γ).1 hA).2))
  exact seed_from_blocks K {v | χ v = false} p hp f hfi hfresh hgood

end SingleWeak
