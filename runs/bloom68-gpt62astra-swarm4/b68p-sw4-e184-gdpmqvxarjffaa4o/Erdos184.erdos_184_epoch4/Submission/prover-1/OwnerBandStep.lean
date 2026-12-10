import Submission.BandBad
import Submission.BandOwner
import Submission.BandHit
import Submission.BandCounting
import Submission.AssemblyAPI

/-! # Owner-pool packing for a band of reservoir-rich packets -/

namespace Erdos184
open EGApprox SimpleGraph Finset
universe u

/-- The failed clients cost at most their total internal degree. The hit packets
are completed by owner cycles, with logarithmic cleanup charged to the small pool. -/
theorem bandStep_by_owners (h : FewPaths.{u}) (D : ℕ) :
    BandStep.{u} D (1+2*D) (200*((D+101)*D)*2^99) := by
  classical
  intro V _ G T Z j hd hopt
  let W := T.biUnion id
  let M := D*(2^(j+1))^99
  have hsize (Q) (hQ : Q ∈ T) : Q.card ≤ M := (hopt Q hQ).2.1
  obtain ⟨S, hSZ, B, _, hpool, hbad, hhit⟩ := bandHit G W Z j D (fun x hx ↦ by
    obtain ⟨Q,hQ,hxQ⟩ := mem_biUnion.mp hx
    exact (hopt Q hQ).2.2 x hxQ)
  let U := T.image (fun Q ↦ Q \ B)
  have newmem {Q : Finset V} : Q ∈ T → Q \ B ∈ U := mem_image_of_mem _
  have hU : (U : Set (Finset V)).PairwiseDisjoint id := by
    intro P hP Q hQ hne
    obtain ⟨A,hAT,hAP⟩ : ∃ A ∈ T, A \ B = P := mem_image.mp hP
    obtain ⟨E,hET,hEQ⟩ : ∃ E ∈ T, E \ B = Q := mem_image.mp hQ
    subst P Q
    exact (hd hAT hET (ne_of_apply_ne (fun R ↦ R\B) hne)).mono sdiff_subset sdiff_subset
  have hS {Q : Finset V} (hQ : Q ∈ U) : Disjoint Q S ∧ Q.card ≤ M ∧
      ∀ x∈Q, 2 ≤ (G.neighborFinset x ∩ S).card := by
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hQ
    refine ⟨((hopt R hR).1).mono sdiff_subset hSZ, (card_le_card sdiff_subset).trans (hsize R hR), ?_⟩
    exact fun x hx ↦ hhit x (mem_biUnion.mpr ⟨R,hR,(mem_sdiff.mp hx).1⟩) (mem_sdiff.mp hx).2
  have hWU : U.biUnion id ⊆ W := by
    intro x hx
    obtain ⟨q,hq,hx⟩ := mem_biUnion.mp hx
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hq
    exact mem_biUnion.mpr ⟨R,hR,(mem_sdiff.mp hx).1⟩
  have hW : W.card = ∑ Q ∈ T, Q.card := card_biUnion hd
  have hm : (∑ Q ∈ U, Q.card) ≤ W.card := (card_biUnion hU).symm.le.trans (card_le_card hWU)
  obtain ⟨P,hPG,hc,cov⟩ := pay_hit_packets h G U S M hU (fun _ hq ↦ (hS hq).1)
    (fun _ hq ↦ (hS hq).2.1) (fun _ hq ↦ (hS hq).2.2)
  obtain ⟨H,hHP,hcost,cover⟩ := pay_bad_clients (G \ P) T B M hd hsize
  let extra := S.card * ((Nat.clog 2 M + 2) * M)
  refine ⟨P ⊔ H, extra, sup_le hPG (hHP.trans sdiff_le), ?_, ?_, ?_⟩
  · apply (hc.sup hcost (disjoint_sdiff_self_right.mono_right hHP)).mono
    rw [← hW, Nat.add_mul 1 (2*D), Nat.one_mul]
    change (∑ Q∈U, Q.card) + extra + M*B.card ≤ _
    change M*B.card ≤ 2*D*W.card at hbad
    omega
  · apply bad_packet_weighted_cost_le hpool
    have hc : Nat.clog 2 M + 2 ≤ (D+101)*(j+1) := band_clog_le (by
      dsimp [M]; rw [← pow_mul, Nat.mul_comm (j+1) 99])
    calc
      (Nat.clog 2 M + 2) * M ≤ ((D+101)*(j+1)) * M := Nat.mul_le_mul_right _ hc
      _ = _ := by dsimp [M]; ac_rfl
  · intro Q hQ x hx y hy hxy
    by_cases hp : P.Adj x y
    · exact Or.inl hp
    · by_cases hb : x ∈ B ∨ y ∈ B
      · exact Or.inr (cover Q hQ x hx y hy hb ⟨hxy,hp⟩)
      · exact Or.inl (cov _ (newmem hQ) x (mem_sdiff.mpr ⟨hx, fun h ↦ hb (.inl h)⟩)
          y (mem_sdiff.mpr ⟨hy, fun h ↦ hb (.inr h)⟩) hxy)

end Erdos184
