import Submission.DensePorts
import Submission.DenseFamily
import Submission.ThickMain

/-! # Assembling thick-cell flush, sparse port compression and thin single-core closure -/
namespace E184.Dense
set_option exponentiation.threshold 1000000

private theorem trivial_edge_bound {v : Nodes} {e : Edges} (hg : IsGraph v e) : e.card ≤ v.card^2 := by
  rw [pow_two]; refine (Finset.card_le_card ?_).trans (Finset.card_image₂_le (fun x y : ℕ => s(x,y)) v v)
  intro q hq
  induction q using Sym2.inductionOn with
  | _ x y => exact Finset.mem_image₂.mpr ⟨x,(hg hq).1,y,(hg hq).2.1,rfl⟩

/-- A sparse-port solver suffices for all graphs covered by dense expanding clusters. -/
theorem solver_from_porter_backup (P : PorterSolver) : DenseSolver := by
  classical
  let A := 2^1000000
  let K := A + 7 + P.choose + single_core.choose
  refine ⟨K, ?_⟩
  intro v e h q cs hg F cover hcover hpow
  by_cases hsmall : v.card ≤ A
  · refine hasParts_mono hg.hasParts_card ((trivial_edge_bound hg).trans ?_)
    rw [pow_two]; exact Nat.mul_le_mul_right _ (hsmall.trans (by dsimp [K]; omega))
  let b := DenseCapacities.base v.card
  obtain ⟨hb,hlo,hhi⟩ := DenseCapacities.base_ready (show 2^1000000 ≤ v.card from (by omega : A≤v.card))
  change 4096 ≤ b at hb
  change b^1000 ≤ v.card at hlo
  change v.card ≤ b^1001 at hhi
  have hbpos : 0 < b := by omega
  have pb (i j : ℕ) (hij : i ≤ j) : b^i ≤ b^j := Nat.pow_le_pow_right hbpos hij
  have hq : q ≤ b := (Nat.pow_le_pow_iff_left (by decide : 10000 ≠ 0)).mp
    ((hpow.trans hhi).trans (pb _ _ (by decide)))
  have hN : v.card ≤ h*b := hcover.trans (Nat.mul_le_mul_left h hq)
  have hbh : b^999 ≤ h := Nat.le_of_mul_le_mul_right (c := b) (by simpa only [← pow_succ] using hlo.trans hN) hbpos
  have hlen := (count_cores F cover ((Nat.pow_pos hbpos).trans_le hbh) hcover).trans (hq.trans (Nat.le_self_pow (by decide : 3 ≠ 0) b))
  obtain ⟨out,hout,houtParts,hloss,hsmallA⟩ := Thick.flush_core_family v e h b cs hg F cover hb hlo hhi hlen ((pb _ _ (by decide)).trans hbh)
  let bank := inner e cs \ out
  let active := (e \ inner e cs) \ out
  have hcut := inner_subset e cs
  have hbank : IsGraph v bank := fun _ _ hxy => hg (hcut (Finset.mem_sdiff.mp hxy).1)
  have hactive : IsGraph v active := fun _ _ hxy => hg (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxy).1).1
  have hdis : Disjoint active bank := (Finset.sdiff_disjoint : Disjoint (e \ inner e cs) (inner e cs)).mono
    Finset.sdiff_subset Finset.sdiff_subset
  have hb2 : 0 < b^2 := Nat.pow_pos hbpos
  have hlo' : b^998 ≤ v.card/(b^2) := (Nat.le_div_iff_mul_le hb2).mpr (by simpa only [← pow_add] using hlo)
  have hD : v.card/(b^2) ≤ h-b^984 := by
    have hQ := Nat.div_mul_le_self v.card (b^2)
    have hu : (v.card/b^2) * b ≤ h := by
      apply Nat.le_of_mul_le_mul_right (c := b) _ hbpos
      simpa [pow_two, Nat.mul_assoc] using hQ.trans hN
    have hdbl : 2*b^984 ≤ h := ((Nat.mul_le_mul_right (b^984) (by omega : 2 ≤ b)).trans
      (by rw [← pow_succ']; exact pb _ _ (by decide))).trans hbh
    have hqbl := (Nat.mul_le_mul_left (v.card/b^2) (by omega : 2≤b)).trans hu
    omega
  have F2 : CoreFamily v bank (v.card / (b^2)) cs := fresh_bank F hloss hD
  have hI' : bank = inner bank cs := (remaining_inner e out cs).symm
  obtain ⟨used,hu,hdeg,hs⟩ := ports_finish P v bank active cs b hbank hactive F2 cover hI' hdis
    (remaining_cross e out cs) hlen hb hlo hhi hsmallA
  have hnext : b^997 ≤ v.card/b^2 - v.card/b^2/2 := by
    have hdb : 2*b^997 ≤ v.card/b^2 := ((Nat.mul_le_mul_right (b^997) (by omega : 2≤b)).trans_eq
      (pow_succ' b 997).symm).trans hlo'
    omega
  have F3 := bank_after_spend F2 hdeg hnext
  have rest : HasParts (bank\used) (single_core.choose * v.card) :=
    solve_inside F3 cover (bank_sdiff_inner hI' used) (fun _ _ hxy => hbank (Finset.sdiff_subset hxy)) hb hhi le_rfl
  have hdis2 : Disjoint (active ∪ used) (bank \ used) := Finset.disjoint_union_left.mpr
    ⟨hdis.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
  have huAll : ((active ∪ used) ∪ (bank \ used)) = (e \ out) := by
    rw [Finset.union_assoc,Finset.union_sdiff_of_subset hu]
    change ((e \ inner e cs) \ out) ∪ (inner e cs \ out) = (e \ out)
    rw [← Finset.union_sdiff_distrib,Finset.sdiff_union_of_subset hcut]
  have hrest := hasParts_union hs rest hdis2
  rw [huAll] at hrest
  apply hasParts_mono (hasParts_of_sdiff hout houtParts hrest)
  dsimp [K]; rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

end E184.Dense
