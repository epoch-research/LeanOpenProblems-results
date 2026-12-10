import Submission.DenseFamily
import Submission.DensePorts
import Submission.ThickGridAPI

/-! # From a thick flush and a porter to a linear dense-graph decomposition

The flush spends only bounded degree inside the cores. Its sparse exterior is
handled by the porter at parameter `b²`, after which the internal edges can be
partitioned on each core separately.
-/
namespace E184.Dense

set_option exponentiation.threshold 10000

/-- The three expansion scales: the original density, the internal bank at
porter parameter `b²`, and the expansion still available after the lift. -/
private theorem finish_scales {w h q b : ℕ} (hb : 4096 ≤ b)
    (hlo : b^1000 ≤ w) (hhi : w ≤ b^1001) (hd : w ≤ h*q) (hqpow : q^10000 ≤ w) :
    q ≤ b ∧ b^999 ≤ w/q ∧ w/b^2 ≤ h - b^984 ∧ b^997 ≤ w/b^2 - w/b^2/2 := by
  have hbpos : 0 < b := by omega
  have pb (i j : ℕ) (hij : i ≤ j) : b^i ≤ b^j := Nat.pow_le_pow_right hbpos hij
  have hq : q ≤ b := (Nat.pow_le_pow_iff_left (by decide : 10000 ≠ 0)).mp
    ((hqpow.trans hhi).trans (pb _ _ (by decide)))
  have hwpos : 0 < w := (Nat.pow_pos hbpos).trans_le hlo
  have hqpos : 0 < q := by
    by_contra! hz
    have : q = 0 := by omega
    simp [this] at hd
    omega
  have hdiv : b^999 ≤ w/q := (Nat.le_div_iff_mul_le hqpos).mpr (calc
    b^999 * q ≤ b^999 * b := Nat.mul_le_mul_left _ hq
    _ = b^1000 := (pow_succ b 999).symm
    _ ≤ w := hlo)
  have hbh : b^999 ≤ h := hdiv.trans (Nat.div_le_of_le_mul ((Nat.mul_comm h q) ▸ hd))
  have hN : w ≤ h*b := hd.trans (Nat.mul_le_mul_left h hq)
  have hunit : b^998 ≤ w/b^2 := (Nat.le_div_iff_mul_le (Nat.pow_pos hbpos)).mpr
    (by simpa only [← pow_add] using hlo)
  refine ⟨hq, hdiv, ?_, ?_⟩
  · have hu : (w/b^2)*b ≤ h := by
      apply Nat.le_of_mul_le_mul_right (c := b) _ hbpos
      rw [Nat.mul_assoc, ← pow_two]
      exact (Nat.div_mul_le_self w (b^2)).trans hN
    have hdbl : 2*b^984 ≤ h := ((Nat.mul_le_mul_right (b^984) (by omega : 2 ≤ b)).trans
      (by rw [← pow_succ']; exact pb _ _ (by decide))).trans hbh
    have hqbl := (Nat.mul_le_mul_left (w/b^2) (by omega : 2 ≤ b)).trans hu
    omega
  · have hdb : 2*b^997 ≤ w/b^2 := ((Nat.mul_le_mul_right (b^997) (by omega : 2 ≤ b)).trans_eq
      (pow_succ' b 997).symm).trans hunit
    omega

private theorem trivial_edge_bound {v : Nodes} {e : Edges} (hg : IsGraph v e) :
    e.card ≤ v.card * v.card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_image₂_le (fun x y : ℕ => s(x,y)) v v)
  intro z hz
  induction z using Sym2.inductionOn with
  | _ x y => exact Finset.mem_image₂.mpr ⟨x,(hg hz).1,y,(hg hz).2.1,rfl⟩

/-- The thick-flush contract and a porter suffice. The coefficient includes the
absolute small-order cutoff and the two uniform solver coefficients. -/
theorem of_flush_porter (flush : ∀ (v : Nodes) (e : Edges) (h b : ℕ) (cs : List Nodes),
    IsGraph v e → CoreFamily v e h cs → carriers cs = v → 4096 ≤ b → b^1000 ≤ v.card →
    v.card ≤ b^1001 → cs.length ≤ b^3 → b^997 ≤ h →
    Thick.Flush v e (inner e cs) (6*v.card) (b^984) (b^1040))
    (P : PorterSolver) : DenseSolver := by
  classical
  obtain ⟨A, hscale⟩ := DenseCapacities.exists_size_cutoff 4096
  let K := A + 7 + P.choose + single_core.choose
  refine ⟨K, ?_⟩
  intro v e h q cs hg F cover hd hqpow
  by_cases hlarge : A ≤ v.card
  · let b := DenseCapacities.base v.card
    obtain ⟨hb, hlo, hhi⟩ := hscale v.card hlarge
    change 4096 ≤ b at hb
    change b^1000 ≤ v.card at hlo
    change v.card ≤ b^1001 at hhi
    obtain ⟨hq, hdiv, hfirst, hsecond⟩ := finish_scales hb hlo hhi hd hqpow
    have hbpos : 0 < b := by omega
    have hbh : b^999 ≤ h := hdiv.trans (Nat.div_le_of_le_mul ((Nat.mul_comm h q) ▸ hd))
    have hlen : cs.length ≤ b^3 := (count_cores F cover ((Nat.pow_pos hbpos).trans_le hbh) hd).trans
      (hq.trans (Nat.le_self_pow (by decide : 3 ≠ 0) b))
    obtain ⟨out, hout, houtParts, hloss, hM⟩ := flush v e h b cs hg F cover hb hlo hhi hlen
      ((Nat.pow_le_pow_right hbpos (by decide : 997 ≤ 999)).trans hbh)
    let bank := inner e cs \ out
    let active := (e \ inner e cs) \ out
    have hcut := inner_subset e cs
    have hbank : IsGraph v bank := fun _ _ hxy => hg (hcut (Finset.mem_sdiff.mp hxy).1)
    have hactive : IsGraph v active := fun _ _ hxy => hg (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxy).1).1
    have hdis : Disjoint active bank := (Finset.sdiff_disjoint : Disjoint (e \ inner e cs) (inner e cs)).mono
      Finset.sdiff_subset Finset.sdiff_subset
    have F2 : CoreFamily v bank (v.card / b^2) cs := fresh_bank F hloss hfirst
    have hI : bank = inner bank cs := (remaining_inner e out cs).symm
    obtain ⟨used, hu, hdeg, hs⟩ := ports_finish P v bank active cs b hbank hactive F2 cover hI hdis
      (remaining_cross e out cs) hlen hb hlo hhi hM
    have F3 := bank_after_spend F2 hdeg hsecond
    have rest : HasParts (bank \ used) (single_core.choose * v.card) :=
      solve_inside F3 cover (bank_sdiff_inner hI used) (fun _ _ hxy => hbank (Finset.sdiff_subset hxy))
        hb hhi le_rfl
    have hdis2 : Disjoint (active ∪ used) (bank \ used) := Finset.disjoint_union_left.mpr
      ⟨hdis.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
    have huAll : (active ∪ used) ∪ (bank \ used) = e \ out := by
      rw [Finset.union_assoc, Finset.union_sdiff_of_subset hu]
      change ((e \ inner e cs) \ out) ∪ (inner e cs \ out) = e \ out
      rw [← Finset.union_sdiff_distrib, Finset.sdiff_union_of_subset hcut]
    have hrest := hasParts_union hs rest hdis2
    rw [huAll] at hrest
    apply hasParts_mono (hasParts_of_sdiff hout houtParts hrest)
    dsimp only [K]; simp only [Nat.add_mul, Nat.one_mul]; omega
  · exact hasParts_mono hg.hasParts_card ((trivial_edge_bound hg).trans
      (Nat.mul_le_mul_right _ (show v.card ≤ K by dsimp only [K]; omega)))

end E184.Dense
