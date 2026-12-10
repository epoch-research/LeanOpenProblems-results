import Submission.RoughBand184

/-! Exceptional centers are handled one cluster at a time. Only the active
end is required to belong to the cluster; the exceptional end need not lie
outside it. -/
namespace EG184.RoughBuild
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}

noncomputable def excGroup (F : Fans J B P) (c : Finset V) :=
  bandEdges (mainEdges F) (active J B.Z P.col ∩ c) B.Z

noncomputable def excEdges (F : Fans J B P) := J.cl.biUnion (excGroup F)

private theorem excOK (P : Painted J B) {c : Finset V} (hc : c ∈ J.cl) :
    BandOK P none (active J B.Z P.col ∩ c) B.Z := by
  refine ⟨Or.inr (Finset.disjoint_left.mpr ?_),Finset.inter_subset_left,by simp,
    fun _ => Finset.Subset.rfl,?_⟩
  · intro v hv
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).1).2
  · intro _ x hx y hy
    exact (J.cell_eq hc (Finset.mem_inter.mp hx).2).trans (J.cell_eq hc (Finset.mem_inter.mp hy).2).symm

private theorem exc_disj (F : Fans J B P) :
    (J.cl : Set (Finset V)).PairwiseDisjoint (excGroup F) := by
  intro c hc d hd hcd
  apply Finset.disjoint_left.mpr
  intro e hec hed
  obtain ⟨x,hx,y,hy,rfl⟩ := (Finset.mem_filter.mp hec).2
  rcases (mem_band.mp hed).2 with h | h
  · exact Finset.disjoint_left.mp (J.disj hc hd hcd) (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp h.1).2
  · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1).2 h.2

/-- Sum of the cluster orders plus one copy of the exceptional set per
cluster. No disjointness of the exceptional set from the clusters is used. -/
private theorem order_sum (ht : 1 ≤ t) :
    (∑ c ∈ J.cl, (c.card + B.Z.card)) ≤ 2*J.U.card := by
  have hcore : (∑ c ∈ J.cl, c.card) ≤ J.U.card := calc
    _ = J.core.card := (Finset.card_biUnion J.disj).symm
    _ ≤ _ := Finset.card_le_card J.core_sub
  have hz : J.cl.card * B.Z.card ≤ J.U.card := calc
    _ ≤ t^3 * t^440 := Nat.mul_le_mul J.few B.small
    _ = t^(3+440) := (pow_add ..).symm
    _ ≤ t^1000 := Nat.pow_le_pow_right ht (by decide)
    _ ≤ _ := J.lo
  rw [Finset.sum_add_distrib, Finset.sum_const_nat (m := B.Z.card) (fun _ _ => rfl)]
  omega

theorem exceptional_covered (F : Fans J B P) (ht : 1 ≤ t) : Covered F (excEdges F) (4*J.U.card) := by
  classical
  have each (c : Finset V) (hc : c ∈ J.cl) : Covered F (excGroup F c) (2*(c.card + B.Z.card)) := by
    apply (cover_band F (excOK P hc)).weaken
    apply Nat.mul_le_mul_left
    exact (Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_le_card Finset.inter_subset_right) _)
  have h := covered_biUnion J.cl (excGroup F) (fun c => 2*(c.card + B.Z.card)) (exc_disj F) each
  apply h.weaken
  rw [← Finset.mul_sum]
  have := order_sum (B := B) ht
  omega

end EG184.RoughBuild
