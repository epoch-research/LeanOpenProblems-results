import Submission.CutPartition
import Submission.FinalBudget
import Submission.PathDecomp
import Submission.Rough
import Submission.Thin
import Submission.Sparse
import Submission.Sampling
import Submission.Batches
import Submission.Routing
import Submission.Assembly
import Submission.FinalScale

/-!
# Isolation of high-degree vertices

Given many targets of degree at least `b / log²(b+2)`, first set aside a
biclique-free graph with high degrees at the targets. Strip the other edges
down to `O(b^(1+1/20))`. All but a small fraction of the targets then have
low residual degree and lie in expanding parts of the reserve. Pair their
remaining incident edges into fans and route within these parts to close
whole batches of fans to simple cycles. Partition the unused reserve by the
biclique-free bound. This isolates enough targets for the degree-weighted
local-to-global reduction.
-/

open SimpleGraph Finset
open scoped Classical
namespace Weighted184
universe u
variable {V : Type u} [Fintype V]

theorem targets {k : ℕ} (hk : 16 ≤ k) (hlo : k^100 ≤ Fintype.card V)
    (hlog : 32*k^80*Nat.log 2 (Fintype.card V) ≤ k^88)
    (F R : SimpleGraph V) (X : Finset V) (hX : Fintype.card V ≤ 4*X.card)
    (hd : ∀ x ∈ X, k^88 ≤ R.degree x) (hm : F.edgeFinset.card ≤ k^110)
    (C : CutPartition R (k^80)) :
    ∃ T : Finset V, T ⊆ X ∧ Fintype.card V ≤ 8*T.card ∧
      (∀ x ∈ T, F.degree x ≤ k^50) ∧ (∀ x ∈ T, ∃ B ∈ C.parts, x ∈ B) := by
  classical
  let U := X ∩ C.outside
  let Z := X.filter fun x => k^50 < F.degree x
  have hu : U.card * k^88 ≤ 2*k^80*Fintype.card V*Nat.log 2 (Fintype.card V) := calc
    _ = ∑ _x ∈ U, k^88 := by simp
    _ ≤ ∑ x ∈ U, R.degree x := sum_le_sum fun x hx => hd x (mem_inter.mp hx).1
    _ ≤ ∑ x ∈ C.outside, R.degree x := sum_le_sum_of_subset inter_subset_right
    _ ≤ _ := C.outside_degree_le
  have hz : Z.card * k^50 ≤ 2*k^110 := calc
    _ = ∑ _x ∈ Z, k^50 := by simp
    _ ≤ ∑ x ∈ Z, F.degree x := sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x : V, F.degree x := sum_le_sum_of_subset (subset_univ _)
    _ = 2*F.edgeFinset.card := F.sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left _ hm
  obtain ⟨hU,hZ⟩ := FinalBudget.bad_counts hk hlo hlog hu hz
  let T := X \ (U ∪ Z)
  have cover : X ⊆ T ∪ (U ∪ Z) := by
    intro x hx
    by_cases h : x ∈ U ∪ Z
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have bound : X.card ≤ T.card + (U.card + Z.card) := (card_le_card cover).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  refine ⟨T, sdiff_subset, by omega, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxX,h⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun hi => h (mem_union_right _ (mem_filter.mpr ⟨hxX,hi⟩))
  · intro x hx
    obtain ⟨hxX,h⟩ := mem_sdiff.mp hx
    have hO : x ∉ C.outside := fun ho => h (mem_union_left _ (mem_inter.mpr ⟨hxX,ho⟩))
    have hC : x ∈ C.parts.biUnion id := by
      by_contra hn
      exact hO (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    exact mem_biUnion.mp hC

end Weighted184

namespace Weighted184
open SimpleGraph
open scoped Classical
universe u

theorem localPeel : ∃ C B : ℕ,
    LargeLocal.{u} (fun b d => (b:ℝ) ≤ d*Real.log ((b:ℝ)+2)^(2:ℝ)) C B := by
  classical
  obtain ⟨Ct,ht⟩ := thin_of_roughStrip.{u} (roughStrip_of_pathPartition Rough.pathPartition)
  obtain ⟨Cs,hs⟩ := sparse_packing.{u}
  obtain ⟨B,hB⟩ := final_scale Ct
  refine ⟨Ct+36+Cs,B,?_⟩
  intro V _ G X hb hx hg
  obtain ⟨k,hk,hlo,hhi,hd,hm,hlog⟩ := hB _ hb
  have hk0 : 0 < k := by omega
  obtain ⟨R,hRG,hfree,hres⟩ := exists_reserve_all G X hk hhi (fun x hx => hd _ (hg x hx).2)
  let G₀ := G.deleteEdges R.edgeSet
  obtain ⟨P₀,hP₀,hcard₀,ht₀⟩ := ht G₀
  let F := rest G₀ P₀
  let H := rest G P₀
  have hP₀G : Packing G P₀ := assembly_packing_mono (G.deleteEdges_le _) hP₀
  have hRH : R ≤ H := by
    intro x y hr
    refine deleteEdges_adj.mpr ⟨hRG hr, fun he => ?_⟩
    have h := used_sub hP₀ he
    simp only [G₀,edgeSet_deleteEdges] at h
    exact h.2 hr
  have hFH : F ≤ H := by
    intro x y h
    obtain ⟨h₀,hu⟩ := deleteEdges_adj.mp h
    exact deleteEdges_adj.mpr ⟨(G.deleteEdges_le _) h₀,hu⟩
  have hFR : Disjoint F.edgeSet R.edgeSet := by
    simp only [F,rest,G₀,edgeSet_deleteEdges]
    exact Set.disjoint_left.mpr fun _ he hr => he.1.2 hr
  have hmF : F.edgeFinset.card ≤ k^110 := hm _ ht₀
  obtain ⟨D⟩ := nonempty_cutPartition R (k^80)
  obtain ⟨T,hTX,h8,hDT,hCT⟩ := targets hk hlo hlog F R X hx hres hmF D
  obtain ⟨A,E,hfa,hlen,hidx,hcost⟩ := exists_fanPacking F T D.parts (h := k^10)
    hDT D.disjoint hCT (Nat.one_le_pow _ _ hk0)
  obtain ⟨hbudget,hdiam⟩ := FinalBudget.routing_budget hk hlo hhi
  obtain ⟨r⟩ := nonempty_routes hfa D.expands hlen (hidx.trans hmF) (pow_pos hk0 60) hbudget hdiam
  obtain ⟨P₁,hP₁,hcard₁,_,_,htarget,_⟩ := assemble_fans hFH hRH hFR hfa r
  have hc : P₁.card ≤ 36*Fintype.card V := hcard₁.trans
    (hcost.trans (FinalBudget.packing_budget hk hlo hhi hmF D.card_mul_le))
  let J := rest H P₁
  let R' := R ⊓ J
  obtain ⟨Q,hQ,hcover,hcostQ⟩ := hs R' (hfree.mono inf_le_left)
  have hQJ : Packing J Q := assembly_packing_mono inf_le_right hQ
  have hi (x : V) (hxT : x ∈ T) : (rest J Q).IsIsolated x := by
    intro y hxy
    obtain ⟨hJ,hnot⟩ := deleteEdges_adj.mp hxy
    apply hnot
    rw [hcover]
    have hr : R.Adj x y := by
      by_contra hn
      obtain ⟨hH,hn₁⟩ := deleteEdges_adj.mp hJ
      obtain ⟨hG,hn₀⟩ := deleteEdges_adj.mp hH
      have hF : F.Adj x y := deleteEdges_adj.mpr ⟨deleteEdges_adj.mpr ⟨hG, hn⟩,hn₀⟩
      exact hn₁ (htarget x hxT y hF)
    exact (show R'.Adj x y from ⟨hr,hJ⟩)
  refine ⟨P₀ ∪ (P₁ ∪ Q),T,Thinning.append_packing hP₀G (Thinning.append_packing hP₁ hQJ),?_,hTX,h8,?_⟩
  · calc
      _ ≤ P₀.card + (P₁.card + Q.card) := (Finset.card_union_le ..).trans
        (Nat.add_le_add_left (Finset.card_union_le ..) _)
      _ ≤ Ct*Fintype.card V + (36*Fintype.card V + Cs*Fintype.card V) :=
        Nat.add_le_add hcard₀ (Nat.add_le_add hc hcostQ)
      _ = _ := by ring
  · rw [Thinning.rest_union, Thinning.rest_union]
    exact hi

theorem ordinary : Erdos184Audit.Ordinary.{u} := by
  obtain ⟨C,B,hl⟩ := localPeel.{u}
  exact spec_of_large_log_peel (p := 2) (by norm_num) hl

end Weighted184
