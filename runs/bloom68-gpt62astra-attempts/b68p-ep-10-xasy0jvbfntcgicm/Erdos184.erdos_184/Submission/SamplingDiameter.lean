import Submission.Core
import Submission.Hierarchy
import Submission.SamplingAnchors

/-! From a robust cut condition on a reservoir to short, simple paths in
the faulted induced graph. The length bound packs open neighborhoods of
vertices in distance layers `0,3,6,...` of a shortest path. -/

open Finset SimpleGraph
open scoped Classical
namespace EGSolve.Sampling
open Hierarchy (Robust degreeTo)
variable {V : Type*} [Fintype V]

/-- A reachable pair has a short geodesic in any graph of high minimum degree. -/
theorem length_le_of_density (H : SimpleGraph V) {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V ≤ q*d) (hm : ∀ x, d ≤ 8*H.degree x) {u v : V}
    (h : H.Reachable u v) : ∃ p : H.Walk u v, p.IsPath ∧ p.length ≤ 24*q := by
  classical
  obtain ⟨p,hp,hl⟩ := h.exists_path_of_dist
  let I := range (p.length / 3 + 1)
  let N := fun i => H.neighborFinset (p.getVert (3*i))
  have hdists (i) (hi : i ∈ I) : H.dist u (p.getVert (3*i)) = 3*i := by
    have hi' := mem_range.mp hi
    rw [← length_eq_dist_of_subwalk hl (p.isSubwalk_take (3*i)), p.take_length]
    exact min_eq_left (by omega)
  have hpack : (I : Set ℕ).PairwiseDisjoint N := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr; intro w hwi hwj
    have he₁ := (H.mem_neighborFinset (p.getVert (3*i)) w).mp hwi
    have he₂ := (H.mem_neighborFinset (p.getVert (3*j)) w).mp hwj
    have h₁ := he₁.diff_dist_adj (u := u)
    have h₂ := he₂.diff_dist_adj (u := u)
    rw [hdists i hi] at h₁; rw [hdists j hj] at h₂
    omega
  have hcard : I.card*d ≤ (8*q)*d := calc
    _ = ∑ _i ∈ I, d := by simp
    _ ≤ ∑ i ∈ I, 8*(N i).card := sum_le_sum fun i _ => by simpa [N] using hm (p.getVert (3*i))
    _ = 8*(I.biUnion N).card := by rw [card_biUnion hpack, mul_sum]
    _ ≤ 8*(q*d) := Nat.mul_le_mul_left _ ((card_le_univ _).trans hn)
    _ = _ := by ring
  have hh := Nat.le_of_mul_le_mul_right hcard hd
  simp only [I,card_range] at hh
  exact ⟨p,hp,by omega⟩

/-- Simultaneous faults: `Z` and the fault graph can also contain vertices or
edges outside the sample. The reachability assertion makes sense on an empty
reservoir as well. -/
theorem preconnected_of_robust {G F : SimpleGraph V} {R Z : Finset V} {k f : ℕ}
    (hr : Robust G R k f) (hz : Z.card ≤ k) (hf : F.maxDegree ≤ f) :
    ((G \ F).induce ((R \ Z : Finset V) : Set V)).Preconnected := by
  classical
  let S := R \ Z
  let H := (G \ F).induce (S : Set V)
  intro x y
  change H.Reachable x y
  by_contra hxy
  let A := S.filter (fun v => ∃ hv : v ∈ S, H.Reachable x ⟨v,hv⟩)
  let C := S \ A
  have haS : A ⊆ S := filter_subset ..
  have hcS : C ⊆ S := sdiff_subset
  have hx : (x : V) ∈ A := mem_filter.mpr ⟨x.2,x.2,Reachable.rfl⟩
  have hy : (y : V) ∈ C := mem_sdiff.mpr ⟨y.2,fun ha => by
    obtain ⟨_,_,h⟩ := mem_filter.mp ha; exact hxy h⟩
  have he {a b : V} (ha : a ∈ A) (hb : b ∈ C) (hadj : G.Adj a b) : F.Adj a b := by
    by_contra hnf
    obtain ⟨_,hva,hxa⟩ := mem_filter.mp ha
    have hH : H.Adj ⟨a,hva⟩ ⟨b,hcS hb⟩ := ⟨hadj,hnf⟩
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hcS hb,hcS hb,hxa.trans hH.reachable⟩)
  have hu : A ∪ C = R \ Z := union_sdiff_of_subset haS
  rcases hr.after_delete Z A C hz hu ⟨x,hx⟩ ⟨y,hy⟩ (by exact disjoint_sdiff) with
    ⟨a,ha,hdeg⟩ | ⟨b,hb,hdeg⟩
  · apply hdeg.not_ge
    refine le_trans (card_le_card (show nbhd G C a ⊆ F.neighborFinset a from ?_))
      ((F.card_neighborFinset_eq_degree a) ▸ (F.degree_le_maxDegree a).trans hf)
    intro b hb; obtain ⟨hc,hg⟩ := mem_nbhd.mp hb
    exact (F.mem_neighborFinset a b).mpr (he ha hc hg)
  · apply hdeg.not_ge
    refine le_trans (card_le_card (show nbhd G A b ⊆ F.neighborFinset b from ?_))
      ((F.card_neighborFinset_eq_degree b) ▸ (F.degree_le_maxDegree b).trans hf)
    intro a ha; obtain ⟨hc,hg⟩ := mem_nbhd.mp ha
    exact (F.mem_neighborFinset b a).mpr (he hc hb hg.symm).symm

/-- Routing interface. Paths live on the subtype, so every vertex survives
both the initial restriction and the vertex deletion; their edges are not
faulty. -/
theorem short_paths_of_robust {G F : SimpleGraph V} {R Z : Finset V} {q d k f : ℕ}
    (hr : Robust G R k f) (hz : Z.card ≤ k) (hf : F.maxDegree ≤ f)
    (hd : 0 < d) (hsize : R.card ≤ q*d) (hdeg : ∀ v ∈ R, d ≤ 6*degreeTo G R v)
    (hslack : 24*(k+f) ≤ d) (x y : ↥(R \ Z)) :
    ∃ p : ((G \ F).induce ((R \ Z : Finset V) : Set V)).Walk x y, p.IsPath ∧ p.length ≤ 24*q := by
  classical
  let S := R \ Z
  apply length_le_of_density _ hd ((Fintype.card_coe _).trans_le ((card_le_card sdiff_subset).trans hsize))
    _ (preconnected_of_robust hr hz hf x y)
  intro v
  have hdi := Hierarchy.degreeTo_induce (G \ F) (R \ Z) v
  let H := (G \ F).induce (S : Set V)
  have irrel (a b : Fintype (H.neighborSet v)) :
      @SimpleGraph.degree _ H v a = @SimpleGraph.degree _ H v b := by rw [Subsingleton.elim a b]
  apply le_trans _ (Nat.mul_le_mul_left 8 (hdi.trans (irrel _ _)).le)
  have hsub : nbhd G R v ⊆ (nbhd (G \ F) S v ∪ Z) ∪ F.neighborFinset v := by
    intro w hw
    obtain ⟨hwr,hg⟩ := mem_nbhd.mp hw
    by_cases hf : F.Adj v w
    · exact mem_union_right _ ((F.mem_neighborFinset _ _).mpr hf)
    apply mem_union_left
    by_cases hz : w ∈ Z
    · exact mem_union_right _ hz
    · exact mem_union_left _ (mem_nbhd.mpr ⟨mem_sdiff.mpr ⟨hwr,hz⟩,hg,hf⟩)
  have hb := (card_le_card hsub).trans (card_union_le ..)
  have hb' := card_union_le (nbhd (G \ F) S v) Z
  rw [F.card_neighborFinset_eq_degree] at hb
  have hh : d ≤ 6*(nbhd G R v).card := hdeg v (mem_sdiff.mp v.2).1
  have := (F.degree_le_maxDegree v).trans hf
  change d ≤ 8*(nbhd (G \ F) S v).card
  omega

end EGSolve.Sampling
