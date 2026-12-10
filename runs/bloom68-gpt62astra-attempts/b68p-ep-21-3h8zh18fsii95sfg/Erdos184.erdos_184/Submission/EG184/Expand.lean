import Submission.EG184.Defs
import Submission.EG184.ExpandBulk
import Submission.EG184.ExpandLayers

/-!
# Two resilient routing oracles

* `EG184.bulk_route` (also `bulk_route_real`) routes within an expanding region
  after simultaneous vertex and edge deletions. `expOn_delete` gives the
  corresponding expansion guarantee, even without a budget on the deletions.
* `EG184.exists_bin_route_lists` chooses all tests **before** the bin and the
  deletions. The tests are subsets of neighborhoods, two per ordered pair
  before deduplication. Hitting them gives both bin degree and a short simple
  unused-edge path between arbitrary surviving bin vertices.
-/

open SimpleGraph

namespace EG184

variable {V : Type*} [Fintype V]

namespace Expand

open Classical in
/-- Follow ranks in the bin, excluding used neighbors of the target throughout.
One initial unrestricted-rank step handles even a rank-zero start whose direct
edge to the target was deleted. Loop erasure is done only after routing. -/
private theorem rank_route {J : SimpleGraph V} {y : V} {T b : ℕ}
    (r : V → ℕ) (L : V → Finset V) (hr : ∀ v, r v ≤ T) (hzero : ∀ v, r v = 0 → J.Adj y v)
    (hadj : ∀ v, L v ⊆ nb J v Finset.univ) (hpred : ∀ v, 0 < r v → ∀ z ∈ L v, r z < r v)
    (B : Finset V) (hl : ∀ v, 2*b ≤ (L v ∩ B).card) (F : Finset V) (U : SimpleGraph V)
    (hbudget : F.card + U.maxDegree < b) {x : V} (hx : x ∈ B \ F) (hy : y ∈ B \ F) :
    ∃ p : J.Walk x y, p.IsPath ∧ p.length ≤ T+2 ∧ (∀ z ∈ p.support, z ∈ B \ F) ∧
      ∀ e ∈ p.edges, e ∉ U.edgeSet := by
  classical
  have choose_step (v : V) : ∃ z ∈ L v, z ∈ B \ F ∧ ¬U.Adj y z ∧ (J \ U).Adj v z := by
    let C := (F ∪ nb U y Finset.univ) ∪ nb U v Finset.univ
    have hc : C.card ≤ F.card + 2*U.maxDegree := by
      have h₁ := Finset.card_union_le F (nb U y Finset.univ)
      have h₂ := Finset.card_union_le (F ∪ nb U y Finset.univ) (nb U v Finset.univ)
      have h₃ := nb_univ_card_le_maxDegree U y
      have h₄ := nb_univ_card_le_maxDegree U v
      dsimp only [C]; omega
    have hlt : C.card < (L v ∩ B).card := by have := hl v; omega
    obtain ⟨z,hz,hzC⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨hzL,hzB⟩ := Finset.mem_inter.mp hz
    have hz' : (z ∉ F ∧ ¬U.Adj y z) ∧ ¬U.Adj v z := by
      simpa only [C,Finset.mem_union,not_or,mem_nb,Finset.mem_univ,true_and] using hzC
    exact ⟨z,hzL,Finset.mem_sdiff.mpr ⟨hzB,hz'.1.1⟩,hz'.1.2,(mem_nb.mp (hadj v hzL)).2,hz'.2⟩
  have descend (i : ℕ) : ∀ v, r v = i → v ∈ B \ F → ¬U.Adj y v →
      ∃ w : (J \ U).Walk v y, w.length ≤ i+1 ∧ ∀ z ∈ w.support, z ∈ B \ F := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro v hi hv hu
      by_cases h0 : r v = 0
      · have h : (J \ U).Adj v y := (show (J \ U).Adj y v from ⟨hzero v h0,hu⟩).symm
        refine ⟨h.toWalk,by rw [h.length_toWalk]; omega,?_⟩
        intro z hz
        simp only [h.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hv
        · exact hy
      · obtain ⟨z,hzL,hz,hu',hvz⟩ := choose_step v
        have hzlt := hpred v (Nat.pos_of_ne_zero h0) z hzL
        obtain ⟨w,hw,hs⟩ := ih (r z) (hzlt.trans_eq hi) z rfl hz hu'
        exact ⟨.cons hvz w,by simp only [Walk.length_cons]; omega,
          by simpa [Walk.support_cons] using And.intro hv hs⟩
  obtain ⟨z,_,hz,hu,hxz⟩ := choose_step x
  obtain ⟨w,hw,hs⟩ := descend (r z) z rfl hz hu
  apply path_of_unused_walk (.cons hxz w)
  · simp only [Walk.length_cons]; have := hr z; omega
  · simpa [Walk.support_cons] using And.intro hx hs

end Expand

open Classical in
/-- Uniform bin routing oracle. There are at most `2 N²` tests, all of size
exactly `k^97`. The budget `|F| + Δ(U) < k^80` needs neither extra endpoint
exceptions nor an assumption that the used graph is a subgraph of `J`.
The path length is bounded by `4 k² + 2`. -/
theorem exists_bin_route_lists {J : SimpleGraph V} {k : ℕ} (hk : 10000 ≤ k)
    (hN : Fintype.card V ≤ k^100) (hN2 : 2 ≤ Fintype.card V)
    (he : ExpOn J Finset.univ ((k:ℝ)^99)) :
    ∃ D : Finset (Finset V), D.card ≤ 2*(Fintype.card V)^2 ∧
      (∀ s ∈ D, s.card = k^97 ∧ ∃ v, s ⊆ nb J v Finset.univ) ∧
      ∀ B : Finset V, (∀ s ∈ D, k^80 ≤ (s ∩ B).card) →
        (∀ v, k^80 ≤ (nb J v B).card) ∧
        ∀ (F : Finset V) (U : SimpleGraph V), F.card + U.maxDegree < k^80 →
          ∀ ⦃x y : V⦄, x ∈ B \ F → y ∈ B \ F →
            ∃ p : J.Walk x y, p.IsPath ∧ p.length ≤ 4*k^2+2 ∧ (∀ z ∈ p.support, z ∈ B \ F) ∧
              ∀ e ∈ p.edges, e ∉ U.edgeSet := by
  classical
  obtain ⟨r,L,hr,hzero,hsize,hadj,hpred⟩ := Expand.exists_rank_lists hk hN hN2 he
  obtain ⟨D,hD,hs,hit⟩ := Expand.exists_split_tests L hsize hadj
  refine ⟨D,hD,hs,?_⟩
  intro B hB
  have hl := hit B (k^80) hB
  constructor
  · intro v
    have hsub : L v v ∩ B ⊆ nb J v B := by
      intro z hz
      obtain ⟨hzL,hzB⟩ := Finset.mem_inter.mp hz
      exact mem_nb.mpr ⟨hzB,(mem_nb.mp (hadj v v hzL)).2⟩
    have := hl v v; have := Finset.card_le_card hsub; omega
  · intro F U hb x y hx hy
    exact Expand.rank_route (r y) (L y) (hr y) (hzero y) (hadj y) (hpred y) B (hl y) F U hb hx hy

end EG184
