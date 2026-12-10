import Submission.CoreLayers

/-!
# A single edge-avoiding route through a robust core

Both endpoints first enter a reservoir `R` and then descend the fixed ranks of
`CoreLayers` toward the same anchor. New transit vertices avoid not only `T`
and the used edges of the current vertex, but also the used edges of the
anchor: this keeps the last (rank-one) step available. Erasing loops after
joining the two walks allows their descents to overlap.
-/

namespace Erdos184.Core

open Finset

variable {V : Type*}

/-- Reservoir vertices joined to `v` by an edge in the used set `U`. Its
cardinality is the used degree *toward the reservoir*, not a global load. -/
noncomputable def usedNeighbors (R : Finset V) (U : Finset (Sym2 V)) (v : V) : Finset V :=
  open scoped Classical in R.filter (fun z ↦ s(v, z) ∈ U)

@[simp] theorem mem_usedNeighbors {R : Finset V} {U : Finset (Sym2 V)} {v z : V} :
    z ∈ usedNeighbors R U v ↔ z ∈ R ∧ s(v, z) ∈ U := by
  classical exact mem_filter

theorem usedNeighbors_subset (R : Finset V) (U : Finset (Sym2 V)) (v : V) :
    usedNeighbors R U v ⊆ R := fun _ hw ↦ (mem_usedNeighbors.mp hw).1

/-- Evaluate `usedNeighbors` using a caller's decision procedure. -/
theorem usedNeighbors_eq_filter (R : Finset V) (U : Finset (Sym2 V)) (v : V)
    [DecidablePred (fun z ↦ s(v, z) ∈ U)] :
    usedNeighbors R U v = R.filter (fun z ↦ s(v, z) ∈ U) := by
  ext z
  simp only [mem_usedNeighbors, mem_filter]

section Decidable
variable [DecidableEq V]

/-- The same counting step works for the initial neighbor and each descent.
No assumption of disjointness between the three forbidden sets is needed. -/
private theorem exists_fresh_choice {C R T : Finset V} {U : Finset (Sym2 V)} {a v : V}
    (hCR : C ⊆ R)
    (hC : T.card + (usedNeighbors R U a).card + (usedNeighbors R U v).card < C.card) :
    ∃ w ∈ C, w ∈ R \ T ∧ s(a, w) ∉ U ∧ s(v, w) ∉ U := by
  let B := (T ∪ usedNeighbors R U a) ∪ usedNeighbors R U v
  have hB : B.card ≤ T.card + (usedNeighbors R U a).card + (usedNeighbors R U v).card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  obtain ⟨w, hw, hwB⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_lt hC)
  have hwR := hCR hw
  simp only [B, mem_union, mem_usedNeighbors, hwR, true_and, not_or] at hwB
  exact ⟨w, hw, mem_sdiff.mpr ⟨hwR, hwB.1.1⟩, hwB.1.2, hwB.2⟩

variable (G : SimpleGraph V)

/-- Descending from a transit vertex costs at most its rank. The induction
invariant includes freshness of the edge to the anchor whenever it exists. -/
private theorem exists_descent {Q R T : Finset V} {U : Finset (Sym2 V)} {g D : ℕ} {a : V}
    (hRQ : R ⊆ Q) (hcover : robustLayer G Q a g D = Q) (ha : a ∈ R \ T)
    (hprior : ∀ z ∈ R \ T, 2 ≤ robustRank G Q a g z →
      T.card + (usedNeighbors R U a).card + (usedNeighbors R U z).card <
        ((robustPrior G Q a g z) ∩ R).card) (z₀ : V) :
    z₀ ∈ R \ T → s(a, z₀) ∉ U → ∃ p : G.Walk z₀ a,
      p.length ≤ robustRank G Q a g z₀ ∧ Disjoint p.edges.toFinset U ∧
        ∀ w ∈ p.support, w ∈ R \ T := by
  induction z₀ using (measure (robustRank G Q a g)).wf.induction
  rename_i z ih
  intro hz hfresh
  obtain ⟨_, hr0, hr1, _⟩ := robustRank_of_cover G hcover (hRQ (mem_sdiff.mp hz).1)
  by_cases h0 : robustRank G Q a g z = 0
  · obtain rfl := hr0.mp h0
    exact ⟨.nil, Nat.zero_le _, by simp, by simpa using ha⟩
  by_cases h1 : robustRank G Q a g z = 1
  · have hfresh' : s(z, a) ∉ U := Sym2.eq_swap (a := a) (b := z) ▸ hfresh
    refine ⟨(hr1 h1).symm.toWalk, ?_, ?_, ?_⟩
    · simp [h1]
    · simpa [SimpleGraph.Adj.edges_toWalk] using hfresh'
    · intro w hw
      simp only [SimpleGraph.Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
  have h2 : 2 ≤ robustRank G Q a g z := by omega
  obtain ⟨w, hwP, hw, haw, hzw⟩ := exists_fresh_choice inter_subset_right (hprior z hz h2)
  obtain ⟨_, hAdj, hlt⟩ := robustPrior_spec G (hRQ (mem_sdiff.mp ha).1) (by omega)
    (mem_inter.mp hwP).1
  obtain ⟨p, hp, hU, hs⟩ := ih w hlt hw haw
  refine ⟨.cons hAdj p, ?_, ?_, ?_⟩
  · simp only [SimpleGraph.Walk.length_cons]; omega
  · simpa only [SimpleGraph.Walk.edges_cons, List.toFinset_cons, disjoint_insert_left] using
      And.intro hzw hU
  · simpa only [SimpleGraph.Walk.support_cons, List.forall_mem_cons] using And.intro hz hs

/-- On a simple path whose support is contained in `S` together with its two
endpoints, every interior occurrence belongs to `S`. This includes nil paths. -/
theorem interior_mem_of_path_support {x y : V} {p : G.Walk x y} {S : Finset V}
    (hp : p.IsPath) (hs : ∀ w ∈ p.support, w ∈ insert x (insert y S)) :
    ∀ w ∈ p.support.tail.dropLast, w ∈ S := by
  have hhead : (x :: p.support.tail).Nodup := by
    simpa only [p.cons_tail_support] using hp.support_nodup
  have hend : (p.support.dropLast ++ [y]).Nodup := by
    simpa only [p.dropLast_support_concat] using hp.support_nodup
  intro w hw
  have ht : w ∈ p.support.tail := List.mem_of_mem_dropLast hw
  have hd : w ∈ p.support.dropLast := List.tail_subset _ (by rwa [List.tail_dropLast])
  have hnx : w ≠ x := fun h ↦ (List.nodup_cons.mp hhead).1 (h ▸ ht)
  have hny : w ≠ y := (List.nodup_append.mp hend).2.2 w hd y (by simp)
  simpa only [mem_insert, hnx, hny, false_or] using hs w (List.tail_subset _ ht)

variable [DecidableRel G.Adj]

/-- Enter `R` by a fresh edge, then descend. Only the endpoint `e` may be
outside the allowed transit set. -/
private theorem exists_anchor_walk {Q R T : Finset V} {U : Finset (Sym2 V)} {g D : ℕ} {a e : V}
    (hRQ : R ⊆ Q) (hcover : robustLayer G Q a g D = Q) (ha : a ∈ R \ T)
    (hprior : ∀ z ∈ R \ T, 2 ≤ robustRank G Q a g z →
      T.card + (usedNeighbors R U a).card + (usedNeighbors R U z).card <
        ((robustPrior G Q a g z) ∩ R).card)
    (hdeg : T.card + (usedNeighbors R U a).card + (usedNeighbors R U e).card <
      (R.filter (G.Adj e)).card) :
    ∃ p : G.Walk e a, p.length ≤ D + 1 ∧ Disjoint p.edges.toFinset U ∧
      ∀ w ∈ p.support, w ∈ insert e (R \ T) := by
  obtain ⟨z, hzN, hz, haz, hez⟩ := exists_fresh_choice (filter_subset ..) hdeg
  obtain ⟨hzR, heAdj⟩ := mem_filter.mp hzN
  obtain ⟨p, hp, hU, hs⟩ := exists_descent G hRQ hcover ha hprior z hz haz
  have hr := (robustRank_of_cover G hcover (hRQ hzR)).1
  refine ⟨.cons heAdj p, Nat.add_le_add_right (hp.trans hr) 1, ?_, ?_⟩
  · simpa only [SimpleGraph.Walk.edges_cons, List.toFinset_cons, disjoint_insert_left] using
      And.intro hez hU
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (hs w hw)

/-- Single-anchor form using only the actual used degrees. Each cardinality
inequality is local to the vertex at which a choice is made. -/
theorem exists_single_route_at {Q R T : Finset V} {U : Finset (Sym2 V)} {g D : ℕ} {a x y : V}
    (hRQ : R ⊆ Q) (hcover : robustLayer G Q a g D = Q) (ha : a ∈ R \ T)
    (hprior : ∀ z ∈ R \ T, 2 ≤ robustRank G Q a g z →
      T.card + (usedNeighbors R U a).card + (usedNeighbors R U z).card <
        ((robustPrior G Q a g z) ∩ R).card)
    (hx : T.card + (usedNeighbors R U a).card + (usedNeighbors R U x).card <
      (R.filter (G.Adj x)).card)
    (hy : T.card + (usedNeighbors R U a).card + (usedNeighbors R U y).card <
      (R.filter (G.Adj y)).card) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ 2 * D + 2 ∧ Disjoint p.edges.toFinset U ∧
      (∀ z ∈ p.support, z ∈ insert x (insert y (R \ T))) ∧
      (∀ z ∈ p.support.tail.dropLast, z ∈ R \ T) := by
  obtain ⟨p, hp, hpU, hps⟩ := exists_anchor_walk G hRQ hcover ha hprior hx
  obtain ⟨q, hq, hqU, hqs⟩ := exists_anchor_walk G hRQ hcover ha hprior hy
  let walk := p.append q.reverse
  have hlen : walk.length ≤ 2 * D + 2 := by
    simp only [walk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  have hU : Disjoint walk.edges.toFinset U := by
    simpa only [walk, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.toFinset_append, List.toFinset_reverse, disjoint_union_left] using And.intro hpU hqU
  have hs : ∀ w ∈ walk.bypass.support, w ∈ insert x (insert y (R \ T)) := by
    intro w hw
    have h : w ∈ p.support ∨ w ∈ q.support := by
      simpa only [walk, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] using walk.support_bypass_subset_support hw
    rcases h with h | h
    · exact insert_subset_insert x (subset_insert y _) (hps w h)
    · exact mem_insert_of_mem (hqs w h)
  have he : walk.bypass.edges.toFinset ⊆ walk.edges.toFinset := by
    intro e h
    exact List.mem_toFinset.mpr (walk.edges_bypass_subset_edges (List.mem_toFinset.mp h))
  exact ⟨walk.bypass, walk.bypass_isPath, walk.length_bypass_le_length.trans hlen,
    hU.mono_left he, hs, interior_mem_of_path_support G walk.bypass_isPath hs⟩

/-- Uniform degree bounds, with the caller's equality and adjacency decisions. -/
theorem exists_single_route_of_decidable {Q R T : Finset V} {U : Finset (Sym2 V)}
    {g D K A H : ℕ} {a x y : V}
    (hRQ : R ⊆ Q)
    (hcover : ∀ b ∈ R, robustLayer G Q b g D = Q)
    (hprior : ∀ b ∈ R, ∀ z ∈ R, 2 ≤ robustRank G Q b g z →
      K ≤ ((robustPrior G Q b g z) ∩ R).card)
    (ha : a ∈ R \ T) (haUsed : (usedNeighbors R U a).card ≤ A)
    (hload : ∀ z ∈ R \ T, (usedNeighbors R U z).card ≤ H)
    (hK : T.card + A + H + 2 < K)
    (hx : T.card + A + (usedNeighbors R U x).card + 2 < (R.filter (G.Adj x)).card)
    (hy : T.card + A + (usedNeighbors R U y).card + 2 < (R.filter (G.Adj y)).card) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ 2 * D + 2 ∧ Disjoint p.edges.toFinset U ∧
      (∀ z ∈ p.support, z ∈ insert x (insert y (R \ T))) ∧
      (∀ z ∈ p.support.tail.dropLast, z ∈ R \ T) := by
  have haR := (mem_sdiff.mp ha).1
  apply exists_single_route_at G hRQ (hcover a haR) ha _ (by omega) (by omega)
  intro z hz h2
  have hP := hprior a haR z (mem_sdiff.mp hz).1 h2
  have hzUsed := hload z hz
  omega

end Decidable

variable (G : SimpleGraph V)

open scoped Classical in
/-- The deterministic robust single-route lemma. The fixed layer and prior-set
hypotheses can be supplied once for all possible anchors of the reservoir.
The endpoints need not lie in the core or avoid `T`, and need not be distinct. -/
theorem exists_single_route {Q R T : Finset V} {U : Finset (Sym2 V)} {g D K A H : ℕ} {a x y : V}
    (hRQ : R ⊆ Q)
    (hcover : ∀ b ∈ R, robustLayer G Q b g D = Q)
    (hprior : ∀ b ∈ R, ∀ z ∈ R, 2 ≤ robustRank G Q b g z →
      K ≤ ((robustPrior G Q b g z) ∩ R).card)
    (ha : a ∈ R \ T) (haUsed : (usedNeighbors R U a).card ≤ A)
    (hload : ∀ z ∈ R \ T, (usedNeighbors R U z).card ≤ H)
    (hK : T.card + A + H + 2 < K)
    (hx : T.card + A + (usedNeighbors R U x).card + 2 < (R.filter (G.Adj x)).card)
    (hy : T.card + A + (usedNeighbors R U y).card + 2 < (R.filter (G.Adj y)).card) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ 2 * D + 2 ∧ Disjoint p.edges.toFinset U ∧
      (∀ z ∈ p.support, z ∈ insert x (insert y (R \ T))) ∧
      (∀ z ∈ p.support.tail.dropLast, z ∈ R \ T) :=
  exists_single_route_of_decidable G hRQ hcover hprior ha haUsed hload hK hx hy

end Erdos184.Core
