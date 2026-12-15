import Submission.Erdos74ShiftFour
import Submission.Erdos74Complete
import Submission.Erdos74Sigma
import Lean.Util.CollectAxioms

/-!
# Infinite chromatic number with arbitrary zero startup

For fixed tuple length, the finite shift graphs have arbitrarily large
chromatic number: the iterated powerset coloring argument starts with an
arbitrary number of colors.  Their countable disjoint union retains the
large odd-walk lower bound while having infinite chromatic number.

The sharp complete-graph bound controls the deletion profile at all larger
sizes, while small subgraphs are already bipartite.  Consequently any budget
which dominates `(n-1)^2/4` beyond a prescribed initial segment is allowed,
with no condition on the values on that segment.  This is a partial result,
not a proof of Erdős 74 for all divergent budgets.  No conjectural assertion
from `Submission.Spec` is used.
-/

open SimpleGraph Research74ShiftFour

namespace Research74InfiniteChromaticStartup

/-- A coloring of the finite shift graph forces the size of its ordered base
    set below the iterated powerset color count. -/
theorem colorable_size_le_tower (n k c : ℕ)
    (hc : (shift n (k+1)).Colorable c) : n ≤ colorTower k c :=
  singleton_color_card (color_to_singleton n k c hc)

/-- Generalization of `Research74ShiftFour.not_three` to an arbitrary finite
    number of colors, including zero. -/
theorem not_colorable_of_tower_lt {n k c : ℕ} (hn : colorTower k c < n) :
    ¬ (shift n (k+1)).Colorable c := by
  intro hc
  have h := colorable_size_le_tower n k c hc
  omega

/-- The `c`th finite shift component has tuple length `k+1` and needs more
    than `c` colors. -/
abbrev componentVertices (k c : ℕ) := Seq (colorTower k c + 1) (k+1)

def component (k c : ℕ) : SimpleGraph (componentVertices k c) :=
  shift (colorTower k c + 1) (k+1)

theorem component_not_colorable (k c : ℕ) : ¬ (component k c).Colorable c := by
  apply not_colorable_of_tower_lt
  omega

/-- Countable disjoint union of the finite components at a fixed tuple length. -/
noncomputable def shiftUnion (k : ℕ) : SimpleGraph (Σ c, componentVertices k c) :=
  Research74Sigma.sigmaGraph (component k)

/-- The components have unbounded finite chromatic numbers. -/
theorem shiftUnion_chromatic_top (k : ℕ) : (shiftUnion k).chromaticNumber = ⊤ :=
  Research74Sigma.sigmaGraph_chromatic_top (component k) (component_not_colorable k)

/-- Small-subgraph bipartiteness is preserved by a disjoint union.  The finite
    hypothesis is essential: `Set.ncard` is zero for an infinite set. -/
theorem sigma_small_bipartite {V : ℕ → Type*} (H : ∀ i, SimpleGraph (V i)) (r : ℕ)
    (hsmall : ∀ i (B : (H i).Subgraph), B.verts.Finite →
      B.verts.ncard ≤ r → B.coe.IsBipartite)
    (A : (Research74Sigma.sigmaGraph H).Subgraph) (hfin : A.verts.Finite)
    (hcard : A.verts.ncard ≤ r) : A.coe.IsBipartite := by
  classical
  let Es : ∀ i, Set (Sym2 (V i)) := fun _ => ∅
  have hlocal : ∀ i, (((A.comap (Research74Sigma.sigmaHom H i)).deleteEdges (Es i)).coe).IsBipartite := by
    intro i
    rw [show Es i = ∅ from rfl, Subgraph.deleteEdges_empty_eq]
    apply hsmall i
    · exact Research74Sigma.fiber_verts_finite H A hfin i
    · exact (Research74Sigma.fiber_verts_ncard_le H A hfin i).trans hcard
  have hglue := Research74Sigma.bipartite_of_fiber_bipartizations H A Es hlocal
  have hempty : Research74Sigma.liftedDeletions Es = ∅ := by
    ext e
    simp [Research74Sigma.liftedDeletions, Es]
  rw [hempty, Subgraph.deleteEdges_empty_eq] at hglue
  exact hglue

/-- If the tuple length exceeds `4*r`, every finite subgraph of the union
    with at most `r` vertices is bipartite. -/
theorem shiftUnion_small_bipartite {k r : ℕ} (hkr : 4*r < k+1)
    (A : (shiftUnion k).Subgraph) (hfin : A.verts.Finite)
    (hcard : A.verts.ncard ≤ r) : A.coe.IsBipartite := by
  apply sigma_small_bipartite (component k) r _ A hfin hcard
  intro i B _ hB
  exact small_bipartite hkr B hB

/-- Every vertex on a walk in a disjoint union lies in the starting fiber. -/
lemma sigma_walk_index {V : ℕ → Type*} (H : ∀ i, SimpleGraph (V i))
    {x y : Σ i, V i} (w : (Research74Sigma.sigmaGraph H).Walk x y) :
    ∀ z ∈ w.support, z.1 = x.1 := by
  induction w with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst z
    rfl
  | @cons x y z hxy w ih =>
    intro v hv
    simp only [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · rfl
    · exact (ih v hv).trans (Research74Sigma.sigmaGraph_fst_eq_of_adj H hxy).symm

/-- A closed walk in a disjoint union can be represented, with the same
    length, by a closed walk in its starting component. -/
theorem sigma_closed_walk_lift {V : ℕ → Type*} (H : ∀ i, SimpleGraph (V i))
    (i : ℕ) (a : V i) (w : (Research74Sigma.sigmaGraph H).Walk ⟨i,a⟩ ⟨i,a⟩) :
    ∃ b : V i, ∃ p : (H i).Walk b b, p.length = w.length := by
  classical
  let S : Set (Σ j, V j) := Set.range (Sigma.mk i)
  have hw : ∀ z ∈ w.support, z ∈ S := by
    intro z hz
    have hzi : z.1 = i := sigma_walk_index H w z hz
    rcases z with ⟨j, b⟩
    dsimp only at hzi
    subst j
    exact ⟨b, rfl⟩
  let h : ((Research74Sigma.sigmaGraph H).induce S) →g H i :=
    { toFun := fun x => Classical.choose x.2
      map_rel' := by
        intro x y hxy
        have hx : Sigma.mk i (Classical.choose x.2) = x.1 := Classical.choose_spec x.2
        have hy : Sigma.mk i (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
        apply (Research74Sigma.sigmaGraph_adj_mk H i _ _).mp
        rw [hx, hy]
        exact hxy }
  let p := (w.induce S hw).map h
  have hlen' : (w.induce S hw).length = w.length := by
    have heq := congrArg Walk.length (Walk.map_induce w hw)
    rw [Walk.length_map] at heq
    change (w.induce S hw).length = w.length at heq
    exact heq
  have hlen : p.length = w.length := by
    calc
      _ = (w.induce S hw).length := Walk.length_map h (w.induce S hw)
      _ = w.length := hlen'
  exact ⟨h ⟨⟨i,a⟩, hw _ w.start_mem_support⟩, p, hlen⟩

/-- The odd-walk lower bound passes unchanged from the finite shifts to the
    countable union. -/
theorem shiftUnion_odd_walk_long (k : ℕ) (v : Σ c, componentVertices k c)
    (w : (shiftUnion k).Walk v v) (ho : Odd w.length) : k+1 ≤ 2*w.length := by
  rcases v with ⟨c, a⟩
  obtain ⟨b, p, hp⟩ := sigma_closed_walk_lift (component k) c a w
  have ho' : Odd p.length := hp.symm ▸ ho
  have hlong : k+1 ≤ 2*p.length := odd_walk_long b p ho'
  change k+1 ≤ 2 * (show (Research74Sigma.sigmaGraph (component k)).Walk ⟨c,a⟩ ⟨c,a⟩ from w).length
  rw [← hp]
  exact hlong

/-- Every size through `r` has distance zero in the shift union. -/
theorem shiftUnion_max_zero {k r : ℕ} (hkr : 4*r < k+1) (n : ℕ) (hn : n ≤ r) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite (shiftUnion k) n = 0 := by
  apply (Independent74.max_zero_iff_all_bipartite (shiftUnion k) n).mpr
  intro A hfin hcard
  apply shiftUnion_small_bipartite hkr A hfin
  omega

/-- Reindex the union by `ℕ`.  This records both its actual sigma-union
    structure and the quantitative odd-walk and small-subgraph properties. -/
theorem shift_union_on_nat (k : ℕ) :
    ∃ G : SimpleGraph ℕ,
      Nonempty (G ≃g shiftUnion k) ∧ G.chromaticNumber = ⊤ ∧
      (∀ v : ℕ, ∀ w : G.Walk v v, Odd w.length → k+1 ≤ 2*w.length) ∧
      (∀ r, 4*r < k+1 → ∀ A : G.Subgraph,
        A.verts.Finite → A.verts.ncard ≤ r → A.coe.IsBipartite) ∧
      (∀ r, 4*r < k+1 → ∀ n, n ≤ r →
        Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0) := by
  classical
  let : Infinite (Σ c, componentVertices k c) :=
    Independent74.vertices_infinite_of_chromatic_top (shiftUnion_chromatic_top k)
  let e : ℕ ≃ (Σ c, componentVertices k c) := Classical.choice inferInstance
  let G : SimpleGraph ℕ := (shiftUnion k).comap e
  let iso : G ≃g shiftUnion k := SimpleGraph.Iso.comap e (shiftUnion k)
  have hzero : ∀ r, 4*r < k+1 → ∀ n, n ≤ r →
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0 := by
    intro r hkr n hn
    apply Nat.eq_zero_of_le_zero
    apply Independent74.embedding_preserves_max iso.toEmbedding n 0
    rw [shiftUnion_max_zero hkr n hn]
  refine ⟨G, ⟨iso⟩, (chromaticNumber_congr iso).trans (shiftUnion_chromatic_top k),
    ?_, ?_, hzero⟩
  · intro v w ho
    have hm : (w.map iso.toHom).length = w.length := Walk.length_map iso.toHom w
    have ho' : Odd (w.map iso.toHom).length := hm.symm ▸ ho
    have hl := shiftUnion_odd_walk_long k (iso v) (w.map iso.toHom) ho'
    rw [hm] at hl
    exact hl
  · intro r hkr A hfin hcard
    exact (Independent74.max_zero_iff_all_bipartite G A.verts.ncard).mp
      (hzero r hkr A.verts.ncard hcard) A hfin rfl

/-- The complete-graph profile, reset to zero on an arbitrary initial
    segment.  It is an upper bound for the witness below, not an asserted
    exact profile of that witness. -/
def sharpStartup (r n : ℕ) : ℕ :=
  if n ≤ r then 0 else (n-1)^2 / 4

lemma sharpStartup_eq_zero {r n : ℕ} (hn : n ≤ r) : sharpStartup r n = 0 := by
  simp [sharpStartup, hn]

lemma sharpStartup_eq_profile {r n : ℕ} (hn : r < n) :
    sharpStartup r n = (n-1)^2 / 4 := by
  simp [sharpStartup, Nat.not_le_of_gt hn]

lemma sharpStartup_le_of_eventual {r : ℕ} {f : ℕ → ℕ}
    (hf : ∀ n, r < n → (n-1)^2 / 4 ≤ f n) (n : ℕ) :
    sharpStartup r n ≤ f n := by
  by_cases hn : n ≤ r
  · simp [sharpStartup, hn]
  · rw [sharpStartup_eq_profile (by omega : r < n)]
    exact hf n (by omega)

/-- Eventual domination of the sharp profile automatically implies the
    divergence assumed by the original problem.  It does not require `f` to
    be monotone. -/
lemma eventual_profile_tendsto (r : ℕ) (f : ℕ → ℕ)
    (hf : ∀ n, r < n → (n-1)^2 / 4 ≤ f n) :
    Filter.Tendsto f Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp Complete74.profile_tendsto B
  refine ⟨max N (r+1), ?_⟩
  intro n hn
  have hNn : N ≤ n := (le_max_left N (r+1)).trans hn
  have hrn : r < n := by
    have h := (le_max_right N (r+1)).trans hn
    omega
  exact (hN n hNn).trans (hf n hrn)

lemma sharpStartup_tendsto (r : ℕ) :
    Filter.Tendsto (sharpStartup r) Filter.atTop Filter.atTop := by
  apply eventual_profile_tendsto r
  intro n hn
  rw [sharpStartup_eq_profile hn]

/-- Even after any fixed initial segment, the divergent identity function
    does not dominate the profile.  Thus the partial result does not cover
    all budgets from the original problem. -/
lemma identity_not_eventual_profile (r : ℕ) :
    ¬ ∀ n : ℕ, r < n → (n-1)^2 / 4 ≤ n := by
  intro h
  let n := 4*r + 8
  have hr : r < n := by dsimp [n]; omega
  have hb := h n hr
  have hb' : (n-1)^2 < (n+1)*4 := by omega
  have heq : n-1 = 4*r+7 := by dsimp [n]
  rw [heq] at hb'
  dsimp [n] at hb'
  nlinarith

theorem divergent_without_eventual_profile (r : ℕ) :
    ∃ f : ℕ → ℕ, Filter.Tendsto f Filter.atTop Filter.atTop ∧
      ¬ ∀ n, r < n → (n-1)^2 / 4 ≤ f n :=
  ⟨id, Filter.tendsto_id, identity_not_eventual_profile r⟩

/-- A single graph, independent of the budget function, works for every
    budget with startup `r`.  It is isomorphic to a disjoint union of finite
    shift graphs with the indicated common tuple length.  The lower bound is
    on *all odd closed walks*, hence in particular on odd cycles. -/
theorem universal_startup_on_nat (r q : ℕ) :
    ∃ G : SimpleGraph ℕ,
      Nonempty (G ≃g shiftUnion (4*r + 2*q)) ∧
      G.chromaticNumber = ⊤ ∧
      (∀ v : ℕ, ∀ w : G.Walk v v, Odd w.length → q ≤ w.length) ∧
      (∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ r → A.coe.IsBipartite) ∧
      (∀ n, n ≤ r → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ sharpStartup r n) := by
  obtain ⟨G, hiso, hχ, hodd, hsmall, hzero⟩ := shift_union_on_nat (4*r + 2*q)
  have hkr : 4*r < (4*r + 2*q)+1 := by omega
  refine ⟨G, hiso, hχ, ?_, hsmall r hkr, hzero r hkr, ?_⟩
  · intro v w ho
    have hl := hodd v w ho
    omega
  · intro n
    by_cases hn : n ≤ r
    · rw [sharpStartup_eq_zero hn, hzero r hkr n hn]
    · rw [sharpStartup_eq_profile (by omega : r < n)]
      exact Complete74.max_subgraph_le_profile G n

/-- An extended-cardinality bound is precisely the genuine assertion that a
    subgraph has at most `r` vertices, without the infinite-`ncard` caveat. -/
lemma small_bipartite_of_encard {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (hsmall : ∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ r → A.coe.IsBipartite)
    (A : G.Subgraph) (hcard : A.verts.encard ≤ (r : ℕ∞)) : A.coe.IsBipartite := by
  obtain ⟨hfin, hncard⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp hcard
  exact hsmall A hfin hncard

/-- Infinite chromaticity with a prescribed zero startup, an arbitrary odd
    girth lower bound, and the stated possibly nonmonotone budget.  The last
    conjunct spells out the actual finite edge-deletion witnesses. -/
theorem infinite_chromatic_startup_on_nat (r q : ℕ) (f : ℕ → ℕ)
    (hf : ∀ n, r < n → (n-1)^2 / 4 ≤ f n) :
    ∃ G : SimpleGraph ℕ,
      G.chromaticNumber = ⊤ ∧
      (∀ v : ℕ, ∀ w : G.Walk v v, Odd w.length → q ≤ w.length) ∧
      (∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ r → A.coe.IsBipartite) ∧
      (∀ A : G.Subgraph, A.verts.encard ≤ (r : ℕ∞) → A.coe.IsBipartite) ∧
      (∀ n, n ≤ r → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ A : G.Subgraph, A.verts.Finite →
        ∃ E : Set (Sym2 ℕ), E.Finite ∧ E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard) := by
  obtain ⟨G, _, hχ, hodd, hsmall, hzero, hprofile⟩ := universal_startup_on_nat r q
  have hbound : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n :=
    fun n => (hprofile n).trans (sharpStartup_le_of_eventual hf n)
  refine ⟨G, hχ, hodd, hsmall, small_bipartite_of_encard hsmall, hzero, hbound, ?_⟩
  intro A hfin
  exact (Independent74.max_bound_iff G A.verts.ncard (f A.verts.ncard)).mp
    (hbound A.verts.ncard) A rfl hfin

universe u

/-- The result in every vertex universe.  No monotonicity, divergence, or
    lower bound at sizes `n ≤ r` is assumed of `f`.  Odd girth at least `q`
    follows from the stronger statement about all odd closed walks. -/
theorem infinite_chromatic_startup (r q : ℕ) (f : ℕ → ℕ)
    (hf : ∀ n, r < n → (n-1)^2 / 4 ≤ f n) :
    ∃ (V : Type u) (G : SimpleGraph V),
      G.chromaticNumber = ⊤ ∧
      (∀ v : V, ∀ w : G.Walk v v, Odd w.length → q ≤ w.length) ∧
      (∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ r → A.coe.IsBipartite) ∧
      (∀ A : G.Subgraph, A.verts.encard ≤ (r : ℕ∞) → A.coe.IsBipartite) ∧
      (∀ n, n ≤ r → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n) ∧
      (∀ A : G.Subgraph, A.verts.Finite →
        ∃ E : Set (Sym2 V), E.Finite ∧ E ⊆ A.edgeSet ∧
          (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f A.verts.ncard) := by
  obtain ⟨H, hχ, hodd, _, _, hzero, hbound, _⟩ := infinite_chromatic_startup_on_nat r q f hf
  let e : ULift.{u} ℕ ≃ ℕ :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun x => by cases x; rfl
      right_inv := fun _ => rfl }
  let G : SimpleGraph (ULift.{u} ℕ) := H.comap e
  let iso : G ≃g H := SimpleGraph.Iso.comap e H
  have hzeroG : ∀ n, n ≤ r →
      Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0 := by
    intro n hn
    apply Nat.eq_zero_of_le_zero
    apply Independent74.embedding_preserves_max iso.toEmbedding n 0
    rw [hzero n hn]
  have hsmallG : ∀ A : G.Subgraph, A.verts.Finite →
      A.verts.ncard ≤ r → A.coe.IsBipartite := by
    intro A hfin hcard
    exact (Independent74.max_zero_iff_all_bipartite G A.verts.ncard).mp
      (hzeroG A.verts.ncard hcard) A hfin rfl
  have hboundG : ∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n := by
    intro n
    exact Independent74.embedding_preserves_max iso.toEmbedding n (f n) (hbound n)
  refine ⟨ULift.{u} ℕ, G, (chromaticNumber_congr iso).trans hχ, ?_,
    hsmallG, small_bipartite_of_encard hsmallG, hzeroG, hboundG, ?_⟩
  · intro v w ho
    have hm : (w.map iso.toHom).length = w.length := Walk.length_map iso.toHom w
    have ho' : Odd (w.map iso.toHom).length := hm.symm ▸ ho
    have hl := hodd (iso v) (w.map iso.toHom) ho'
    rw [hm] at hl
    exact hl
  · intro A hfin
    exact (Independent74.max_bound_iff G A.verts.ncard (f A.verts.ncard)).mp
      (hboundG A.verts.ncard) A rfl hfin

/-- Concrete nonvacuity: the budget can be *exactly* zero through `r` and
    exactly the complete-graph profile after `r`. -/
theorem infinite_chromatic_sharp_startup (r q : ℕ) :
    ∃ (V : Type u) (G : SimpleGraph V),
      G.chromaticNumber = ⊤ ∧
      (∀ v : V, ∀ w : G.Walk v v, Odd w.length → q ≤ w.length) ∧
      (∀ A : G.Subgraph, A.verts.encard ≤ (r : ℕ∞) → A.coe.IsBipartite) ∧
      (∀ n, n ≤ r → Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n = 0) ∧
      (∀ n, Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ sharpStartup r n) := by
  have hf : ∀ n, r < n → (n-1)^2 / 4 ≤ sharpStartup r n := by
    intro n hn
    rw [sharpStartup_eq_profile hn]
  obtain ⟨V, G, hχ, hodd, _, hsmall, hzero, hbudget, _⟩ :=
    infinite_chromatic_startup r q (sharpStartup r) hf
  exact ⟨V, G, hχ, hodd, hsmall, hzero, hbudget⟩

end Research74InfiniteChromaticStartup

/- Audit every declaration introduced by this module.  In particular this
   rejects `sorryAx` even through a transitive dependency on `Spec`. -/
open Lean Elab Command in
run_cmd do
  let ns : Name := `Research74InfiniteChromaticStartup
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    if ns.isPrefixOf name then names.push name else names
  if declarations.isEmpty then
    throwError "No declarations found in namespace {ns}"
  for name in declarations do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Declaration {name} depends on disallowed axiom {axiomName}"
  logInfo m!"Axiom audit passed for {declarations.size} declarations; permitted: propext, Classical.choice, Quot.sound."

#print axioms Research74InfiniteChromaticStartup.colorable_size_le_tower
#print axioms Research74InfiniteChromaticStartup.component_not_colorable
#print axioms Research74InfiniteChromaticStartup.shiftUnion_chromatic_top
#print axioms Research74InfiniteChromaticStartup.sigma_small_bipartite
#print axioms Research74InfiniteChromaticStartup.sigma_closed_walk_lift
#print axioms Research74InfiniteChromaticStartup.shiftUnion_odd_walk_long
#print axioms Research74InfiniteChromaticStartup.shift_union_on_nat
#print axioms Research74InfiniteChromaticStartup.divergent_without_eventual_profile
#print axioms Research74InfiniteChromaticStartup.universal_startup_on_nat
#print axioms Research74InfiniteChromaticStartup.infinite_chromatic_startup_on_nat
#print axioms Research74InfiniteChromaticStartup.infinite_chromatic_startup
#print axioms Research74InfiniteChromaticStartup.infinite_chromatic_sharp_startup

