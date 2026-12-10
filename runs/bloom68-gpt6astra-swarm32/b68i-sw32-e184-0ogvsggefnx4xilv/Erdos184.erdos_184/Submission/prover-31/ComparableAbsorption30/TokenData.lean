import Submission.ComparableAbsorption30.Candidates
import Submission.TokenGraphStep.Basic

/-!
# Comparable-edge tokens with immutable physical ownership

A token type packages only properties of its own original path.  Consequently
these properties hold for arbitrary intermediate creation histories supplied by
the generic engine.  In particular source membership, bank ownership and prior
resource avoidance are not additional unmaintained run invariants.
-/

set_option linter.style.openClassical false
open scoped Classical
open Finset SimpleGraph

namespace ComparableAbsorption30

variable {V : Type*}

/-- A length-three original path, whose middle edge is in `F` and whose two
outer edges come from the banks of its two internal vertices. -/
structure Token (G F : SimpleGraph V) (N : V → Finset V) (prior : Finset (Sym2 V)) where
  path : Fin (3 + 1) → V
  injective : Function.Injective path
  adjacent : ∀ i : Fin 3, G.Adj (path i.castSucc) (path i.succ)
  middle_adj : F.Adj (path 1) (path 2)
  left_mem : path 0 ∈ N (path 1)
  right_mem : path 3 ∈ N (path 2)
  prior_disjoint : Disjoint (pathEdges path) prior

namespace Token

variable {G F : SimpleGraph V} {N : V → Finset V} {prior : Finset (Sym2 V)}

/-- The shared graph-facing engine is polymorphic in this valid-token subtype. -/
def data (G F : SimpleGraph V) (N : V → Finset V) (prior : Finset (Sym2 V)) :
    TokenPath.PathData G (Token G F N prior) 3 where
  path := Token.path
  injective := Token.injective
  adjacent := Token.adjacent

/-- The source is an actual unordered original middle edge, not an endpoint key. -/
def source (t : Token G F N prior) : Sym2 V := middleKey t.path

@[simp] theorem data_path (t : Token G F N prior) : (data G F N prior).path t = t.path := rfl

@[simp] theorem data_key (t : Token G F N prior) :
    (data G F N prior).key t = s(t.path 0, t.path 3) := rfl

@[simp] theorem data_resources (t : Token G F N prior) :
    (data G F N prior).resources t = pathEdges t.path := by
  classical
  ext e
  simp only [TokenPath.PathData.mem_resources, mem_pathEdges]
  rfl

@[simp] theorem data_labels (t : Token G F N prior) :
    (data G F N prior).labels t = {t.path 1, t.path 2} := by
  classical
  ext v
  simp [TokenPath.PathData.labels, TokenPath.PathData.interiorIndex,
    data, Fin.exists_fin_succ, eq_comm]

@[simp] theorem data_labels_eq_internals (t : Token G F N prior) :
    (data G F N prior).labels t = pathInternalVertices t.path := by
  rw [data_labels, path_eq_length3Path t.path, length3Path_internalVertices]
  rfl

open Classical in
@[simp] theorem source_mem_edgeFinset [Fintype V] (t : Token G F N prior) :
    t.source ∈ F.edgeFinset := F.mem_edgeFinset.mpr t.middle_adj

/-- Every token's two internal vertices are incident with source edges; no bank
supply or terminal support condition is needed at isolated original vertices. -/
theorem internal_degrees_pos [Fintype V] [DecidableRel F.Adj] (t : Token G F N prior) :
    0 < F.degree (t.path 1) ∧ 0 < F.degree (t.path 2) :=
  ⟨t.middle_adj.degree_pos_left, t.middle_adj.degree_pos_right⟩

open Classical in
theorem history_label_budget [Fintype V]
    (created : Finset (Token G F N prior))
    (hinj : Set.InjOn source (created : Set (Token G F N prior))) (v : V) :
    (created.filter (fun t => v ∈ (data G F N prior).labels t)).card ≤ F.degree v := by
  simpa only [data_labels_eq_internals] using
    path_history_label_budget F created Token.path (fun t _ => t.middle_adj) hinj v

open Classical in
theorem history_bank_budget [Fintype V]
    (created : Finset (Token G F N prior))
    (howned : Pairwise (fun u v => Disjoint (neighborBank u (N u))
      (neighborBank v (N v))))
    (hF : ∀ v, Disjoint F.edgeFinset (neighborBank v (N v)))
    (hinj : Set.InjOn source (created : Set (Token G F N prior))) (v : V) :
    ((prior ∪ created.biUnion (data G F N prior).resources) ∩
      neighborBank v (N v)).card ≤
      (prior ∩ neighborBank v (N v)).card + F.degree v := by
  have h := path_history_bank_budget F N created Token.path prior howned hF
      (fun t _ => t.middle_adj) (fun t _ => t.left_mem) (fun t _ => t.right_mem) hinj v
  rw [show (data G F N prior).resources = (fun t => pathEdges t.path) from
    funext data_resources]
  exact h

open Classical in
/-- The terminal subset may overlap every original vertex role. -/
theorem endpoints_mem [Fintype V] (terminals : Finset V)
    (hterm : ∀ v, 0 < F.degree v → N v ⊆ terminals) (t : Token G F N prior) :
    t.path 0 ∈ terminals ∧ t.path 3 ∈ terminals :=
  ⟨hterm _ t.middle_adj.degree_pos_left t.left_mem,
    hterm _ t.middle_adj.degree_pos_right t.right_mem⟩

open Classical in
/-- Fresh candidate lists from a valid state, with a graph-degree source budget.
This does not yet invoke the occupied-rectangle geometry theorem. -/
theorem exists_fresh_candidates [Fintype V]
    (hFG : F ≤ G)
    (howned : Pairwise (fun u v => Disjoint (neighborBank u (N u))
      (neighborBank v (N v))))
    (hF : ∀ v, Disjoint F.edgeFinset (neighborBank v (N v)))
    (hN : ∀ u a, a ∈ N u → G.Adj u a)
    (hprior : Disjoint F.edgeFinset prior)
    (state : TokenStore.State (Token G F N prior))
    (hinj : Set.InjOn source (state.created : Set (Token G F N prior)))
    {u v : V} (huv : F.Adj u v)
    (hnew : s(u, v) ∉ state.created.image source) (r : ℕ)
    (hu : r + ((prior ∩ neighborBank u (N u)).card + F.degree u) + 2 ≤ (N u).card)
    (hv : r + ((prior ∩ neighborBank v (N v)).card + F.degree v) + 2 ≤ (N v).card) :
    ∃ A B : Finset V, A.card = r ∧ B.card = r ∧
      TokenGraphStep.FreshCandidates (data G F N prior) source state s(u, v) A B := by
  classical
  obtain ⟨A, B, hAu, hBv, hAc, hBc, hAa, hBa, hAf, hBf, hAi, hBi⟩ :=
    exists_candidate_lists G F N state.created Token.path prior r howned hF hN
      (fun t _ => t.middle_adj) (fun t _ => t.left_mem) (fun t _ => t.right_mem)
      hinj hu hv
  refine ⟨A, B, hAc, hBc, ?_⟩
  intro a ha b hb hab
  obtain ⟨hp, hadj, hfresh⟩ := candidate_path_is_fresh G F hFG N state.created Token.path prior
    howned hF hprior (fun t _ => t.middle_adj) (fun t _ => t.left_mem)
    (fun t _ => t.right_mem) huv hnew hAa hBa hAf hBf hAi hBi ha hb hab
  let t : Token G F N prior :=
    { path := length3Path a u v b
      injective := hp
      adjacent := hadj
      middle_adj := huv
      left_mem := hAu ha
      right_mem := hBv hb
      prior_disjoint := hfresh.mono_right Finset.subset_union_left }
  refine ⟨t, rfl, rfl, ?_⟩
  intro old hold
  rw [data_resources, data_resources]
  apply hfresh.mono_right
  intro e he
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨old, hold, he⟩)

end Token
end ComparableAbsorption30
