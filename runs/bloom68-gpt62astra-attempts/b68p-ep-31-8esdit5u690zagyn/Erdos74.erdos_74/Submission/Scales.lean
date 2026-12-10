import Submission.Certificate
import Submission.Cover
import Submission.LayerColor

/-! # Concentrating the exceptions at each length scale

At scale `i`, a bounded local budget produces at most `i` edges that hit all
short odd closed walks. We grow neighborhoods of their endpoints so that each
successive layer avoids the exceptions from the preceding scale, but still lies
in a union of balls controlled at that scale.
-/

namespace E74

open SimpleGraph

variable {V : Type*}

/-- A bound on the number of endpoints accumulated through stage `i`. -/
private def cap (i : ℕ) : ℕ := (i + 1) * (i * 2)

/-- The `i` term ensures that these walk-length cutoffs are cofinal. -/
private def cutoff (i : ℕ) : ℕ := i + coverBound (cap (i + 1)) (i + 1)

/-- Number of vertices that suffice to test the budget at stage `i`. -/
def testSize (i : ℕ) : ℕ := certSize i (cutoff i)

private def endpoints [DecidableEq V] (T : Finset (Sym2 V)) : Finset V :=
  T.biUnion Sym2.toFinset

private def centers [DecidableEq V] (T : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V :=
  (Finset.range (i + 1)).biUnion (fun j ↦ endpoints (T j))

private lemma centers_card [DecidableEq V] (T : ℕ → Finset (Sym2 V))
    (hT : ∀ i, (T i).card ≤ i) (i : ℕ) : (centers T i).card ≤ cap i := by
  calc
    (centers T i).card ≤ (Finset.range (i + 1)).card * (i * 2) := by
      apply Finset.card_biUnion_le_card_mul
      intro j hj
      have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc
        (endpoints (T j)).card ≤ (T j).card * 2 := by
          apply Finset.card_biUnion_le_card_mul
          intro e _
          rw [Sym2.card_toFinset]
          split <;> decide
        _ ≤ i * 2 := Nat.mul_le_mul_right _ ((hT j).trans hji)
    _ = cap i := by rw [Finset.card_range, cap]

private lemma centers_mono [DecidableEq V] (T : ℕ → Finset (Sym2 V)) : Monotone (centers T) :=
  fun _ _ h ↦ Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.succ_le_succ h))

private lemma endpoint_mem [DecidableEq V] (T : ℕ → Finset (Sym2 V)) (i : ℕ)
    {a : V} {e : Sym2 V} (he : e ∈ T i) (ha : a ∈ e) : a ∈ centers T i :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self _),
    Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr ha⟩⟩

private lemma near_mono (G : SimpleGraph V) {S S' : Finset V} {r r' : ℕ}
    (hS : S ⊆ S') (hr : r ≤ r') : near G S r ⊆ near G S' r' := by
  rintro v ⟨s, hs, p, hp⟩
  exact ⟨s, hS hs, p, hp.trans hr⟩

/-- The union of balls does not shrink on deleting edges whose endpoints are
centers: after a deleted step, restart the walk at its new endpoint. -/
private lemma near_delete (G : SimpleGraph V) (S : Finset V) (T : Finset (Sym2 V))
    (hS : ∀ a b : V, s(a, b) ∈ T → b ∈ S) (r : ℕ) :
    near G S r ⊆ near (G.deleteEdges T) S r := by
  have liftWalk {u v : V} (p : G.Walk u v) : u ∈ S → v ∈ near (G.deleteEdges T) S p.length := by
    induction p using Walk.concatRec with
    | Hnil => intro hu; exact ⟨_, hu, .nil, le_rfl⟩
    | @Hconcat u v w p hvw ih =>
      intro hu
      by_cases h : s(v, w) ∈ T
      · exact ⟨w, hS v w h, .nil, Nat.zero_le _⟩
      · obtain ⟨s, hs, q, hq⟩ := ih hu
        refine ⟨s, hs, q.concat (deleteEdges_adj.mpr ⟨hvw, h⟩), ?_⟩
        simpa only [Walk.length_concat] using Nat.succ_le_succ hq
  rintro v ⟨s, hs, p, hp⟩
  exact near_mono _ (Finset.Subset.refl S) hp (liftWalk p hs)

/-- If every bounded vertex test at stage `i` can be bipartized with `i`
deletions, at every stage, then the whole graph is four-colorable. -/
theorem four_color_of_tests (G : SimpleGraph V)
    (h : ∀ i (U : Finset V), U.card ≤ testSize i → localBudget G U i) : G.Colorable 4 := by
  classical
  choose T hcard heven using fun i ↦ extractShort G i (cutoff i) (h i)
  let H (i : ℕ) := G.deleteEdges (T i)
  let S := centers T
  let X (i : ℕ) := near G (S i) i
  have hSm : Monotone S := centers_mono T
  have hXm : Monotone X := fun i j hij ↦ near_mono G (hSm hij) hij
  have h0 : S 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (centers_card T hcard 0))
  have hempty : X 0 = ∅ := by simp [X, near, h0]
  have step (i : ℕ) {a b : V} (ha : a ∈ X i) (hab : G.Adj a b) : b ∈ X (i + 1) := by
    obtain ⟨s, hs, p, hp⟩ := ha
    exact ⟨s, hSm (Nat.le_succ _) hs, p.concat hab, by simpa using Nat.succ_le_succ hp⟩
  have endX (i : ℕ) {a b : V} (he : s(a, b) ∈ T i) : a ∈ X i :=
    ⟨a, endpoint_mem T i he (Sym2.mem_mk_left a b), .nil, Nat.zero_le _⟩
  apply colorLayers G X hempty hXm step
  · intro i
    -- `X (i+1)` is covered even if the walks to its centers may not use `T i`.
    have hcover : X (i + 1) ⊆ near (H i) (S (i + 1)) (i + 1) :=
      near_delete G _ (T i) (fun a b he ↦
        hSm (Nat.le_succ i) (endpoint_mem T i he (Sym2.mem_mk_right a b))) _
    have he : shortEven (H i) (coverBound (cap (i + 1)) (i + 1)) :=
      fun a p hp ↦ heven i a p (hp.trans (Nat.le_add_left _ _))
    have hc := coverBound_spec (H i) (S (i + 1)) _ _ (centers_card T hcard _) he
    -- Within the new layer every original edge is still an edge in `H i`.
    let φ : (G.induce (X (i + 1) \ X i)) →g (H i).induce (near (H i) (S (i + 1)) (i + 1)) :=
      ⟨fun v ↦ ⟨v.val, hcover v.property.1⟩, fun {a b} hab ↦
        deleteEdges_adj.mpr ⟨hab, fun hdel ↦ a.property.2 (endX i hdel)⟩⟩
    exact hc.of_hom φ
  · -- A closed walk on the outside avoids every `T i`; take `i` to be its length.
    apply two_colorable_iff_forall_loop_even.mpr
    intro x p
    let i := p.length
    let φ : (G.induce (⋃ j, X j)ᶜ) →g H i :=
      ⟨fun v ↦ v.val, fun {a b} hab ↦ deleteEdges_adj.mpr ⟨hab,
        fun hdel ↦ a.property (Set.mem_iUnion.mpr ⟨i, endX i hdel⟩)⟩⟩
    have hlen : (p.map φ).length ≤ cutoff i := by
      rw [Walk.length_map]; exact Nat.le_add_right ..
    simpa only [Walk.length_map] using heven i _ (p.map φ) hlen

/-- An unbounded budget can stay below `i` throughout the finite test size
specified at stage `i`. No monotonicity of the test sizes is required. -/
theorem slow_budget (N : ℕ → ℕ) : ∃ f : ℕ → ℕ,
    Filter.Tendsto f Filter.atTop Filter.atTop ∧ ∀ i n, n ≤ N i → f n ≤ i := by
  let B (i : ℕ) := max i (N i)
  have hex (n : ℕ) : ∃ i, n ≤ B i := ⟨n, le_max_left ..⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, Filter.tendsto_atTop_atTop.mpr ?_, fun i n hn ↦
    Nat.find_min' (hex n) (hn.trans (le_max_right ..))⟩
  intro k
  refine ⟨(Finset.range k).sup B + 1, ?_⟩
  intro n hn
  by_contra! h
  have hsmall : B (f n) ≤ (Finset.range k).sup B := Finset.le_sup (Finset.mem_range.mpr h)
  have hlarge : n ≤ B (f n) := Nat.find_spec (hex n)
  omega

end E74
