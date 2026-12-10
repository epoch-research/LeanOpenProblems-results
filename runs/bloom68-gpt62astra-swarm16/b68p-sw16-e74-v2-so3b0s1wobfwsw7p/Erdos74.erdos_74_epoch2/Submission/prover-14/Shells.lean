import Submission.Cover
import Submission.P15Fault
import Submission.Layers
import Submission.P9ShellColor

/-! # Global short-obstruction transversals imply a four-coloring

At scale `i`, removing at most `i` edges makes every vertex set of size `shellL i`
or less bipartite. Grow a radius-`i` neighborhood around all endpoints discovered
through the `i`th scale. The new shell at step `i+1` has the same edges before and
after the `i`th edge deletion. After deletion it is covered by short walks to the
centers up through step `i+1`, so its small-set test implies a global bipartition.
-/

namespace E74
open SimpleGraph
variable {V : Type*}

/-- The size of the local two-colorability test at scale `i`. -/
def shellL (i : ℕ) : ℕ := i + coverBound (i + 1) (2 * (i + 2)^2)

private theorem shellCore
    (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V)) (T : ℕ → Finset V)
    (hT0 : T 0 = ∅) (hTm : Monotone T)
    (hTn : ∀ i, (T i).card ≤ 2*(i+1)^2)
    (heT : ∀ i, endpoints (E i) ⊆ T i)
    (hs : ∀ i (W : Finset V), W.card ≤ shellL i → ∃ c : V → Bool,
      ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → (G.deleteEdges (↑(E i) : Set _)).Adj x y → c x ≠ c y) : G.Colorable 4 := by
  classical
  let U (i : ℕ) : Set V := {x | ∃ t ∈ T i, ∃ p : G.Walk x t, p.length ≤ i}
  have center {i : ℕ} {x : V} (hx : x ∈ T i) : x ∈ U i :=
    ⟨x, hx, .nil, Nat.zero_le _⟩
  have he (i : ℕ) {x y : V} (h : s(x,y) ∈ E i) : x ∈ T i := heT i (endpoints_left h)
  apply layers_colorable U
  · intro i j hij x hx
    obtain ⟨t, ht, p, hp⟩ := hx
    exact ⟨t, hTm hij ht, p, hp.trans hij⟩
  · intro i x y hx hxy
    obtain ⟨t, ht, p, hp⟩ := hx
    exact ⟨t, hTm (Nat.le_succ i) ht, .cons hxy.symm p, by simpa using hp⟩
  · ext x
    simp [U, hT0]
  · intro i
    let H := G.deleteEdges (↑(E i) : Set _)
    have hc (x : V) (hx : x ∈ U (i+1) \ U i) :
        ∃ t ∈ T (i+1), ∃ p : H.Walk x t, p.length ≤ i+1 := by
      obtain ⟨t, ht, p, hp⟩ := hx.1
      obtain ⟨z, hz, q, hq⟩ := lastFault (E i) (T (i+1)) ht p hp
      refine ⟨z, hz.elim id (fun hz ↦ hTm (Nat.le_succ i) (heT i hz)), q, hq⟩
    obtain ⟨c, hcol⟩ := coverColor H (U (i+1) \ U i) (T (i+1)) (i+1) hc (by
      intro W hW
      have ht := hTn (i+1)
      have hB : coverBound (i+1) (T (i+1)).card ≤ shellL i := by
        unfold coverBound shellL
        apply Nat.le_add_left_of_le
        dsimp [coverBound]
        gcongr
        decide
      obtain ⟨c, hc⟩ := hs i W (hW.trans hB)
      exact ⟨c, fun x hx y hy hxy ↦ hc hx hy hxy⟩)
    refine ⟨c, fun {x y} hx hy hxy ↦ hcol _ hx _ hy <| SimpleGraph.deleteEdges_adj.mpr ⟨hxy, ?_⟩⟩
    exact fun h ↦ hx.2 (center (he i h))
  · intro W
    obtain ⟨c, hc⟩ := hs W.card W (Nat.le_add_right _ _)
    refine ⟨W.card, c, fun {x y} hx hy hux _ hxy ↦ hc hx hy <| SimpleGraph.deleteEdges_adj.mpr ⟨hxy, ?_⟩⟩
    exact fun h ↦ hux (center (he _ h))

/-- The sparse deletions allow the graph to be partitioned into bipartite shells. -/
theorem colorable_of_sparse_scales (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ W : Finset V, W.card ≤ shellL i → ∃ c : V → Bool,
        ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → (G.deleteEdges (E : Set _)).Adj x y → c x ≠ c y) :
    G.Colorable 4 := by
  classical
  choose E hn hs using h
  let B (i : ℕ) := endpoints (E i)
  have hb (i : ℕ) : (B i).card ≤ 2*i := (card_endpoints_le _).trans (Nat.mul_le_mul_left _ (hn i))
  have h0 : B 0 = ∅ := Finset.card_eq_zero.mp <| by simpa using hb 0
  have hT0 : prefixCenters B 0 = ∅ := by
    ext x
    simp [mem_prefixCenters_iff, h0]
  apply shellCore G E (prefixCenters B) hT0 (prefixCenters_mono B) (prefixCenters_card B hb)
  · exact fun i ↦ subset_prefixCenters B le_rfl
  · exact hs

end E74
