import Submission.ShortCycles
import Submission.Balls
import Submission.Layers

/-! # A local edge-deletion bound forcing four-colorability

For the slowly growing function constructed here, each stage `i` admits a global
set of at most `i` edges hitting all odd closed walks up to the required length.
Accumulate the endpoints of these edges, and consider their radius-`i` regions.
The ball lemma applies to the next region after deleting the current exceptional
edges. Those edges do not touch the current layer, so the layer is bipartite.
-/

open SimpleGraph Filter

namespace Erdos74
variable {V : Type*}

private theorem exists_slowly_diverging (N : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ N i → f n ≤ i := by
  classical
  have hex (n : ℕ) : ∃ i, n ≤ i + N i := ⟨n, Nat.le_add_right _ _⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro b
    refine ⟨(Finset.range b).sup (fun i => i + N i) + 1, ?_⟩
    intro n hn
    by_contra! hh
    have hmem : f n ∈ Finset.range b := Finset.mem_range.mpr hh
    have hs := Finset.le_sup (f := fun i => i + N i) hmem
    have hle : n ≤ f n + N (f n) := Nat.find_spec (hex n)
    omega
  · intro i n hn
    exact Nat.find_min' (hex n) (le_trans hn (Nat.le_add_left _ _))

/-- Collect all endpoints through stage `i`; their total number is quadratic in `i`. -/
private theorem exists_centers (E : ℕ → Finset (Sym2 V)) (hE : ∀ i, (E i).card ≤ i) :
    ∃ S : ℕ → Finset V, S 0 = ∅ ∧ (∀ i, S i ⊆ S (i+1)) ∧
      (∀ i {x y : V}, s(x, y) ∈ E i → x ∈ S i) ∧ ∀ i, (S i).card ≤ 2 * (i + 1)^2 := by
  classical
  let C (i : ℕ) := (E i).biUnion Sym2.toFinset
  let S (i : ℕ) := (Finset.range (i+1)).biUnion C
  have h0 : E 0 = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (hE 0))
  have hC (i : ℕ) : (C i).card ≤ 2 * i := by
    refine (Finset.card_biUnion_le_card_mul (E i) Sym2.toFinset 2 ?_).trans ?_
    · intro e _
      rw [Sym2.card_toFinset]
      split <;> decide
    · rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (hE i)
  refine ⟨S, by simp [S,C,h0], ?_, ?_, ?_⟩
  · intro i
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.le_succ _))
  · intro i x y hxy
    exact Finset.mem_biUnion.mpr ⟨i, by simp, Finset.mem_biUnion.mpr
      ⟨s(x,y), hxy, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩⟩
  · intro i
    have h := Finset.card_biUnion_le_card_mul (Finset.range (i + 1)) C (2*i) (by
      intro j hj
      exact (hC j).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    exact h.trans (by rw [Finset.card_range]; nlinarith)

private def region (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Set V :=
  {x | ∃ a ∈ S, ∃ p : G.Walk a x, p.length ≤ r}

private lemma center_mem_region (G : SimpleGraph V) {S : Finset V} {a : V} (ha : a ∈ S) (r : ℕ) :
    a ∈ region G S r := ⟨a, ha, .nil, Nat.zero_le r⟩

private lemma region_cut_aux (G : SimpleGraph V) (T : Finset V) (E : Finset (Sym2 V))
    (hend : ∀ {x y : V}, s(x, y) ∈ E → x ∈ T) {x a : V} (p : G.Walk x a) (ha : a ∈ T) :
    ∃ b ∈ T, ∃ q : (G.deleteEdges E).Walk x b, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, ha, .nil, le_rfl⟩
  | @cons x y a h p ih =>
    by_cases he : s(x, y) ∈ E
    · exact ⟨x, hend he, .nil, Nat.zero_le _⟩
    · obtain ⟨b, hb, q, hq⟩ := ih ha
      have h' : (G.deleteEdges E).Adj x y := deleteEdges_adj.mpr ⟨h, he⟩
      exact ⟨b, hb, .cons h' q, Nat.succ_le_succ hq⟩

/-- A walk from a center to `x` may cross deleted edges. Keep only the part
after its last deleted edge: it still starts at a center. -/
private lemma region_cut (G : SimpleGraph V) (T : Finset V) (r : ℕ) (E : Finset (Sym2 V))
    (hend : ∀ {x y : V}, s(x, y) ∈ E → x ∈ T) :
    region G T r ⊆ region (G.deleteEdges E) T r := by
  rintro x ⟨a, ha, p, hp⟩
  obtain ⟨b, hb, q, hq⟩ := region_cut_aux G T E hend p.reverse ha
  exact ⟨b, hb, q.reverse, by simpa using hq.trans (by simpa using hp)⟩

/-- The cubic length threshold needed at stage `i`. -/
private def protect (i : ℕ) := (2*(i+1)+1) * (4*(i+2)^2+1)

private lemma colorable_protected (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (hE : ∀ i, (E i).card ≤ i)
    (hwalk : ∀ i (x : V) (p : (G.deleteEdges (E i)).Walk x x), p.length ≤ protect i → Even p.length) :
    G.Colorable 4 := by
  obtain ⟨S,h0,hst,hend,hnum⟩ := exists_centers E hE
  let U (i : ℕ) := region G (S i) i
  apply layerColorable G U
  · ext x
    simp [U,h0,region]
  · rintro i x y ⟨a, ha, p, hp⟩ hxy
    refine ⟨a, hst i ha, p.concat hxy, ?_⟩
    simpa using Nat.add_le_add_right hp 1
  · intro i
    obtain ⟨c, hc⟩ := color_union_balls_linear (G.deleteEdges (E i)) (S (i+1)) (i+1) (by
      intro x p hp
      apply hwalk i x p (le_trans hp ?_)
      unfold protect
      apply Nat.mul_le_mul_left
      have : (S (i+1)).card ≤ 2*(i+2)^2 := hnum (i+1)
      omega)
    have hcut := region_cut G (S (i+1)) (i+1) (E i) (fun h ↦ hst i (hend i h))
    refine ⟨⟨fun v ↦ c v.val, fun {x y} hxy ↦ ?_⟩⟩
    apply hc (hcut x.prop.1) (hcut y.prop.1)
    apply deleteEdges_adj.mpr
    refine ⟨hxy, fun he ↦ x.prop.2 ?_⟩
    exact center_mem_region G (hend i he) i
  · apply outsideColorable G U E protect (fun i _ _ he ↦ center_mem_region G (hend i he) _)
    · intro m
      exact ⟨m, by unfold protect; nlinarith [Nat.zero_le ((m+2)^2)]⟩
    · exact hwalk

/-- Some divergent local deletion budget forces a four-coloring. -/
theorem exists_budget_forcing_four_color :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ {V : Type*} (G : SimpleGraph V),
      (∀ X : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f X.card ∧
        ((G.deleteEdges E).induce (X : Set V)).IsBipartite) → G.Colorable 4 := by
  obtain ⟨f, hf, hbound⟩ := exists_slowly_diverging (fun i ↦ (protect i + 1)^(i+1))
  refine ⟨f, hf, ?_⟩
  intro V G hloc
  have hex (i : ℕ) := bounded_short_walks G (protect i) i (by
    intro X hx
    obtain ⟨E, he, hb⟩ := hloc X
    exact ⟨E, he.trans (hbound i X.card hx), hb⟩)
  choose E hE hwalk using hex
  exact colorable_protected G E hE hwalk

end Erdos74
