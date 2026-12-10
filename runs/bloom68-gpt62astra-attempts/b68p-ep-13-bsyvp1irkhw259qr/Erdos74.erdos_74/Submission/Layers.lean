import Submission.Dominated

/-! # Bipartite layers from edge deletions with no short odd closed walk -/

namespace Erdos74

open SimpleGraph

/-- Length up to which we test closed walks after the `k`th edge deletion. -/
def lengthScale (k : ℕ) : ℕ := 2 * (2 * (k + 2)^2 + 1) * (2 * (k + 1) + 1) + 1

private lemma le_lengthScale (k : ℕ) : k ≤ lengthScale k := by
  calc
    k ≤ 2 * (k + 1) + 1 := by omega
    _ ≤ 2 * (2 * (k + 2)^2 + 1) * (2 * (k + 1) + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ lengthScale k := Nat.le_succ _

variable {V : Type*}

section Centers

variable [DecidableEq V] (F : ℕ → Finset (Sym2 V))

/-- All endpoints of the sets of deleted pairs up to and including stage `i`. -/
private def centers (i : ℕ) : Finset V :=
  (Finset.range (i + 1)).biUnion fun j ↦ (F j).biUnion Sym2.toFinset

private lemma mem_centers {i : ℕ} {v : V} :
    v ∈ centers F i ↔ ∃ j ≤ i, ∃ e ∈ F j, v ∈ e := by
  simp [centers]

private lemma centers_mono : Monotone (centers F) := by
  intro i j hij v hv
  obtain ⟨k, hk, h⟩ := (mem_centers F).mp hv
  exact (mem_centers F).mpr ⟨k, hk.trans hij, h⟩

private lemma card_endpoints (D : Finset (Sym2 V)) :
    (D.biUnion Sym2.toFinset).card ≤ 2 * D.card := by
  calc
    _ ≤ ∑ e ∈ D, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ D, 2 := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [Sym2.card_toFinset]
      split <;> decide
    _ = _ := by simp [Nat.mul_comm]

private lemma card_centers (hcard : ∀ k, (F k).card ≤ k) (i : ℕ) :
    (centers F i).card ≤ 2 * (i + 1)^2 := by
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), ((F j).biUnion Sym2.toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (i + 1), 2 * (i + 1) := by
      refine Finset.sum_le_sum fun j hj ↦ (card_endpoints (F j)).trans ?_
      exact Nat.mul_le_mul_left 2 ((hcard j).trans (Finset.mem_range.mp hj).le)
    _ = _ := by simp [pow_two, Nat.mul_left_comm]

end Centers

/-- Follow a walk to a center, stopping just before its first deleted edge, if any. -/
private lemma trim_walk {G : SimpleGraph V} {D : Set (Sym2 V)} {C : Finset V}
    (hD : ∀ v w : V, s(v, w) ∈ D → v ∈ C) {v c : V} (p : G.Walk v c) :
    c ∈ C → ∃ d ∈ C, ∃ q : (G.deleteEdges D).Walk v d, q.length ≤ p.length := by
  induction p with
  | nil => exact fun hc ↦ ⟨_, hc, .nil, le_rfl⟩
  | @cons v w c hvw p ih =>
    intro hc
    by_cases h : s(v, w) ∈ D
    · exact ⟨v, hD v w h, .nil, Nat.zero_le _⟩
    · obtain ⟨d, hd, q, hq⟩ := ih hc
      exact ⟨d, hd, .cons (deleteEdges_adj.mpr ⟨hvw, h⟩) q, Nat.succ_le_succ hq⟩

/-- Thickening the accumulated endpoints yields bipartite successive layers and a
bipartite complement. The thickness grows by one at each step, so all neighbors
of the current set lie in the next set. -/
theorem exist_layers {V : Type*} (G : SimpleGraph V) (F : ℕ → Finset (Sym2 V))
    (hcard : ∀ k, (F k).card ≤ k)
    (hloops : ∀ (k : ℕ) (v : V) (p : (G.deleteEdges (F k : Set (Sym2 V))).Walk v v),
      p.length ≤ lengthScale k → Even p.length) :
    ∃ U : ℕ → Set V, U 0 = ∅ ∧ (∀ i, U i ⊆ U (i + 1)) ∧
      (∀ (i : ℕ) (v w : V), v ∈ U i → G.Adj v w → w ∈ U (i + 1)) ∧
      (∀ i, (G.induce (U (i + 1) \ U i)).Colorable 2) ∧ (G.induce (⋃ i, U i)ᶜ).Colorable 2 := by
  classical
  let U (i : ℕ) : Set V := {v | ∃ c ∈ centers F i, ∃ p : G.Walk v c, p.length ≤ i}
  have left_center (i : ℕ) (v w : V) (he : s(v, w) ∈ F i) : v ∈ centers F i :=
    (mem_centers F).mpr ⟨i, le_rfl, s(v, w), he, Sym2.mem_mk_left v w⟩
  -- A vertex outside `U i` cannot be incident to any pair in `F i`.
  have survives (i : ℕ) {v w : V} (hv : v ∉ U i) (hvw : G.Adj v w) :
      (G.deleteEdges (F i : Set (Sym2 V))).Adj v w := by
    refine deleteEdges_adj.mpr ⟨hvw, fun he ↦ hv ?_⟩
    exact ⟨v, left_center i v w he, .nil, Nat.zero_le _⟩
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : F 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard 0))
    simp [U, centers, h0]
  · rintro i v ⟨c, hc, p, hp⟩
    exact ⟨c, centers_mono F (Nat.le_succ i) hc, p, hp.trans (Nat.le_succ i)⟩
  · rintro i v w ⟨c, hc, p, hp⟩ hvw
    exact ⟨c, centers_mono F (Nat.le_succ i) hc, .cons hvw.symm p, Nat.succ_le_succ hp⟩
  · intro i
    let S := U (i + 1) \ U i
    apply Colorable.mono_left (G' := (G.deleteEdges (F i : Set (Sym2 V))).induce S)
    · intro a b hab
      exact survives i a.property.2 hab
    · apply dominated_bipartite _ _ (centers F (i + 1)) (i + 1)
      · rintro v ⟨⟨c, hc, p, hp⟩, _⟩
        obtain ⟨d, hd, q, hq⟩ := trim_walk (D := (F i : Set (Sym2 V)))
          (fun a b he ↦ centers_mono F (Nat.le_succ i) (left_center i a b he)) p hc
        exact ⟨d, hd, q, hq.trans hp⟩
      · intro v p hp
        refine hloops i v p (hp.trans ?_)
        unfold lengthScale
        gcongr
        exact card_centers F hcard (i + 1)
  · apply two_colorable_iff_forall_loop_even.mpr
    intro v p
    -- At stage `l = p.length` all edges on this complement walk survive deletion.
    let l := p.length
    let f : G.induce (⋃ i, U i)ᶜ →g G.deleteEdges (F l : Set (Sym2 V)) :=
      ⟨Subtype.val, by
        intro a b hab
        exact survives l (fun ha ↦ a.property (Set.mem_iUnion.mpr ⟨l, ha⟩)) hab⟩
    have h : (p.map f).length ≤ lengthScale l := by
      simpa only [Walk.length_map] using le_lengthScale l
    simpa only [Walk.length_map] using hloops l (f v) (p.map f) h

end Erdos74
