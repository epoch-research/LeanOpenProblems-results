import Submission.Balls
import Submission.Layers
import Submission.Certificate

/-!
# An obstruction to arbitrarily slow local edge deletion budgets

At stage `i` we can delete at most `i` edges to destroy the short odd closed walks.
Take a growing neighborhood of the endpoints of all the deletions up to that stage.
These neighborhoods grow at least one graph step at a time. A new layer is covered
by a controlled number of balls even after the preceding stage's deletion, so it
is bipartite. The remaining vertices cannot support an odd closed walk either.
-/

namespace Erdos74Aux

open SimpleGraph Filter

variable {V : Type*}

/-- On a walk from a center, restart at the endpoint whenever an edge is deleted. -/
private theorem near_delete_walk {G : SimpleGraph V} {S : Finset V} {D : Finset (Sym2 V)}
    (hit : ∀ ⦃x y⦄, s(x, y) ∈ D → y ∈ S) {a b : V} (p : G.Walk a b) :
    a ∈ S → Near (G.deleteEdges (D : Set (Sym2 V))) S p.length b := by
  classical
  induction p using Walk.concatRec with
  | Hnil =>
    intro ha
    exact ⟨_, ha, .nil, le_rfl⟩
  | @Hconcat u v w q hvw ih =>
    intro hu
    by_cases hd : s(v, w) ∈ D
    · exact ⟨w, hit hd, .nil, Nat.zero_le _⟩
    · obtain ⟨c, hc, p, hp⟩ := ih hu
      refine ⟨c, hc, p.concat (deleteEdges_adj.mpr ⟨hvw, hd⟩), ?_⟩
      simpa only [Walk.length_concat] using Nat.succ_le_succ hp

private theorem near_delete {G : SimpleGraph V} {S : Finset V} {D : Finset (Sym2 V)}
    (hit : ∀ ⦃x y⦄, s(x, y) ∈ D → y ∈ S) {r : ℕ} {b : V} (h : Near G S r b) :
    Near (G.deleteEdges (D : Set (Sym2 V))) S r b := by
  obtain ⟨a, ha, p, hp⟩ := h
  obtain ⟨c, hc, q, hq⟩ := near_delete_walk hit p ha
  exact ⟨c, hc, q, hq.trans hp⟩

private def centerBound (i : ℕ) := (i + 1) * (2 * i)

/-- The cutoff covers the next stage's ball test, and also grows unboundedly. -/
private def stageLength (i : ℕ) := ballLimit (centerBound (i + 1)) (i + 1) + i

private theorem color_of_transversals (G : SimpleGraph V) (D : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (D i).card ≤ i)
    (hshort : ∀ i, ShortEven (G.deleteEdges (D i : Set (Sym2 V))) (stageLength i)) :
    G.Colorable 4 := by
  classical
  let E (i : ℕ) : Finset V := (D i).biUnion Sym2.toFinset
  let S (i : ℕ) : Finset V := (Finset.range (i + 1)).biUnion E
  have hE (i : ℕ) : (E i).card ≤ (D i).card * 2 := by
    apply Finset.card_biUnion_le_card_mul
    intro e _
    rw [Sym2.card_toFinset]
    split <;> decide
  have hS (i : ℕ) : (S i).card ≤ centerBound i := calc
    _ ≤ (Finset.range (i + 1)).card * (2 * i) := by
      apply Finset.card_biUnion_le_card_mul
      intro j hj
      have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (hE j).trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 2 ((hcard j).trans hj'))
    _ = _ := by simp [centerBound]
  have hend (i : ℕ) {e : Sym2 V} (he : e ∈ D i) {v : V} (hv : v ∈ e) : v ∈ S i :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i),
      Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩⟩
  have hSS (i : ℕ) : S i ⊆ S (i + 1) := by
    intro v hv
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hvj⟩
  let X (i : ℕ) := Near G (S i) i
  have hroot (i : ℕ) {v : V} (hv : v ∈ S i) : X i v := ⟨v, hv, .nil, Nat.zero_le _⟩
  apply color_layers G X
  · have h0 : S 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hS 0))
    rintro _ ⟨z, hz, _⟩
    simp [h0] at hz
  · rintro i _ ⟨z, hz, p, hp⟩
    exact ⟨z, hSS i hz, p, Nat.le_succ_of_le hp⟩
  · rintro i _ _ ⟨z, hz, p, hp⟩ hxy
    exact ⟨z, hSS i hz, p.concat hxy, by simpa only [Walk.length_concat] using Nat.succ_le_succ hp⟩
  · intro i
    -- All endpoints of `D i` were already roots at stage `i`.
    have cover {v : V} (hv : X (i + 1) v) :
        Near (G.deleteEdges (D i : Set (Sym2 V))) (S (i + 1)) (i + 1) v :=
      near_delete (fun {_ _} he => hSS i (hend i he (Sym2.mem_mk_right _ _))) hv
    obtain ⟨c, hc⟩ := color_near (G.deleteEdges (D i : Set (Sym2 V))) (S (i + 1))
      (centerBound (i + 1)) (i + 1) (hS _) (fun v p hp => hshort i v p (hp.trans (Nat.le_add_right _ _)))
    refine ⟨c, ?_⟩
    intro x y hx hy hxy
    exact hc (cover hx.1) (cover hy.1) (deleteEdges_adj.mpr
      ⟨hxy, fun he => hx.2 (hroot i (hend i he (Sym2.mem_mk_left _ _)))⟩)
  · -- A closed walk outside the neighborhoods survives every stage's deletions.
    let U : Set V := {v | ¬ ∃ i, X i v}
    let inc (i : ℕ) : G.induce U →g G.deleteEdges (D i : Set (Sym2 V)) :=
      ⟨Subtype.val, fun {x y} hxy => deleteEdges_adj.mpr ⟨induce_adj.mp hxy,
        fun he => x.property ⟨i, hroot i (hend i he (Sym2.mem_mk_left _ _))⟩⟩⟩
    have hc : (G.induce U).Colorable 2 := by
      apply two_colorable_iff_forall_loop_even.mpr
      intro v p
      let q := p.map (inc p.length)
      have hlen : q.length = p.length := Walk.length_map _ _
      exact hlen ▸ hshort p.length _ q (hlen.le.trans (Nat.le_add_left _ _))
    obtain ⟨c⟩ := hc
    refine ⟨fun v => if hv : v ∈ U then c ⟨v, hv⟩ else 0, ?_⟩
    intro x y hx hy hxy
    simp only [dif_pos (show x ∈ U from hx), dif_pos (show y ∈ U from hy)]
    exact c.valid (induce_adj.mpr hxy)

/-- Diagonalize against any sequence of finite test sizes: the budget tends to
infinity, but it is still at most `i` throughout the `i`th test. -/
private theorem exists_slow (b : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ b i → f n ≤ i := by
  let t (i : ℕ) := max i (b i)
  have hex (n : ℕ) : ∃ i, n ≤ t i := ⟨n, le_max_left _ _⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    refine ⟨(Finset.range k).sup t + 1, ?_⟩
    intro n hn
    apply (Nat.le_find_iff (hex n) k).mpr
    intro m hm h
    have hm' : t m ≤ (Finset.range k).sup t := Finset.le_sup (Finset.mem_range.mpr hm)
    omega
  · intro i n hn
    exact Nat.find_min' (hex n) (hn.trans (le_max_right _ _))

/-- A divergent budget for which all the bounded local tests imply four-colorability. -/
theorem slow_budget.{u} : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ (V : Type u) (G : SimpleGraph V),
      (∀ b k, (∀ n ≤ b, f n ≤ k) → LocalDelete G b k) → G.Colorable 4 := by
  classical
  choose b hb using fun i => certificate.{u} i (stageLength i)
  obtain ⟨f, hf, hfb⟩ := exists_slow b
  refine ⟨f, hf, ?_⟩
  intro V G hlocal
  choose D hcard hshort using fun i => hb i V G (hlocal (b i) i (hfb i))
  exact color_of_transversals G D hcard hshort

end Erdos74Aux
