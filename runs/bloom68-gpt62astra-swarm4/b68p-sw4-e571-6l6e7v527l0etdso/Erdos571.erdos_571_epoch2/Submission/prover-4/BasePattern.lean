import Submission.AnchoredDefs

/-!
# The exponent-zero base for the anchored construction

The rooted path has a root at one end and has two nonroots and two edges.
Its `t`-th clean power is the star with `t` arms of length two.
-/

open SimpleGraph Finset

namespace Erdos571.Anchor

/-- `inl ()` is the root; `inr false` is the center, and `inr true` is the other end. -/
def base : Lower.Pattern Unit Bool Bool where
  left _ := .inr false
  right
    | false => .inl ()
    | true => .inr true
  simple := by rintro (_|_) <;> decide
  distinct := by rintro (_|_) (_|_) <;> decide
  rooted _ := Or.inl ⟨false, rfl⟩

/-- Both the nonroot index type and the edge index type of `base` are `Bool`. -/
theorem base_card : Fintype.card Bool = 2 := Fintype.card_bool

/-- The center is colored `false`, the two ends `true`. Every vertex in each clean power
can reach the shared root. -/
def base_good : Good base where
  side := Sum.elim (fun _ => true) id
  color_edge := by rintro (_|_) <;> decide
  both b := ⟨b, rfl⟩
  connected t _ := by
    have h (v : Lower.Pattern.V Unit Bool (Fin t)) :
        (base.power t).Reachable (.inl ()) v := by
      rcases v with ⟨⟩ | ⟨i, b⟩
      · exact .rfl
      · have hc := (base.power_adj t i false).symm.reachable
        cases b
        · exact hc
        · exact hc.trans (base.power_adj t i true).reachable
    exact fun u v => (h u).symm.trans (h v)

/-- Choose `t` high-degree neighbors of `z` as centers. After excluding `z` and
all the centers, each still has at least `t` candidates for a leaf. -/
private theorem contained_at {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (z : V)
    (h : t ≤ ((G.neighborFinset z).filter (fun v => 2*t+1 ≤ G.degree v)).card) :
    base.power t ⊑ G := by
  classical
  obtain ⟨c, hc⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin t)
    ((Fintype.card_fin t).le.trans h)
  have center (i : Fin t) : G.Adj z (c i) ∧ 2*t+1 ≤ G.degree (c i) := by
    have e := Finset.mem_filter.mp (hc ⟨i, rfl⟩)
    exact ⟨(G.mem_neighborFinset z _).mp e.1, e.2⟩
  let S := insert z (univ.map c)
  have hS : S.card ≤ t + 1 := by simpa [S] using card_insert_le z (univ.map c)
  let L (i : Fin t) := G.neighborFinset (c i) \ S
  have hL (i : Fin t) : t ≤ (L i).card := by
    have hstrip := card_le_card_sdiff_add_card (s := G.neighborFinset (c i)) (t := S)
    rw [G.card_neighborFinset_eq_degree] at hstrip
    have hd := (center i).2
    dsimp [L]
    omega
  have hall (s : Finset (Fin t)) : s.card ≤ (s.biUnion L).card := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · exact (by simpa using card_le_univ s : s.card ≤ t) |>.trans <|
        (hL i).trans (card_le_card (subset_biUnion_of_mem L hi))
  obtain ⟨l, linj, hl⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp hall
  have leaf (i : Fin t) : G.Adj (c i) (l i) ∧ l i ∉ S := by
    have e := mem_sdiff.mp (hl i)
    exact ⟨(G.mem_neighborFinset _ _).mp e.1, e.2⟩
  have lz (i : Fin t) : l i ≠ z := fun eq => (leaf i).2 (eq ▸ mem_insert_self ..)
  have lc (i j : Fin t) : l i ≠ c j := by
    intro eq
    apply (leaf i).2
    rw [eq]
    exact mem_insert_of_mem <| mem_map.mpr ⟨j, mem_univ _, rfl⟩
  let f : Lower.Pattern.V Unit Bool (Fin t) → V
    | .inl _ => z
    | .inr (i, false) => c i
    | .inr (i, true) => l i
  have hf : Function.Injective f := by
    rintro (⟨⟩ | ⟨i, b⟩) (⟨⟩ | ⟨j, d⟩) e
    · rfl
    · cases d
      · exact ((center j).1.ne e).elim
      · exact (lz j e.symm).elim
    · cases b
      · exact ((center i).1.ne e.symm).elim
      · exact (lz i e).elim
    · cases b <;> cases d
      · simpa using c.injective e
      · exact (lc j i e.symm).elim
      · exact (lc i j e).elim
      · simpa using linj e
  refine isContained_iff_exists_le_comap.mpr ⟨⟨f, hf⟩, (G.comap f).fromEdgeSet_le.mpr ?_⟩
  rintro _ ⟨⟨⟨i, b⟩, rfl⟩, _⟩
  cases b
  · exact (center i).1.symm
  · exact (leaf i).1

/-- In a free graph, no vertex can have `t` high-degree neighbors. Double counting the
incidences with high-degree vertices bounds their total degree; the remaining degrees
are bounded individually. -/
private theorem edges_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (hfree : (base.power t).Free G) :
    G.edgeFinset.card ≤ 2*t * Fintype.card V := by
  classical
  let H := (univ : Finset V).filter (fun v => 2*t+1 ≤ G.degree v)
  have above (z : V) : (H.bipartiteAbove G.Adj z).card ≤ 2*t := by
    have heq : H.bipartiteAbove G.Adj z =
        (G.neighborFinset z).filter (fun v => 2*t+1 ≤ G.degree v) := by
      ext v
      simp [H, and_comm]
    rw [heq]
    have h := mt (contained_at G t z) hfree
    omega
  have below (w : V) : univ.bipartiteBelow G.Adj w = G.neighborFinset w := by
    ext v
    simp only [mem_bipartiteBelow, mem_univ, true_and, mem_neighborFinset]
    exact G.adj_comm v w
  have high : ∑ w ∈ H, G.degree w ≤ Fintype.card V * (2*t) := calc
    _ = ∑ w ∈ H, (univ.bipartiteBelow G.Adj w).card := by simp [below]
    _ = ∑ z, (H.bipartiteAbove G.Adj z).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj).symm
    _ ≤ ∑ _z : V, 2*t := sum_le_sum fun z _ => above z
    _ = _ := by simp
  have low : ∑ w ∈ Hᶜ, G.degree w ≤ Fintype.card V * (2*t) := calc
    _ ≤ ∑ _w ∈ Hᶜ, 2*t := sum_le_sum fun w hw => by simpa [H] using hw
    _ = Hᶜ.card * (2*t) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ Hᶜ)
  have h := Nat.add_le_add high low
  rw [sum_add_sum_compl, G.sum_degrees_eq_twice_card_edges] at h
  rw [mul_comm]
  omega

/-- A uniform finite bound; in fact the natural-number statement holds also for `t = 0`. -/
theorem base_extremal_le (t n : ℕ) : extremalNumber n (base.power t) ≤ 2*t*n := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  exact fun G _ hfree => edges_le G t hfree

/-- The constant in this linear bound may depend on the positive power, but not on `n`. -/
theorem base_upper (t : ℕ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n (base.power t) : ℝ) ≤ C * (n : ℝ) := by
  refine ⟨2 * (t : ℝ), by positivity, fun n => ?_⟩
  exact_mod_cast base_extremal_le t n

/-- Form of `base_upper` used by the anchored recursion at `x = 0`. -/
theorem base_upper_zero (t : ℕ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalNumber n (base.power t) : ℝ) ≤ C * (n : ℝ) ^ (1 + (0 : ℝ)) := by
  simpa using base_upper t ht

end Erdos571.Anchor
