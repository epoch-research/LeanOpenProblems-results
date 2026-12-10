import FormalConjecturesUtil

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Rectangle counts from hereditary induced-edge bounds

`edgeCount G X Y` counts ordered adjacent pairs, so the two sides may overlap.
Deleting minimum-weight vertices gives a fixed-size sample of at least the original
average. Applying the diagonal bound to the union of the small side and the sample
costs a factor of `8` (`32` if the hypothesis counts unordered induced edges).
The resulting rectangle estimate bounds individual codegree tails and their union
over the neighbors of one vertex. All bounds use real coefficients and thresholds.
-/

namespace Route713.Rect

open Finset

/-- A `k`-element sample with at least the original average weight, without division.
Delete a minimum-weight point until the prescribed size is reached. -/
theorem exists_sample_ge_average {α : Type*} (Y : Finset α) (w : α → ℕ) {k : ℕ}
    (hk : k ≤ Y.card) :
    ∃ Z ⊆ Y, Z.card = k ∧ k * (∑ y ∈ Y, w y) ≤ Y.card * (∑ z ∈ Z, w z) := by
  classical
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases he : k = Y.card
    · exact ⟨Y, Subset.rfl, he.symm, by rw [he]⟩
    have hlt : k < Y.card := lt_of_le_of_ne hk he
    obtain ⟨y, hy, hmin⟩ := Y.exists_min_image w (card_pos.mp (by omega))
    have hcard := card_erase_add_one hy
    obtain ⟨Z, hZ, hkZ, hsum⟩ := ih (Y.erase y) (erase_ssubset hy) (by omega)
    have hZY : Z ⊆ Y := hZ.trans (erase_subset _ _)
    have hlow : k * w y ≤ ∑ z ∈ Z, w z := by
      simpa only [nsmul_eq_mul, Nat.cast_id, hkZ] using
        Z.card_nsmul_le_sum w (w y) (fun z hz => hmin z (hZY hz))
    refine ⟨Z, hZY, hkZ, ?_⟩
    rw [← sum_erase_add Y w hy, mul_add, ← hcard, add_mul, one_mul]
    exact add_le_add hsum hlow

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of ordered adjacent pairs in `X ×ˢ Y`. -/
def edgeCount (X Y : Finset V) : ℕ := (G.interedges X Y).card

theorem edgeCount_comm (X Y : Finset V) : edgeCount G X Y = edgeCount G Y X := by
  have := G.symm
  exact Rel.card_interedges_comm (r := G.Adj) X Y

theorem edgeCount_mono {X X' Y Y' : Finset V} (hX : X ⊆ X') (hY : Y ⊆ Y') :
    edgeCount G X Y ≤ edgeCount G X' Y' := card_le_card (G.interedges_mono hX hY)

/-- Count the rectangle one column at a time. -/
theorem edgeCount_eq_sum (X Y : Finset V) :
    edgeCount G X Y = ∑ y ∈ Y, (X.filter fun x => G.Adj x y).card := by
  simp only [edgeCount, SimpleGraph.interedges_def, card_filter, sum_product_right]

/-- Sample columns without replacement, counting each incidence of the rectangle. -/
theorem exists_edge_sample (X Y : Finset V) {k : ℕ} (hk : k ≤ Y.card) :
    ∃ Z ⊆ Y, Z.card = k ∧ k * edgeCount G X Y ≤ Y.card * edgeCount G X Z := by
  simpa only [edgeCount_eq_sum] using
    exists_sample_ge_average Y (fun y => (X.filter fun x => G.Adj x y).card) hk

/-- The uniform rectangle estimate with coefficient `K`, symmetric in the two sides. -/
def RectBound (K : ℝ) : Prop := ∀ X Y : Finset V,
  (edgeCount G X Y : ℝ) ^ 2 ≤
    K * (max (X.card : ℝ) Y.card) ^ 2 * min (X.card : ℝ) Y.card

private theorem rectangle_of_le {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ W : Finset V, (edgeCount G W W : ℝ) ^ 2 ≤ C * (W.card : ℝ) ^ 3)
    (X Y : Finset V) (hXY : X.card ≤ Y.card) :
    (edgeCount G X Y : ℝ) ^ 2 ≤ 8 * C * (Y.card : ℝ) ^ 2 * X.card := by
  classical
  obtain rfl | hX := X.eq_empty_or_nonempty
  · simp [edgeCount]
  have hx : 0 < (X.card : ℝ) := by exact_mod_cast hX.card_pos
  obtain ⟨Z, _, hZ, hs⟩ := exists_edge_sample G X Y hXY
  have hs' : (X.card : ℝ) * edgeCount G X Y ≤ (Y.card : ℝ) * edgeCount G X Z := by
    exact_mod_cast hs
  have he : edgeCount G X Z ≤ edgeCount G (X ∪ Z) (X ∪ Z) :=
    edgeCount_mono G subset_union_left subset_union_right
  have hu : ((X ∪ Z).card : ℝ) ≤ 2 * X.card := by
    exact_mod_cast (card_union_le X Z).trans_eq (by rw [hZ, two_mul])
  have hsmall : (edgeCount G X Z : ℝ) ^ 2 ≤ 8 * C * (X.card : ℝ) ^ 3 := calc
    _ ≤ (edgeCount G (X ∪ Z) (X ∪ Z) : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left he 2
    _ ≤ C * ((X ∪ Z).card : ℝ) ^ 3 := hdiag _
    _ ≤ C * (2 * (X.card : ℝ)) ^ 3 := by gcongr
    _ = _ := by ring
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hx)).mp
  calc
    (X.card : ℝ) ^ 2 * (edgeCount G X Y : ℝ) ^ 2 = ((X.card : ℝ) * edgeCount G X Y) ^ 2 :=
      (mul_pow ..).symm
    _ ≤ ((Y.card : ℝ) * edgeCount G X Z) ^ 2 := by gcongr
    _ = (Y.card : ℝ) ^ 2 * (edgeCount G X Z : ℝ) ^ 2 := mul_pow ..
    _ ≤ (Y.card : ℝ) ^ 2 * (8 * C * (X.card : ℝ) ^ 3) := by gcongr
    _ = _ := by ring

/-- A hereditary bound for ordered pairs on squares implies the rectangle bound with
coefficient `8 * C`. No disjointness or nonemptiness hypothesis is needed. -/
theorem rectangle_of_diagonal {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ W : Finset V, (edgeCount G W W : ℝ) ^ 2 ≤ C * (W.card : ℝ) ^ 3) :
    RectBound G (8 * C) := by
  intro X Y
  rcases le_total X.card Y.card with h | h
  · have hr : (X.card : ℝ) ≤ Y.card := by exact_mod_cast h
    simpa only [max_eq_right hr, min_eq_left hr] using rectangle_of_le G hC hdiag X Y h
  · have hr : (Y.card : ℝ) ≤ X.card := by exact_mod_cast h
    rw [max_eq_left hr, min_eq_right hr, edgeCount_comm G X Y]
    exact rectangle_of_le G hC hdiag Y X h

/-- On a square the ordered count is twice the usual number of *unordered* edges
of the induced graph. -/
theorem edgeCount_self_eq_twice_induced (W : Finset V) :
    edgeCount G W W = 2 * (G.induce (W : Set V)).edgeFinset.card := by
  rw [SimpleGraph.two_mul_card_edgeFinset]
  symm
  refine card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    exact G.mk_mem_interedges_iff.mpr ⟨p.1.property, p.2.property, (mem_filter.mp hp).2⟩
  · intro p _ q _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy, ha⟩ := G.mk_mem_interedges_iff.mp hp
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩

/-- An ordered rectangle is bounded by twice the unordered edge count on its union. -/
theorem edgeCount_le_twice_induced_union [DecidableEq V] (X Y : Finset V) :
    edgeCount G X Y ≤ 2 * (G.induce ((X ∪ Y : Finset V) : Set V)).edgeFinset.card := by
  rw [← edgeCount_self_eq_twice_induced G (X ∪ Y)]
  exact edgeCount_mono G subset_union_left subset_union_right

/-- The hereditary ordinary induced-edge hypothesis gives coefficient `32 * C`
for ordered rectangles, even when their sides overlap. -/
theorem rectangle_of_induced {C : ℝ} (hC : 0 ≤ C)
    (hind : ∀ W : Finset V, ((G.induce (W : Set V)).edgeFinset.card : ℝ) ^ 2 ≤
      C * (W.card : ℝ) ^ 3) : RectBound G (32 * C) := by
  rw [show 32 * C = 8 * (4 * C) by ring]
  apply rectangle_of_diagonal G (by positivity)
  intro W
  rw [edgeCount_self_eq_twice_induced, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  calc
    _ ≤ (2 : ℝ) ^ 2 * (C * (W.card : ℝ) ^ 3) := by gcongr; exact hind W
    _ = _ := by ring

section Tails

variable [Fintype V] [DecidableEq V]

/-- Number of common neighbors; the diagonal `i = z` is allowed. -/
def codegree (i z : V) : ℕ := (G.neighborFinset i ∩ G.neighborFinset z).card

theorem codegree_comm (i z : V) : codegree G i z = codegree G z i := by
  simp only [codegree, inter_comm]

/-- Each edge from `N(i)` to `z` has as first endpoint a common neighbor of `i,z`. -/
theorem edgeCount_neighbors (i : V) (Z : Finset V) :
    edgeCount G (G.neighborFinset i) Z = ∑ z ∈ Z, codegree G i z := by
  rw [edgeCount_eq_sum]
  refine sum_congr rfl fun z _ => congrArg Finset.card ?_
  ext x
  simp [SimpleGraph.adj_comm]

/-- If the tail is on the large side of the rectangle and nonempty, cancellation of
`b²` contradicts the threshold. On the small side we only need to cancel `b`. -/
private theorem tail_arith {a b K T : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K) (hT : K * a < T ^ 2)
    (hsq : (b * T) ^ 2 ≤ K * (max a b) ^ 2 * min a b) : b * T ^ 2 ≤ K * a ^ 2 := by
  obtain rfl | hb := hb.eq_or_lt
  · simp [mul_nonneg hK (sq_nonneg a)]
  rcases le_total b a with hba | hab
  · rw [max_eq_left hba, min_eq_right hba] at hsq
    apply (mul_le_mul_iff_left₀ hb).mp
    calc
      b * T ^ 2 * b = (b * T) ^ 2 := by ring
      _ ≤ _ := hsq
  · rw [max_eq_right hab, min_eq_left hab] at hsq
    have hbad : T ^ 2 ≤ K * a := by
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hb)).mp
      calc
        b ^ 2 * T ^ 2 = (b * T) ^ 2 := (mul_pow ..).symm
        _ ≤ K * b ^ 2 * a := hsq
        _ = _ := by ring
    exact (hT.not_ge hbad).elim

/-- Tail estimate for any collection `Z` whose codegrees with `i` are at least `T`.
Only the degree bound at `i` is used. -/
theorem card_mul_sq_le_of_codegree {K Δ T : ℝ} (hrect : RectBound G K) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hlarge : K * Δ < T ^ 2) (i : V) (hi : (G.degree i : ℝ) ≤ Δ)
    (Z : Finset V) (hZ : ∀ z ∈ Z, T ≤ (codegree G i z : ℝ)) :
    (Z.card : ℝ) * T ^ 2 ≤ K * Δ ^ 2 := by
  have hn : ((G.neighborFinset i).card : ℝ) ≤ Δ := hi
  have hE : (Z.card : ℝ) * T ≤ edgeCount G (G.neighborFinset i) Z := calc
    _ ≤ ∑ z ∈ Z, (codegree G i z : ℝ) := by
      simpa only [nsmul_eq_mul] using Z.card_nsmul_le_sum (fun z => (codegree G i z : ℝ)) T hZ
    _ = _ := by rw [edgeCount_neighbors, Nat.cast_sum]
  have hs := (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hT) hE 2).trans
    (hrect (G.neighborFinset i) Z)
  have hlocal := tail_arith (Nat.cast_nonneg _) hK
    ((mul_le_mul_of_nonneg_left hn hK).trans_lt hlarge) hs
  exact hlocal.trans (by gcongr)

/-- Vertices with strictly more than `T` common neighbors with `i`. -/
noncomputable def codegreeTail (i : V) (T : ℝ) : Finset V :=
  univ.filter fun z => T < (codegree G i z : ℝ)

@[simp] theorem mem_codegreeTail {i z : V} {T : ℝ} :
    z ∈ codegreeTail G i T ↔ T < (codegree G i z : ℝ) := by simp [codegreeTail]

/-- `|Z| T² ≤ K Δ²` for `Z = {z | codegree(i,z) > T}` whenever `T² > K Δ`. -/
theorem codegree_tail_bound {K Δ T : ℝ} (hrect : RectBound G K) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hlarge : K * Δ < T ^ 2) (i : V) (hi : (G.degree i : ℝ) ≤ Δ) :
    ((codegreeTail G i T).card : ℝ) * T ^ 2 ≤ K * Δ ^ 2 :=
  card_mul_sq_le_of_codegree G hrect hK hT hlarge i hi _ fun _ hz =>
    ((mem_codegreeTail G).mp hz).le

/-- Neighbors of `h`, together with all vertices having large codegree with one of them. -/
noncomputable def exceptional (h : V) (T : ℝ) : Finset V :=
  G.neighborFinset h ∪ (G.neighborFinset h).biUnion (fun i => codegreeTail G i T)

@[simp] theorem mem_exceptional {h z : V} {T : ℝ} :
    z ∈ exceptional G h T ↔ G.Adj h z ∨ ∃ i ∈ G.neighborFinset h, T < (codegree G z i : ℝ) := by
  simp only [exceptional, mem_union, mem_biUnion, mem_codegreeTail, SimpleGraph.mem_neighborFinset,
    codegree_comm G z]

/-- Union bound at a fixed `h`. Overlaps between the tails, or with `N(h)`, need not
be removed in the estimate. -/
theorem exceptional_card_le {K Δ T : ℝ} (hrect : RectBound G K) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hlarge : K * Δ < T ^ 2) (hdeg : ∀ i, (G.degree i : ℝ) ≤ Δ) (h : V) :
    ((exceptional G h T).card : ℝ) ≤ Δ + K * Δ ^ 3 / T ^ 2 := by
  let N := G.neighborFinset h
  have hn : (N.card : ℝ) ≤ Δ := hdeg h
  have hΔ : 0 ≤ Δ := (Nat.cast_nonneg _).trans hn
  have hpos : 0 < T ^ 2 := (mul_nonneg hK hΔ).trans_lt hlarge
  have htail (i : V) : ((codegreeTail G i T).card : ℝ) ≤ K * Δ ^ 2 / T ^ 2 :=
    (le_div_iff₀ hpos).mpr (codegree_tail_bound G hrect hK hT hlarge i (hdeg i))
  have hu : (exceptional G h T).card ≤ N.card + ∑ i ∈ N, (codegreeTail G i T).card :=
    (card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le N.card)
  calc
    _ ≤ (N.card : ℝ) + ∑ i ∈ N, ((codegreeTail G i T).card : ℝ) := by exact_mod_cast hu
    _ ≤ Δ + (N.card : ℝ) * (K * Δ ^ 2 / T ^ 2) := by
      apply add_le_add hn
      simpa only [nsmul_eq_mul] using
        N.sum_le_card_nsmul (fun i => ((codegreeTail G i T).card : ℝ)) _ (fun i _ => htail i)
    _ ≤ Δ + Δ * (K * Δ ^ 2 / T ^ 2) := by gcongr
    _ = _ := by ring

end Tails
end Route713.Rect
