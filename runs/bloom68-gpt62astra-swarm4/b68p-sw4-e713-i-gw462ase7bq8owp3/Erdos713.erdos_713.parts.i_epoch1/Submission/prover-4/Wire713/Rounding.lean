import FormalConjecturesUtil

/-!
# Finite neighborhood-metric clustering and dense-cell rounding

`makeClusters` uses ball bounds only at good centers, but counts balls in the entire
vertex type. `cellVariance_le` and the dense-quotient bounds apply to any disjoint
family, with no requirement that it partition the entire vertex type.

* `Clusters.counts` and `Clusters.counts_div` sandwich the number of centers.
* `cellVariance_le` bounds the sum of `|s||t| p (1-p)` over **ordered** cluster pairs.
* `quotient` is a simple graph with threshold `1 - η`; `lostEdges` is a finset of
  **unordered** host edges. `lostEdges_le` and `quotient_edges_ge` give the loss and
  quotient-edge lower bounds for any disjoint family of bounded diameter.
* `round_from_balls` packages the ball hypotheses and a loss estimate using only
  the input data (including the degree sum outside `good`).
-/

open Finset
open scoped Classical symmDiff

namespace Erdos713.ClusterRounding

noncomputable section

section MetricClusters

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Hamming pseudodistance between the two full adjacency rows. -/
def nDist (G : SimpleGraph V) (x y : V) : ℕ :=
  (G.neighborFinset x ∆ G.neighborFinset y).card

@[simp] theorem nDist_self (G : SimpleGraph V) (x : V) : nDist G x x = 0 := by
  simp [nDist]

theorem nDist_comm (G : SimpleGraph V) (x y : V) : nDist G x y = nDist G y x := by
  rw [nDist, symmDiff_comm, nDist]

theorem nDist_triangle (G : SimpleGraph V) (x y z : V) :
    nDist G x z ≤ nDist G x y + nDist G y z :=
  (card_le_card (symmDiff_triangle (G.neighborFinset x) (G.neighborFinset y) _)).trans
    (card_union_le _ _)

theorem nDist_zero_iff (G : SimpleGraph V) (x y : V) :
    nDist G x y = 0 ↔ G.neighborFinset x = G.neighborFinset y := by simp [nDist]

/-- Optional mathlib pseudometric structure; not a global instance, since the
same `V` may carry many graphs. Its real distance is the cast of `nDist`. -/
@[instance_reducible] def pseudoMetric (G : SimpleGraph V) : PseudoMetricSpace V where
  dist x y := nDist G x y
  dist_self x := by simp
  dist_comm x y := by rw [nDist_comm G x y]
  dist_triangle x y z := by exact_mod_cast nDist_triangle G x y z

/-- Closed ball in the whole finite vertex type; no intersection with the good set. -/
def ball (G : SimpleGraph V) (x : V) (r : ℕ) : Finset V := univ.filter fun y ↦ nDist G x y ≤ r

@[simp] theorem mem_ball {G : SimpleGraph V} {x y : V} {r : ℕ} :
    y ∈ ball G x r ↔ nDist G x y ≤ r := mem_filter_univ _

/-- Union of an indexed finite family. -/
def covered (C : I → Finset V) : Finset V := univ.biUnion C

omit [Fintype V] in
@[simp] theorem mem_covered {C : I → Finset V} {x : V} : x ∈ covered C ↔ ∃ i, x ∈ C i := by
  simp [covered]

/-- Pairwise neighborhood diameter at most `D` within each individual class. -/
def SmallDiam (G : SimpleGraph V) (C : I → Finset V) (D : ℕ) : Prop :=
  ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, nDist G x y ≤ D

omit [Fintype V] in
theorem card_covered {C : I → Finset V} (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) :
    (covered C).card = ∑ i, (C i).card :=
  card_biUnion fun _ _ _ _ hij ↦ hd hij

/-- A cluster is indexed by its center. Its full small ball is reserved for it;
its other members are within the larger ball. The empty index type is allowed. -/
structure Clusters (G : SimpleGraph V) (good : Finset V) (h L U : ℕ) where
  centers : Finset V
  centers_good : centers ⊆ good
  separated : (centers : Set V).Pairwise (fun x y ↦ 2 * h < nDist G x y)
  C : centers → Finset V
  disjoint : Pairwise fun i j ↦ Disjoint (C i) (C j)
  core : ∀ i : centers, ball G i h ⊆ C i
  outer : ∀ i, C i ⊆ ball G i (2 * h)
  covers : good ⊆ covered C
  lower : ∀ i, L ≤ (C i).card
  upper : ∀ i, (C i).card ≤ U

private theorem exists_centers (G : SimpleGraph V) (good : Finset V) (h : ℕ) :
    ∃ S : Finset V, S ⊆ good ∧ (S : Set V).Pairwise (fun x y ↦ 2 * h < nDist G x y) ∧
      ∀ x ∈ good, ∃ i : S, x ∈ ball G i (2 * h) := by
  let A := good.powerset.filter fun (S : Finset V) ↦
    (S : Set V).Pairwise (fun x y ↦ 2 * h < nDist G x y)
  obtain ⟨S, hS, hmax⟩ := A.exists_max_image card ⟨∅, by simp [A]⟩
  obtain ⟨hsub, hsep⟩ := mem_filter.mp hS
  refine ⟨S, mem_powerset.mp hsub, hsep, ?_⟩
  intro x hx
  by_contra hn
  have hfar (y : V) (hy : y ∈ S) : 2 * h < nDist G y x :=
    lt_of_not_ge fun hle ↦ hn ⟨⟨y, hy⟩, mem_ball.mpr hle⟩
  have hnot : x ∉ S := fun hmem ↦ by simpa using hfar x hmem
  have hins : insert x S ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp hsub)), ?_⟩
    rw [coe_insert, Set.pairwise_insert]
    exact ⟨hsep, fun y hy _ ↦ ⟨(nDist_comm G y x) ▸ hfar y hy, hfar y hy⟩⟩
  have := hmax _ hins
  simp [card_insert_of_notMem hnot] at this

/-- Maximize a separated family in `good`, reserve the disjoint full small balls,
then assign just the residual good vertices. No positivity or coverage assumption on
`good`, `L` or the ambient cardinality is necessary. -/
theorem makeClusters (G : SimpleGraph V) (good : Finset V) (h L U : ℕ)
    (lo : ∀ x ∈ good, L ≤ (ball G x h).card)
    (hi : ∀ x ∈ good, (ball G x (2 * h)).card ≤ U) :
    Nonempty (Clusters G good h L U) := by
  obtain ⟨S, hS, hsep, hnear⟩ := exists_centers G good h
  let B (i : S) := ball G i h
  have hB : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    have h₁ := mem_ball.mp hx
    have h₂ := mem_ball.mp hy
    have ht := nDist_triangle G i x j
    rw [nDist_comm G x j] at ht
    have hs := hsep i.prop j.prop (Subtype.coe_ne_coe.mpr hij)
    omega
  let rem := good \ covered B
  have near (x : rem) := hnear x.val (mem_sdiff.mp x.prop).1
  choose owner howner using near
  let C (i : S) := B i ∪ ((rem.attach.filter fun x ↦ owner x = i).image Subtype.val)
  have memC {x : V} {i : S} : x ∈ C i ↔ x ∈ B i ∨ ∃ hx : x ∈ rem, owner ⟨x, hx⟩ = i := by
    simp [C, Subtype.exists]
  have hcore (i : S) : B i ⊆ C i := fun _ hx ↦ memC.mpr (Or.inl hx)
  have houter (i : S) : C i ⊆ ball G i (2 * h) := by
    intro x hx
    rcases memC.mp hx with hb | ⟨hm, hi⟩
    · have := mem_ball.mp hb
      exact mem_ball.mpr (by omega)
    · exact hi ▸ howner ⟨x, hm⟩
  have hnot {i : S} {x : V} (hb : x ∈ B i) (hm : x ∈ rem) : False :=
    (mem_sdiff.mp hm).2 (mem_covered.mpr ⟨i, hb⟩)
  refine ⟨⟨S, hS, hsep, C, ?_, hcore, houter, ?_, ?_, ?_⟩⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    rcases memC.mp hx with hb | ⟨hm, hi⟩ <;> rcases memC.mp hy with hb' | ⟨hm', hj⟩
    · exact disjoint_left.mp (hB hij) hb hb'
    · exact hnot hb hm'
    · exact hnot hb' hm
    · exact hij (hi.symm.trans hj)
  · intro x hx
    by_cases hu : x ∈ covered B
    · obtain ⟨i, hb⟩ := mem_covered.mp hu
      exact mem_covered.mpr ⟨i, hcore i hb⟩
    · have hm : x ∈ rem := mem_sdiff.mpr ⟨hx, hu⟩
      exact mem_covered.mpr ⟨owner ⟨x, hm⟩, memC.mpr (Or.inr ⟨hm, rfl⟩)⟩
  · exact fun i ↦ (lo i (hS i.prop)).trans (card_le_card (hcore i))
  · exact fun i ↦ (card_le_card (houter i)).trans (hi i (hS i.prop))

namespace Clusters

variable {G : SimpleGraph V} {good : Finset V} {h L U : ℕ} (P : Clusters G good h L U)

theorem center_mem (i : P.centers) : (i : V) ∈ P.C i := P.core i (mem_ball.mpr (by simp))

theorem nonempty (i : P.centers) : (P.C i).Nonempty := ⟨i, P.center_mem i⟩

theorem near {x : V} (hx : x ∈ good) : ∃ i : P.centers, nDist G i x ≤ 2 * h := by
  obtain ⟨i, hi⟩ := mem_covered.mp (P.covers hx)
  exact ⟨i, mem_ball.mp (P.outer i hi)⟩

theorem diameter : SmallDiam G P.C (4 * h) := by
  intro i x hx y hy
  have hx' := mem_ball.mp (P.outer i hx)
  have hy' := mem_ball.mp (P.outer i hy)
  have ht := nDist_triangle G x i y
  rw [nDist_comm G x i] at ht
  omega

/-- Division-free bounds, including all empty or zero-parameter cases. -/
theorem counts : P.centers.card * L ≤ Fintype.card V ∧ good.card ≤ P.centers.card * U := by
  have hlo := sum_le_sum (s := (univ : Finset P.centers)) (f := fun _ ↦ L) fun i _ ↦ P.lower i
  have hhi := sum_le_sum (s := (univ : Finset P.centers)) (g := fun _ ↦ U) fun i _ ↦ P.upper i
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, ← card_covered P.disjoint]
    at hlo hhi
  exact ⟨hlo.trans (covered P.C).card_le_univ, (card_le_card P.covers).trans hhi⟩

end Clusters

end MetricClusters

/- Cell counts and two-sample variance -/

section CellVariance

variable {V I : Type*} (G : SimpleGraph V)

/-- Number of *ordered* adjacent pairs in `s ×ˢ t`, including when `s = t`. -/
def edgeCount (s t : Finset V) : ℕ := (G.interedges s t).card

/-- Real-valued version of the standard graph density (zero for empty cells). -/
def density (s t : Finset V) : ℝ := G.edgeDensity s t

theorem density_def (s t : Finset V) :
    density G s t = edgeCount G s t / ((s.card : ℝ) * t.card) := by
  simp [density, G.edgeDensity_def, edgeCount]

theorem density_comm (s t : Finset V) : density G s t = density G t s := by
  simp only [density, G.edgeDensity_comm s t]

theorem density_nonneg (s t : Finset V) : 0 ≤ density G s t := by
  unfold density
  exact_mod_cast G.edgeDensity_nonneg s t

theorem density_le_one (s t : Finset V) : density G s t ≤ 1 := by
  unfold density
  exact_mod_cast G.edgeDensity_le_one s t

theorem mul_density (s t : Finset V) :
    (s.card : ℝ) * t.card * density G s t = edgeCount G s t := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [edgeCount]
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [edgeCount, G.interedges_def]
  rw [density_def]
  field_simp [hs.card_ne_zero, ht.card_ne_zero]

theorem edgeCount_eq_sum (s t : Finset V) : edgeCount G s t =
    ∑ x ∈ s, ∑ y ∈ t, if G.Adj x y then 1 else 0 := by
  rw [edgeCount, G.interedges_def, card_filter, sum_product]

theorem edgeCount_comm (s t : Finset V) : edgeCount G s t = edgeCount G t s := by
  rw [edgeCount_eq_sum, edgeCount_eq_sum, sum_comm]
  simp_rw [G.adj_comm]

/-- The weighted Bernoulli variance of one cell. -/
def cellVariance (s t : Finset V) : ℝ :=
  (s.card : ℝ) * t.card * density G s t * (1 - density G s t)

theorem cellVariance_nonneg (s t : Finset V) : 0 ≤ cellVariance G s t := by
  rw [cellVariance, mul_density]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (density_le_one G s t))

private def entry (x y : V) : ℝ := if G.Adj x y then 1 else 0

private theorem entry_comm (x y : V) : entry G x y = entry G y x := by
  rw [entry, G.adj_comm, entry]

private theorem sum_entry (s t : Finset V) :
    (∑ p ∈ s ×ˢ t, entry G p.1 p.2) = edgeCount G s t := by
  simp [entry, edgeCount, G.interedges_def]

private def change (x x' y : V) : ℝ := |entry G x y - entry G x' y|

private theorem sum_change [Fintype V] (x x' : V) : (∑ y, change G x x' y) = nDist G x x' := by
  let d := G.neighborFinset x ∆ G.neighborFinset x'
  have h (y : V) : change G x x' y = if y ∈ d then 1 else 0 := by
    by_cases h₁ : G.Adj x y <;> by_cases h₂ : G.Adj x' y <;>
      norm_num [change, entry, d, mem_symmDiff, G.mem_neighborFinset, h₁, h₂]
  simp [h, d, nDist]

private def rowNumerator (s t : Finset V) : ℝ :=
  ∑ x ∈ s, ∑ x' ∈ s, ∑ y ∈ t, change G x x' y

private def rowCharge (s t : Finset V) : ℝ := rowNumerator G s t / s.card

/-- Twice the (unnormalized) variance is the sum of the distances of two independent
samples, for a binary-valued function. -/
private theorem binary_gap {T : Type*} (b : Finset T) (f : T → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) :
    (∑ x ∈ b, ∑ y ∈ b, |f x - f y|) = 2 * (∑ x ∈ b, f x) * (b.card - ∑ x ∈ b, f x) := by
  have h (x y : T) : |f x - f y| = f x + f y - (2 * f x) * f y := by
    rcases hf x with hx | hx <;> rcases hf y with hy | hy <;> norm_num [hx, hy]
  simp_rw [h, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  simp only [← mul_sum]
  ring

private theorem sample_row (s t : Finset V) :
    (∑ p ∈ s ×ˢ t, ∑ q ∈ s ×ˢ t, change G p.1 q.1 p.2) = t.card * rowNumerator G s t := by
  simp only [sum_product, sum_const, nsmul_eq_mul, ← mul_sum, rowNumerator]
  congr 1
  exact sum_congr rfl fun _ _ ↦ sum_comm

private theorem sample_col (s t : Finset V) :
    (∑ p ∈ s ×ˢ t, ∑ q ∈ s ×ˢ t, change G p.2 q.2 q.1) = s.card * rowNumerator G t s := by
  simp only [sum_product, sum_const, nsmul_eq_mul, rowNumerator]
  congr 1
  exact sum_congr rfl fun _ _ ↦ sum_comm

/-- Change the row index first, then the column index. Symmetry identifies a
column change with a row change in the transposed cell. -/
private theorem cell_triangle (s t : Finset V) :
    2 * cellVariance G s t ≤ rowCharge G s t + rowCharge G t s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [cellVariance, rowCharge, rowNumerator]
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [cellVariance, rowCharge, rowNumerator]
  let b := s ×ˢ t
  let f (p : V × V) := entry G p.1 p.2
  have ht' (p q : V × V) : |f p - f q| ≤ change G p.1 q.1 p.2 + change G p.2 q.2 q.1 := by
    simp only [change, entry_comm G p.2 q.1, entry_comm G q.2 q.1]
    exact abs_sub_le _ _ _
  have hle : (∑ p ∈ b, ∑ q ∈ b, |f p - f q|) ≤
      (∑ p ∈ b, ∑ q ∈ b, change G p.1 q.1 p.2) + (∑ p ∈ b, ∑ q ∈ b, change G p.2 q.2 q.1) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun p _ ↦ (sum_le_sum fun q _ ↦ ht' p q).trans_eq sum_add_distrib
  have hf (p : V × V) : f p = 0 ∨ f p = 1 := by
    by_cases he : G.Adj p.1 p.2 <;> simp [f, entry, he]
  rw [binary_gap b f hf, show (∑ p ∈ b, f p) = edgeCount G s t from sum_entry G s t,
    ← mul_density, sample_row, sample_col] at hle
  simp only [b, card_product, Nat.cast_mul] at hle
  have hs' : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have ht'' : 0 < (t.card : ℝ) := Nat.cast_pos.mpr ht.card_pos
  apply (mul_le_mul_iff_of_pos_right (mul_pos hs' ht'')).mp
  calc
    _ = 2 * ((s.card : ℝ) * t.card * density G s t) *
        (s.card * t.card - s.card * t.card * density G s t) := by unfold cellVariance; ring
    _ ≤ _ := hle
    _ = _ := by unfold rowCharge; field_simp

variable [Fintype V] [Fintype I] {C : I → Finset V}

private theorem rowCharge_total (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) {D : ℕ}
    (hdiam : SmallDiam G C D) (i : I) :
    (∑ j, rowCharge G (C i) (C j)) ≤ D * ((C i).card : ℝ) := by
  rcases (C i).eq_empty_or_nonempty with h | hs
  · simp [h, rowCharge, rowNumerator]
  have hsum (x x' : V) :
      (∑ j, ∑ y ∈ C j, change G x x' y) ≤ nDist G x x' := by
    rw [← sum_change, ← sum_biUnion (s := univ) (t := C) (fun _ _ _ _ hij ↦ hd hij)]
    exact sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
  simp only [rowCharge, ← sum_div, rowNumerator]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos), sum_comm]
  calc
    _ ≤ ∑ x ∈ C i, ∑ x' ∈ C i, (D : ℝ) := by
      refine sum_le_sum fun x hx ↦ ?_
      rw [sum_comm]
      exact sum_le_sum fun x' hx' ↦ (hsum x x').trans (Nat.cast_le.mpr (hdiam i x hx x' hx'))
    _ = _ := by simp; ring

/-- Row/column rounding bound with constant one. The cells may be empty, and their disjoint
union need not exhaust `V`. The two sides are real numbers. -/
theorem cellVariance_le (C : I → Finset V) (D : ℕ)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hdiam : SmallDiam G C D) :
    (∑ i, ∑ j, cellVariance G (C i) (C j)) ≤ D * (∑ i, ((C i).card : ℝ)) := by
  let R (i j : I) := rowCharge G (C i) (C j)
  have hr : (∑ i, ∑ j, R i j) ≤ D * (∑ i, ((C i).card : ℝ)) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ rowCharge_total G hd hdiam i
  have h : 2 * (∑ i, ∑ j, cellVariance G (C i) (C j)) ≤
      (∑ i, ∑ j, R i j) + (∑ i, ∑ j, R j i) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ cell_triangle G (C i) (C j)
  rw [sum_comm (f := fun i j ↦ R j i)] at h
  linarith

end CellVariance

/- Dense quotient and edge loss -/

section EdgeRounding

variable {V I : Type*} (G : SimpleGraph V) (C : I → Finset V) (η : ℝ)

/-- Ordinary (unweighted, loopless) simple graph on the index type. -/
def quotient : SimpleGraph I where
  Adj i j := i ≠ j ∧ 1 - η ≤ density G (C i) (C j)
  symm := ⟨fun i j h ↦ ⟨Ne.symm h.1, (density_comm G (C i) (C j)) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem quotient_adj {i j : I} : (quotient G C η).Adj i j ↔
    i ≠ j ∧ 1 - η ≤ density G (C i) (C j) := Iff.rfl

/-- The spanning subgraph consisting exactly of host edges in distinct dense classes. -/
def kept : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∃ i j, x ∈ C i ∧ y ∈ C j ∧ (quotient G C η).Adj i j
  symm := ⟨by rintro x y ⟨e, i, j, hx, hy, h⟩; exact ⟨e.symm, j, i, hy, hx, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

theorem kept_le : kept G C η ≤ G := fun _ _ h ↦ h.1

theorem kept_adj_of_mem {i j : I} {x y : V} (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hx : x ∈ C i) (hy : y ∈ C j) :
    (kept G C η).Adj x y ↔ G.Adj x y ∧ (quotient G C η).Adj i j := by
  have unique {u : V} {a b : I} (ha : u ∈ C a) (hb : u ∈ C b) : a = b := by
    by_contra hn
    exact disjoint_left.mp (hd hn) ha hb
  constructor
  · rintro ⟨e, a, b, ha, hb, h⟩
    exact ⟨e, unique ha hx ▸ unique hb hy ▸ h⟩
  · rintro ⟨e, h⟩
    exact ⟨e, i, j, hx, hy, h⟩

private theorem kept_cell (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (i j : I) :
    edgeCount (kept G C η) (C i) (C j) =
      if (quotient G C η).Adj i j then edgeCount G (C i) (C j) else 0 := by
  have hset : (kept G C η).interedges (C i) (C j) =
      if (quotient G C η).Adj i j then G.interedges (C i) (C j) else ∅ := by
    ext p
    by_cases hx : p.1 ∈ C i
    · by_cases hy : p.2 ∈ C j
      · by_cases h : (quotient G C η).Adj i j <;>
          simp [h, SimpleGraph.mem_interedges_iff, hx, hy, kept_adj_of_mem G C η hd hx hy]
      · split <;> simp [SimpleGraph.mem_interedges_iff, hy]
    · split <;> simp [SimpleGraph.mem_interedges_iff, hx]
  rw [edgeCount, hset]
  split <;> rfl

variable [Fintype I]

private theorem edgeCount_covered_left (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (t : Finset V) : edgeCount G (covered C) t = ∑ i, edgeCount G (C i) t := by
  simp only [edgeCount_eq_sum, covered, sum_biUnion (s := univ) (t := C) (fun _ _ _ _ hij ↦ hd hij)]

private theorem edgeCount_covered_right (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (s : Finset V) : edgeCount G s (covered C) = ∑ j, edgeCount G s (C j) := by
  rw [edgeCount_comm, edgeCount_covered_left G C hd]
  simp_rw [edgeCount_comm G _ s]

/-- Decompose the ordered edge count on the covered square (diagonal cells included). -/
theorem edgeCount_covered (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) :
    edgeCount G (covered C) (covered C) = ∑ i, ∑ j, edgeCount G (C i) (C j) := by
  rw [edgeCount_covered_left G C hd]
  exact sum_congr rfl fun _ _ ↦ edgeCount_covered_right G C hd _

variable [Fintype V]

private theorem edgeCount_univ : edgeCount G univ univ = 2 * G.edgeFinset.card := by
  rw [edgeCount, G.interedges_def, univ_product_univ, G.two_mul_card_edgeFinset]

private theorem edgeCount_degrees (s : Finset V) :
    edgeCount G s univ = ∑ x ∈ s, G.degree x := by
  simp [edgeCount_eq_sum, SimpleGraph.degree, G.neighborFinset_eq_filter]

/-- Exactly twice the kept unordered edge count: only the two orientations of
a dense quotient edge occur. No regularity or diameter bound is used here. -/
theorem two_mul_kept (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) :
    2 * (kept G C η).edgeFinset.card =
      ∑ i, ∑ j, if (quotient G C η).Adj i j then edgeCount G (C i) (C j) else 0 := by
  let K := kept G C η
  have hset : K.interedges univ univ = K.interedges (covered C) (covered C) := by
    ext ⟨x, y⟩
    simp only [SimpleGraph.mem_interedges_iff, mem_univ, true_and]
    constructor
    · intro e
      obtain ⟨i, j, hx, hy, _⟩ := e.2
      exact ⟨mem_covered.mpr ⟨i, hx⟩, mem_covered.mpr ⟨j, hy⟩, e⟩
    · exact fun h ↦ h.2.2
  rw [← edgeCount_univ]
  calc
    edgeCount K univ univ = edgeCount K (covered C) (covered C) := congrArg card hset
    _ = _ := (edgeCount_covered K C hd).trans (by simp only [K, kept_cell G C η hd])

/-- Bounding a dense cell by all its pairs yields an upper bound on the kept edges
in terms of the *unordered* edge count of the ordinary quotient. -/
theorem kept_card_le (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (U : ℕ) (hi : ∀ i, (C i).card ≤ U) :
    (kept G C η).edgeFinset.card ≤ (quotient G C η).edgeFinset.card * U ^ 2 := by
  let Q := quotient G C η
  have h (i j : I) : (if Q.Adj i j then edgeCount G (C i) (C j) else 0) ≤
      (if Q.Adj i j then 1 else 0) * U ^ 2 := by
    by_cases e : Q.Adj i j
    · simp only [e, if_true, one_mul, sq]
      exact (G.card_interedges_le_mul _ _).trans (Nat.mul_le_mul (hi i) (hi j))
    · simp [e]
  have hs := sum_le_sum (s := univ) fun (i : I) _ ↦ sum_le_sum (s := univ) fun (j : I) _ ↦ h i j
  simp only [← sum_mul, ← edgeCount_eq_sum, edgeCount_univ] at hs
  rw [← two_mul_kept G C η hd] at hs
  rw [mul_assoc] at hs
  exact Nat.le_of_mul_le_mul_left hs (by decide : 0 < 2)

/-- The sides with an outside endpoint cost at most two copies of the outside degree
sum in the ordered count; only one copy is needed for the unordered loss. -/
private theorem all_edges_charge (s : Finset V) :
    2 * G.edgeFinset.card ≤ 2 * (∑ v ∈ sᶜ, G.degree v) + edgeCount G s s := by
  have splitRows (t : Finset V) :
      edgeCount G s t + edgeCount G sᶜ t = edgeCount G univ t := by
    simp only [edgeCount_eq_sum, sum_add_sum_compl]
  have hcols : edgeCount G s s + edgeCount G s sᶜ = edgeCount G s univ := by
    simpa only [edgeCount_comm G _ s] using splitRows s
  have hcross : edgeCount G s sᶜ ≤ edgeCount G sᶜ univ := by
    rw [edgeCount_comm]
    exact card_le_card (G.interedges_mono Subset.rfl (subset_univ _))
  have htotal := splitRows univ
  rw [edgeCount_univ] at htotal
  rw [← edgeCount_degrees]
  omega

/-- The actual finite set of discarded *unordered edges*, not just a bookkeeping
quantity. An outside endpoint, a diagonal cell, or an insufficient density loses the edge. -/
def lostEdges : Finset (Sym2 V) := G.edgeFinset \ (kept G C η).edgeFinset

omit [Fintype I] in
theorem mem_lostEdges (x y : V) : s(x, y) ∈ lostEdges G C η ↔
    G.Adj x y ∧ ¬∃ i j, x ∈ C i ∧ y ∈ C j ∧ i ≠ j ∧ 1 - η ≤ density G (C i) (C j) := by
  rw [lostEdges, mem_sdiff]
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet]
  change (G.Adj x y ∧ ¬(G.Adj x y ∧ ∃ i j, x ∈ C i ∧ y ∈ C j ∧
    i ≠ j ∧ 1 - η ≤ density G (C i) (C j))) ↔ _
  exact ⟨fun h ↦ ⟨h.1, fun hw ↦ h.2 ⟨h.1, hw⟩⟩, fun h ↦ ⟨h.1, fun hw ↦ h.2 hw.2⟩⟩

/-- Degree loss outside the union, diagonal-cell loss, and sparse-cell loss. -/
def lossBound (D : ℕ) (η : ℝ) : ℝ :=
  (∑ v ∈ (covered C)ᶜ, (G.degree v : ℝ)) + (∑ i, ((C i).card : ℝ) ^ 2) / 2 +
    D * (Fintype.card V : ℝ) / (2 * η)

/-- Off the diagonal, a rejected cell satisfies `η ≤ 1 - p`, so `e ≤ variance / η`. -/
private theorem inside_charge (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hη : 0 < η) :
    (edgeCount G (covered C) (covered C) : ℝ) ≤ 2 * ((kept G C η).edgeFinset.card : ℝ) +
      (∑ i, ((C i).card : ℝ) ^ 2) + (∑ i, ∑ j, cellVariance G (C i) (C j)) / η := by
  let Q := quotient G C η
  have local_charge (i j : I) : (edgeCount G (C i) (C j) : ℝ) ≤
      ((if Q.Adj i j then edgeCount G (C i) (C j) else 0 : ℕ) : ℝ) +
        (if i = j then ((C i).card : ℝ) ^ 2 else 0) + cellVariance G (C i) (C j) / η := by
    have hvar := div_nonneg (cellVariance_nonneg G (C i) (C j)) hη.le
    by_cases heq : i = j
    · subst j
      simp only [Q.irrefl, if_false, Nat.cast_zero, if_true, zero_add]
      have he : (edgeCount G (C i) (C i) : ℝ) ≤ ((C i).card : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast G.card_interedges_le_mul (C i) (C i)
      linarith
    · simp only [heq, if_false, add_zero]
      by_cases hadj : Q.Adj i j
      · simpa [hadj] using hvar
      · have hp : ¬1 - η ≤ density G (C i) (C j) := fun hp ↦ hadj ⟨heq, hp⟩
        simp only [hadj, if_false, Nat.cast_zero, zero_add, cellVariance, mul_density,
          le_div_iff₀ hη]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hs := sum_le_sum (s := univ) fun (i : I) _ ↦ sum_le_sum (s := univ) fun (j : I) _ ↦
    local_charge i j
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← sum_div, ← Nat.cast_sum] at hs
  rw [← edgeCount_covered G C hd, ← two_mul_kept G C η hd, Nat.cast_mul, Nat.cast_ofNat] at hs
  exact hs

omit [Fintype I] in
private theorem lost_add_kept :
    (lostEdges G C η).card + (kept G C η).edgeFinset.card = G.edgeFinset.card :=
  card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono (kept_le G C η))

/-- Explicit unordered edge loss. No positivity of the class sizes, or upper bound
on `η`, is assumed. At the threshold `p = 1 - η`, the off-diagonal cell is kept. -/
theorem lostEdges_le (D : ℕ) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hdiam : SmallDiam G C D) (hη : 0 < η) :
    ((lostEdges G C η).card : ℝ) ≤ lossBound G C D η := by
  have htotal : 2 * (G.edgeFinset.card : ℝ) ≤
      2 * (∑ v ∈ (covered C)ᶜ, (G.degree v : ℝ)) + edgeCount G (covered C) (covered C) := by
    exact_mod_cast all_edges_charge G (covered C)
  have hinside := inside_charge G C η hd hη
  have hsize : (∑ i, ((C i).card : ℝ)) ≤ Fintype.card V := by
    exact_mod_cast (card_covered hd).ge.trans (covered C).card_le_univ
  have hv := (cellVariance_le G C D hd hdiam).trans
    (mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg D))
  have hc := div_le_div_of_nonneg_right hv hη.le
  have hk : ((lostEdges G C η).card : ℝ) + (kept G C η).edgeFinset.card = G.edgeFinset.card := by
    exact_mod_cast lost_add_kept G C η
  unfold lossBound
  rw [show (D : ℝ) * Fintype.card V / (2 * η) = (D * Fintype.card V / η) / 2 by ring]
  linarith

/-- A division-free estimate for the size of the ordinary quotient. -/
theorem quotient_edges_mul (D U : ℕ) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hdiam : SmallDiam G C D) (hi : ∀ i, (C i).card ≤ U) (hη : 0 < η) :
    (G.edgeFinset.card : ℝ) - lossBound G C D η ≤
      (quotient G C η).edgeFinset.card * (U : ℝ) ^ 2 := by
  have hl := lostEdges_le G C η D hd hdiam hη
  have hk : ((kept G C η).edgeFinset.card : ℝ) ≤ (quotient G C η).edgeFinset.card * (U : ℝ) ^ 2 := by
    exact_mod_cast kept_card_le G C η hd U hi
  have he : ((lostEdges G C η).card : ℝ) + (kept G C η).edgeFinset.card = G.edgeFinset.card := by
    exact_mod_cast lost_add_kept G C η
  linarith

/-- Lower bound in quotient form: the numerator counts host edges minus the explicit loss. -/
theorem quotient_edges_ge (D U : ℕ) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hdiam : SmallDiam G C D) (hi : ∀ i, (C i).card ≤ U) (hη : 0 < η) (hU : 0 < U) :
    ((G.edgeFinset.card : ℝ) - lossBound G C D η) / (U : ℝ) ^ 2 ≤
      (quotient G C η).edgeFinset.card :=
  (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hU) 2)).mpr (quotient_edges_mul G C η D U hd hdiam hi hη)

/-- A uniform estimate that only uses the input good set and size/radius parameters,
so it can be passed to asymptotic arguments before choosing any centers. -/
def ballLoss (G : SimpleGraph V) (good : Finset V) (h U : ℕ) (η : ℝ) : ℝ :=
  (∑ v ∈ goodᶜ, (G.degree v : ℝ)) + U * (Fintype.card V : ℝ) / 2 +
    (4 * (h : ℝ)) * Fintype.card V / (2 * η)

namespace Clusters

variable {G : SimpleGraph V} {good : Finset V} {h L U : ℕ} (P : Clusters G good h L U)

/-- The cluster-count sandwich with real division (compare `counts` for the
unconditional, division-free sandwich). -/
theorem counts_div (hL : 0 < L) (hU : 0 < U) :
    (good.card : ℝ) / U ≤ P.centers.card ∧
      (P.centers.card : ℝ) ≤ (Fintype.card V : ℝ) / L := by
  constructor
  · apply (div_le_iff₀ (Nat.cast_pos.mpr hU)).mpr
    exact_mod_cast P.counts.2
  · apply (le_div_iff₀ (Nat.cast_pos.mpr hL)).mpr
    exact_mod_cast P.counts.1

theorem lossBound_le_ballLoss (η : ℝ) : lossBound G P.C (4 * h) η ≤ ballLoss G good h U η := by
  have hdeg : (∑ v ∈ (covered P.C)ᶜ, (G.degree v : ℝ)) ≤ ∑ v ∈ goodᶜ, (G.degree v : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (compl_subset_compl.mpr P.covers) fun _ _ _ ↦ Nat.cast_nonneg _
  have hsize : (∑ i, ((P.C i).card : ℝ)) ≤ Fintype.card V := by
    exact_mod_cast (card_covered P.disjoint).ge.trans (covered P.C).card_le_univ
  have hsq : (∑ i, ((P.C i).card : ℝ) ^ 2) ≤ U * (Fintype.card V : ℝ) := calc
    _ ≤ ∑ i, (U : ℝ) * (P.C i).card := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (P.upper i)) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg _)
  simp only [lossBound, ballLoss, Nat.cast_mul, Nat.cast_ofNat]
  linarith

end Clusters

/-- Single entry point from full-ball hypotheses to an actual family and a lower
bound on the number of unordered quotient edges. The returned family's `counts`,
`nonempty`, `covers`, `lower`, `upper`, and `diameter` give the geometric conclusions. -/
theorem round_from_balls (G : SimpleGraph V) (good : Finset V) (h L U : ℕ) (η : ℝ)
    (lo : ∀ x ∈ good, L ≤ (ball G x h).card)
    (hi : ∀ x ∈ good, (ball G x (2 * h)).card ≤ U) (hη : 0 < η) (hU : 0 < U) :
    ∃ P : Clusters G good h L U,
      ((lostEdges G P.C η).card : ℝ) ≤ ballLoss G good h U η ∧
      ((G.edgeFinset.card : ℝ) - ballLoss G good h U η) / (U : ℝ) ^ 2 ≤
        (quotient G P.C η).edgeFinset.card := by
  obtain ⟨P⟩ := makeClusters G good h L U lo hi
  have hbound := P.lossBound_le_ballLoss η
  exact ⟨P, (lostEdges_le G P.C η _ P.disjoint P.diameter hη).trans hbound,
    (div_le_div_of_nonneg_right (sub_le_sub_left hbound _) (sq_nonneg _)).trans
      (quotient_edges_ge G P.C η _ U P.disjoint P.diameter P.upper hη hU)⟩

end EdgeRounding

end

end Erdos713.ClusterRounding
