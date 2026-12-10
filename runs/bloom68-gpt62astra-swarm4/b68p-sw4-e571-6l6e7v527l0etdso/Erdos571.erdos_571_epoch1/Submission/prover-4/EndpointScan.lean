import Submission.BridgeContracts

/-!
# Scanning endpoints of overflowing paths

Fix the second vertex of an overflowing path. Its first vertex is a neighbor,
its last vertex is reachable by a walk one step shorter, and the load bounds
how many paths can give the same endpoint pair. Pruning the sparsest columns
then gives a density bound at *every* retained endpoint.
-/

namespace Erdos571.Anchor
open Finset SeqCount

namespace EndpointScan

open scoped Classical in
/-- More than `c` paths in `A` have ordered endpoints `(x, y)`. -/
def Rich {V : Type*} {j : ℕ} (A : Finset (Seq V j)) (c : ℕ) (x y : V) : Prop :=
  c < (A.filter (fun p => p.first = x ∧ p.last = y)).card

private theorem mem_overflow {V : Type*} [Fintype V] {j c : ℕ} {A : Finset (Seq V j)}
    {p : Seq V j} : p ∈ overflow A c ↔ p ∈ A ∧ Rich A c p.first p.last := by
  classical
  exact mem_filter

/-- Weighted pigeonhole, with `Q` units of weight on each path. The strict
inequality supplies the selected vertex even without assuming a nonempty host. -/
private theorem heavy_fiber {α V : Type*} [Fintype V] [DecidableEq V] (S : Finset α)
    (g : α → V) {m Q : ℕ} (h : Fintype.card V * m < Q * S.card) :
    ∃ w : V, m < Q * (S.filter fun p => g p = w).card := by
  have hs : (univ : Finset V).card • m < ∑ _p ∈ S, Q := by simpa [mul_comm] using h
  obtain ⟨w, -, hw⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (f := g) (fun _ _ => mem_univ _) hs
  exact ⟨w, by simpa [mul_comm] using hw⟩

open scoped Classical in
/-- Before pruning: a neighborhood and a set of reachable endpoints supporting
many rich pairs. `m` is the desired number of paths per second vertex. -/
private theorem scan_second {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {j Q f D c m : ℕ} (hj : 2 ≤ j)
    (hD : ∀ v, G.degree v ≤ D) (A : Finset (Seq V j)) (hA : A ⊆ paths G j)
    (hload : Load A f) (h : Fintype.card V * m < Q * (overflow A c).card) :
    ∃ (w : V) (T : Finset V), T.card ≤ D^(j-1) ∧
      m < (Q*f) * (((G.neighborFinset w) ×ˢ T).filter (fun b => Rich A c b.1 b.2)).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let i := (0 : Fin (k+1)).succ
  obtain ⟨w, hw⟩ := heavy_fiber (overflow A c) (fun p => p i) h
  let S := (overflow A c).filter (fun p => p i = w)
  let T := (walksFrom G k w).image Seq.last
  let B := ((G.neighborFinset w) ×ˢ T).filter (fun b => Rich A c b.1 b.2)
  have hS {p : Seq V (k+1)} (hp : p ∈ S) : p ∈ A ∧ Rich A c p.first p.last ∧ p i = w := by
    obtain ⟨ho, hi⟩ := mem_filter.mp hp
    exact ⟨(mem_overflow.mp ho).1, (mem_overflow.mp ho).2, hi⟩
  have hmap (p : Seq V (k+1)) (hp : p ∈ S) : (p.first, p.last) ∈ B := by
    obtain ⟨hpA, hr, hi⟩ := hS hp
    have hs := (mem_paths.mp (hA hpA)).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hr⟩
    · rw [G.mem_neighborFinset, ← hi]
      exact (hs 0).symm
    · exact mem_image.mpr ⟨(Fin.tail p : Seq V k), mem_walksFrom.mpr ⟨fun b => hs b.succ, hi⟩, rfl⟩
  have hcard : S.card ≤ f * B.card := by
    apply card_le_mul_card_image_of_maps_to hmap f
    intro b _
    refine (card_le_card ?_).trans (hload b.1 b.2 w i Nat.zero_lt_one (by change 1 < k+1; omega))
    intro p hp
    obtain ⟨hpS, he⟩ := mem_filter.mp hp
    obtain ⟨hpA, -, hi⟩ := hS hpS
    rw [filter_congr_decidable A _ _, mem_filter]
    exact ⟨hpA, congrArg Prod.fst he, congrArg Prod.snd he, hi⟩
  refine ⟨w, T, ?_, ?_⟩
  · exact card_image_le.trans (card_walksFrom_le G hD k w)
  · rw [mul_assoc]
    exact hw.trans_le (Nat.mul_le_mul_left Q hcard)

/-- Count the columns failing the minimum density condition. Their weighted
contribution is at most the area of the original rectangle, so they cannot
consume more than half the initial lower bound. -/
private theorem prune_columns {α β : Type*} (X : Finset α) (T : Finset β)
    (r : α → β → Prop) [DecidableRel r] (m F C : ℕ) (hC : 0 < C)
    (harea : X.card * T.card ≤ C*m)
    (hmass : m ≤ F * ((X ×ˢ T).filter (fun b => r b.1 b.2)).card) :
    ∃ Y ⊆ T, (∀ y ∈ Y, X.card ≤ C*(2*F) * (X.filter (fun x => r x y)).card) ∧
      m ≤ (2*F) * ((X ×ˢ Y).filter (fun b => r b.1 b.2)).card := by
  let degree (y : β) := (X.filter (fun x => r x y)).card
  let edges (S : Finset β) := ((X ×ˢ S).filter (fun b => r b.1 b.2)).card
  have hsum (S : Finset β) : edges S = ∑ y ∈ S, degree y := by
    simp only [edges, degree, card_eq_sum_ones]
    apply sum_finset_product_right
    intro b
    simp only [mem_filter, mem_product, and_assoc, and_left_comm]
  let H := C*(2*F)
  let keep (y : β) := X.card ≤ H * degree y
  let Y := T.filter keep
  let bad := T.filter (fun y => ¬ keep y)
  have hsplit : edges Y + edges bad = edges T := by
    simp only [hsum]
    exact sum_filter_add_sum_filter_not T keep degree
  have hloss : H * edges bad ≤ C*m := calc
    H * edges bad = ∑ y ∈ bad, H * degree y := by rw [hsum, mul_sum]
    _ ≤ bad.card * X.card := sum_le_card_nsmul _ _ _ fun y hy => (lt_of_not_ge (mem_filter.mp hy).2).le
    _ ≤ T.card * X.card := Nat.mul_le_mul_right _ (card_filter_le ..)
    _ ≤ C*m := by rwa [mul_comm T.card]
  have hsmall : (2*F) * edges bad ≤ m :=
    Nat.le_of_mul_le_mul_left (by simpa only [H, mul_assoc] using hloss) hC
  have hdouble : 2*m ≤ (2*F) * edges Y + (2*F) * edges bad := calc
    2*m ≤ 2*(F * edges T) := Nat.mul_le_mul_left 2 hmass
    _ = _ := by rw [← hsplit, ← mul_assoc, mul_add]
  exact ⟨Y, filter_subset .., fun _ hy => (mem_filter.mp hy).2, by change m ≤ (2*F) * edges Y; omega⟩

end EndpointScan

open scoped Classical in
open EndpointScan in
/-- Excessive endpoint overflow gives a vertex `w` and a set `Y` of last
vertices. Each `y ∈ Y` is rich for a `1/H` fraction of the neighbors of `w`,
and at least `d^j/U` ordered pairs in this rectangle are rich. Both ratios
are expressed by multiplication in `ℕ`. -/
theorem endpointScan (j Q f K : ℕ) (hj : 2 ≤ j) :
    ∃ H U : ℕ, 0 < H ∧ 0 < U ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (c d : ℕ),
      (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
      ∀ (A : Finset (Seq V j)), A ⊆ paths G j → Load A f →
      Fintype.card V * d^j < Q * (overflow A c).card →
      ∃ (w : V) (Y : Finset V), let X := G.neighborFinset w
        d ≤ X.card ∧ X.card ≤ K*d ∧ Y.card ≤ (K*d)^(j-1) ∧
        (∀ y ∈ Y, X.card ≤ H * (X.filter (fun x => Rich A c x y)).card) ∧
        d^j ≤ U * ((X ×ˢ Y).filter (fun b => Rich A c b.1 b.2)).card := by
  let F := Q*f+1
  let C := K^j+1
  refine ⟨C*(2*F), 2*F, by dsimp [C, F]; positivity, by dsimp [F]; positivity, ?_⟩
  intro V _ _ G _ c d hdeg A hA hload hover
  obtain ⟨w, T, hT, hmass⟩ := scan_second G hj (fun v => (hdeg v).2) A hA hload hover
  let X := G.neighborFinset w
  have hX : d ≤ X.card ∧ X.card ≤ K*d := hdeg w
  have harea : X.card * T.card ≤ C*d^j := calc
    _ ≤ (K*d) * (K*d)^(j-1) := Nat.mul_le_mul hX.2 hT
    _ = (K*d)^j := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
    _ = K^j * d^j := mul_pow ..
    _ ≤ C*d^j := Nat.mul_le_mul_right _ (Nat.le_succ _)
  obtain ⟨Y, hYT, hrow, hpairs⟩ := prune_columns X T (Rich A c) (d^j) F C
    (Nat.zero_lt_succ _) harea (hmass.le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  exact ⟨w, Y, hX.1, hX.2, (card_le_card hYT).trans hT, hrow, hpairs⟩

end Erdos571.Anchor
