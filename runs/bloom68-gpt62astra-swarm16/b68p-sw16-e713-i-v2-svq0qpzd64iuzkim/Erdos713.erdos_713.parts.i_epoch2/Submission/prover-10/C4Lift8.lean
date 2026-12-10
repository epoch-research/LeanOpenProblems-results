import Submission.BookLocal9

/-! # Lifting a quotient square to a book

Four disjoint clusters of size near `d` form a square of almost complete blocks.
We find a typical spine edge and first reserve its two families of slots and a
matching in the opposite block. The common neighbors used to complete the slot
pages can all be chosen *outside the four entire clusters*.
-/

open SimpleGraph Finset Function
open scoped Classical
namespace Erdos713.C4Lift

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of missing ordered edges in a block. -/
def missing (X Y : Finset V) : ℕ := #(Rel.interedges (fun x y ↦ ¬ G.Adj x y) X Y)

/-- A finite absolute (not asymptotic) cutoff for the block error. -/
def Dense (d : ℕ) (X Y : Finset V) : Prop := 10000 * missing G X Y ≤ d * d

/-- The number of missing pairs is the deficit from complete bipartite density. -/
theorem edges_add_missing (X Y : Finset V) : #(G.interedges X Y) + missing G X Y = #X * #Y :=
  Rel.card_interedges_add_card_interedges_compl G.Adj X Y

theorem missing_comm (X Y : Finset V) : missing G X Y = missing G Y X := by
  let : Std.Symm G.Adj := ⟨fun _ _ h ↦ h.symm⟩
  have h₁ := edges_add_missing G X Y
  have h₂ := edges_add_missing G Y X
  rw [mul_comm, SimpleGraph.interedges, Rel.card_interedges_comm] at h₁
  exact Nat.add_left_cancel (h₁.trans h₂.symm)

/-- The nonneighbors of `x` in the given set. -/
def missed (Y : Finset V) (x : V) : Finset V := Y.filter fun y ↦ ¬G.Adj x y

private theorem adj_of_not_missed {Y : Finset V} {x y : V} (hy : y ∈ Y)
    (h : y ∉ missed G Y x) : G.Adj x y := by
  by_contra hn
  exact h (mem_filter.mpr ⟨hy, hn⟩)

/-- Row-sum version of the missing-edge count, for interfaces stated using row deficits. -/
theorem missing_eq_sum (X Y : Finset V) : missing G X Y = ∑ x ∈ X, #(missed G Y x) := by
  simp only [missing, Rel.interedges, missed, card_filter, sum_product]

/-- A relative missing-pair fraction at most `1/20000` suffices for the absolute
cutoff, given only the upper bounds on the two cluster sizes. -/
theorem dense_of_relative_missing {d : ℕ} {X Y : Finset V}
    (hX : 100*#X ≤ 101*d) (hY : 100*#Y ≤ 101*d)
    (hm : 20000 * missing G X Y ≤ #X * #Y) : Dense G d X Y := by
  have hprod : 10000 * (#X * #Y) ≤ 10201 * (d*d) := by
    nlinarith only [Nat.mul_le_mul hX hY]
  unfold Dense
  omega

/-- Adapter for density hypotheses stated as real inequalities on the block edge count. -/
theorem dense_of_edge_lower {d : ℕ} {X Y : Finset V}
    (hX : 100*#X ≤ 101*d) (hY : 100*#Y ≤ 101*d) {ε : ℝ} (hε : ε ≤ 1/20000)
    (h : (1-ε) * (#X : ℝ) * #Y ≤ #(G.interedges X Y)) : Dense G d X Y := by
  have h₀ : (1-1/20000 : ℝ) * #X * #Y ≤ #(G.interedges X Y) := le_trans (by gcongr) h
  have h₁ : 19999 * (#X * #Y) ≤ 20000 * #(G.interedges X Y) := by
    exact_mod_cast (show (19999 : ℝ) * ((#X : ℝ) * #Y) ≤ 20000 * #(G.interedges X Y) by linarith)
  have h₂ := edges_add_missing G X Y
  exact dense_of_relative_missing G hX hY (by omega)

private def bad (d : ℕ) (X Y : Finset V) := X.filter (fun x ↦ d < 20 * #(missed G Y x))

/-- Markov on the row deficits, retaining rows missing at most `d/20` vertices. -/
private theorem bad_small {d : ℕ} (hd : 0 < d) {X Y : Finset V} (h : Dense G d X Y) :
    100 * #(bad G d X Y) ≤ d := by
  have h₁ : #(bad G d X Y) * d ≤ 20 * missing G X Y := calc
    _ = ∑ _ ∈ bad G d X Y, d := by simp
    _ ≤ ∑ x ∈ bad G d X Y, 20 * #(missed G Y x) :=
      sum_le_sum fun _ hx ↦ (mem_filter.mp hx).2.le
    _ ≤ ∑ x ∈ X, 20 * #(missed G Y x) := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [missing_eq_sum, Finset.mul_sum]
  apply Nat.le_of_mul_le_mul_right (c := d) _ hd
  calc
    _ = 100 * (#(bad G d X Y) * d) := by ring
    _ ≤ 100 * (20 * missing G X Y) := Nat.mul_le_mul_left _ h₁
    _ ≤ d * d := by unfold Dense at h; omega

private theorem typical_avoid {d : ℕ} (hd : 0 < d) {X Y Z K : Finset V}
    (hX : 99*d ≤ 100*#X) (hY : Dense G d X Y) (hZ : Dense G d X Z) (hK : 2*#K ≤ d) :
    ∃ x ∈ X, x ∉ K ∧ 20 * #(missed G Y x) ≤ d ∧ 20 * #(missed G Z x) ≤ d := by
  let U := bad G d X Y ∪ bad G d X Z ∪ K
  have hU : #U < #X := by
    have h₁ := bad_small G hd hY
    have h₂ := bad_small G hd hZ
    have h₃ := card_union_le (bad G d X Y) (bad G d X Z)
    have h₄ := card_union_le (bad G d X Y ∪ bad G d X Z) K
    dsimp only [U]; omega
  obtain ⟨x, hx, hu⟩ := exists_mem_notMem_of_card_lt_card hU
  simp only [U, mem_union, not_or] at hu
  refine ⟨x, hx, hu.2, not_lt.mp (fun h ↦ hu.1.1 ?_), not_lt.mp (fun h ↦ hu.1.2 ?_)⟩ <;>
    exact mem_filter.mpr ⟨hx,h⟩

/-- A spine edge on the first block with both endpoints typical to the two required blocks.
There is no assumption of independence between these four typicality tests. -/
theorem typical_spine {d : ℕ} (hd : 0 < d) (S : Fin 4 → Finset V)
    (hs : ∀ i, 99*d ≤ 100*#(S i))
    (hden : ∀ i j, (cycleGraph 4).Adj i j → Dense G d (S i) (S j)) :
    ∃ a ∈ S 0, ∃ b ∈ S 1, G.Adj a b ∧
      20*#(missed G (S 1) a) ≤ d ∧ 20*#(missed G (S 3) a) ≤ d ∧
      20*#(missed G (S 0) b) ≤ d ∧ 20*#(missed G (S 2) b) ≤ d := by
  obtain ⟨a, ha, _, ha₁, ha₃⟩ := typical_avoid G hd (hs 0)
    (hden 0 1 (by decide)) (hden 0 3 (by decide)) (K := ∅) (by simp)
  obtain ⟨b, hb, hb', hb₀, hb₂⟩ := typical_avoid G hd (hs 1)
    (hden 1 0 (by decide)) (hden 1 2 (by decide)) (K := missed G (S 1) a) (by omega)
  exact ⟨a, ha, b, hb, adj_of_not_missed G hb hb', ha₁, ha₃, hb₀, hb₂⟩

/-- Uniform Hall: each list has at least as many elements as there are choices. -/
private theorem large_reps {P : Type*} [Fintype P] (L : P → Finset V)
    (hL : ∀ p, Fintype.card P ≤ #(L p)) : ∃ e : P ↪ V, ∀ p, e p ∈ L p := by
  obtain ⟨f, hfi, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp (by
    intro T
    rcases T.eq_empty_or_nonempty with ht | ⟨p,hp⟩
    · simp [ht]
    · exact (card_le_univ _).trans ((hL p).trans (card_le_card (subset_biUnion_of_mem L hp))))
  exact ⟨⟨f,hfi⟩,hf⟩

private theorem card_avoid_two (X Y Z : Finset V) : #X ≤ #(X \ (Y ∪ Z)) + #Y + #Z := by
  have h := card_le_card_sdiff_add_card (s := X) (t := Y ∪ Z)
  have h' := card_union_le Y Z
  omega

/-- A half-`d` matching in `C × D`, with both endpoints neighbors of their
respective spine vertices. No regularity lemma and no independence of edges:
first pick `d/2` eligible, typical `C`-rows, then assign distinct representatives in `D`. -/
theorem opposite_matching {d : ℕ} (hd : 0 < d) {C D : Finset V} {a b : V}
    (hC : 99*d ≤ 100*#C) (hD : 99*d ≤ 100*#D) (hCD : Dense G d C D)
    (hb : 20*#(missed G C b) ≤ d) (ha : 20*#(missed G D a) ≤ d) :
    ∃ c e : Fin (d/2) ↪ V, ∀ i,
      c i ∈ C ∧ e i ∈ D ∧ G.Adj b (c i) ∧ G.Adj a (e i) ∧ G.Adj (c i) (e i) := by
  let U := C \ (missed G C b ∪ bad G d C D)
  have hU : Fintype.card (Fin (d/2)) ≤ #U := by
    have h₁ := bad_small G hd hCD
    have h₂ := card_avoid_two C (missed G C b) (bad G d C D)
    simp only [Fintype.card_fin,U]; omega
  obtain ⟨c,hc'⟩ := Function.Embedding.exists_of_card_le_finset hU
  have hc (i : Fin (d/2)) : c i ∈ C ∧ G.Adj b (c i) ∧ 20 * #(missed G D (c i)) ≤ d := by
    have hi : c i ∈ U := hc' ⟨i,rfl⟩
    simp only [U,mem_sdiff,mem_union,not_or] at hi
    exact ⟨hi.1, adj_of_not_missed G hi.1 hi.2.1,
      not_lt.mp fun h ↦ hi.2.2 (mem_filter.mpr ⟨hi.1,h⟩)⟩
  let L (i : Fin (d/2)) := D \ (missed G D a ∪ missed G D (c i))
  obtain ⟨e, he⟩ := large_reps L (fun i ↦ by
    have hi := (hc i).2.2
    have h₂ := card_avoid_two D (missed G D a) (missed G D (c i))
    simp only [Fintype.card_fin,L]; omega)
  refine ⟨c,e,fun i ↦ ?_⟩
  have hi := he i
  simp only [L,mem_sdiff,mem_union,not_or] at hi
  exact ⟨(hc i).1, hi.1, (hc i).2.1, adj_of_not_missed G hi.1 hi.2.1,
    adj_of_not_missed G hi.1 hi.2.2⟩

/-- Reserve `⌊.9 d⌋` distinct slots adjacent to `y`, none equal to the spine vertex `x`. -/
private theorem slots {d : ℕ} (_hd : 100 ≤ d) {X : Finset V} {x y : V}
    (hX : 99*d ≤ 100*#X) (hy : 20*#(missed G X y) ≤ d) :
    ∃ c : Fin (9*d/10) ↪ V, ∀ i, c i ∈ X ∧ c i ≠ x ∧ G.Adj y (c i) := by
  let U := X \ (missed G X y ∪ {x})
  have hU : Fintype.card (Fin (9*d/10)) ≤ #U := by
    have h := card_avoid_two X (missed G X y) {x}
    rw [card_singleton] at h
    simp only [Fintype.card_fin,U]; omega
  obtain ⟨c,hc⟩ := Function.Embedding.exists_of_card_le_finset hU
  refine ⟨c,fun i ↦ ?_⟩
  have hi : c i ∈ U := hc ⟨i,rfl⟩
  simp only [U,mem_sdiff,mem_union,not_or,mem_singleton] at hi
  exact ⟨hi.1, hi.2.2, adj_of_not_missed G hi.1 hi.2.1⟩

/-- Simultaneously choose a fresh common neighbor for each already reserved slot,
avoiding an arbitrary fixed protected set. -/
theorem fresh_common_mates [Fintype V] {I : Type*} [Fintype I] (K : Finset V) (x u : I → V)
    (h : ∀ i, Fintype.card I + #K ≤ Fintype.card (G.commonNeighbors (x i) (u i))) :
    ∃ w : I ↪ V, ∀ i, w i ∉ K ∧ G.Adj (x i) (w i) ∧ G.Adj (u i) (w i) := by
  let L (i : I) := (G.commonNeighbors (x i) (u i)).toFinset \ K
  obtain ⟨w,hw⟩ := large_reps L (fun i ↦ by
    have h₁ := card_le_card_sdiff_add_card (s := (G.commonNeighbors (x i) (u i)).toFinset) (t := K)
    rw [Set.toFinset_card] at h₁
    have h₂ := h i
    dsimp only [L]; omega)
  refine ⟨w,fun i ↦ ?_⟩
  obtain ⟨hm,hn⟩ := mem_sdiff.mp (hw i)
  exact ⟨hn,G.mem_commonNeighbors.mp (Set.mem_toFinset.mp hm)⟩

open E713.Book

omit [DecidableRel G.Adj] in
/-- Uniform way to pass unoriented disjoint pairs to `contains_of_pages`.
The direction can be chosen independently on each page. -/
private theorem book_of_pairs {I : Type*} [Fintype I] {s : ℕ} {x y : V} (hxy : G.Adj x y)
    (u v : I ↪ V) (huv : ∀ i j, u i ≠ v j)
    (hp : ∀ i, Page G x y (u i, v i) ∨ Page G x y (v i, u i)) (hs : s ≤ Fintype.card I) :
    D s ⊑ G := by
  let p (i : I) := if Page G x y (u i, v i) then (u i,v i) else (v i,u i)
  have pages (i : I) : Page G x y (p i) := by
    dsimp only [p]; split_ifs with h
    · exact h
    · exact (hp i).resolve_left h
  have ep (i : I) : ends (p i) = {u i, v i} := by
    dsimp only [p]; split_ifs <;> ext a <;> simp [ends, or_comm]
  obtain ⟨e : Fin s ↪ I⟩ := Function.Embedding.nonempty_of_card_le (α := Fin s) (β := I) (by simpa using hs)
  refine contains_of_pages G hxy (fun i ↦ p (e i)) (fun i ↦ pages (e i)) ?_
  intro i j hij
  rw [ep,ep,Finset.disjoint_left]
  intro a ha ha'
  simp only [mem_insert,mem_singleton] at ha ha'
  rcases ha with rfl|rfl <;> rcases ha' with h|h
  · exact hij (e.injective (u.injective h))
  · exact huv _ _ h
  · exact huv _ _ h.symm
  · exact hij (e.injective (v.injective h))

/-- The lifting step from a selected typical spine. This does not require any
extra neighboring clusters, bipartiteness, or a minimum-degree condition. -/
theorem book_of_typical_spine [Fintype V] {d : ℕ} (hd : 100 ≤ d) (S : Fin 4 → Finset V)
    (hdis : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hlo : ∀ i, 99*d ≤ 100*#(S i)) (hhi : ∀ i, #(S i) ≤ 2*d)
    (hop : Dense G d (S 2) (S 3))
    (hcodeg : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → 10*d+10 ≤ Fintype.card (G.commonNeighbors x y))
    {a b : V} (ha : a ∈ S 0) (hb : b ∈ S 1) (hab : G.Adj a b)
    (ha₁ : 20*#(missed G (S 1) a) ≤ d) (ha₃ : 20*#(missed G (S 3) a) ≤ d)
    (hb₀ : 20*#(missed G (S 0) b) ≤ d) (hb₂ : 20*#(missed G (S 2) b) ≤ d) :
    D (2*d+3) ⊑ G := by
  obtain ⟨u,hu⟩ := slots G hd (x := a) (hlo 0) hb₀
  obtain ⟨v,hv⟩ := slots G hd (x := b) (hlo 1) ha₁
  obtain ⟨c,e,hce⟩ := opposite_matching G (by omega : 0 < d) (hlo 2) (hlo 3) hop hb₂ ha₃
  let I := Fin (9*d/10) ⊕ Fin (9*d/10)
  let slot : I → V := Sum.elim u v
  let root : I → V := Sum.elim (fun _ ↦ a) (fun _ ↦ b)
  let K := univ.biUnion S
  have inK {z : V} {j : Fin 4} (h : z ∈ S j) : z ∈ K := mem_biUnion.mpr ⟨j,mem_univ _,h⟩
  have hK : #K ≤ 8*d := calc
    _ ≤ ∑ j, #(S j) := card_biUnion_le
    _ ≤ ∑ _ : Fin 4, 2*d := sum_le_sum (fun i _ ↦ hhi i)
    _ = _ := by simp; ring
  have hI : Fintype.card I = 9*d/10 + 9*d/10 := by simp [I]
  have sep {i j : Fin 4} (h : i ≠ j) {p q : V} (hp : p ∈ S i) (hq : q ∈ S j) : p ≠ q :=
    (hdis h).forall_ne_finset hp hq
  have slot_inj : Injective slot := u.injective.sumElim v.injective (fun i j ↦
    sep (by decide : (0:Fin 4) ≠ 1) (hu i).1 (hv j).1)
  have slotK (i : I) : slot i ∈ K := by
    cases i with
    | inl j => exact inK (hu j).1
    | inr j => exact inK (hv j).1
  have slot_ne (i : I) {j : Fin 4} (h0 : 0 ≠ j) (h1 : 1 ≠ j) {z : V} (hz : z ∈ S j) :
      slot i ≠ z := by
    cases i with
    | inl k => exact sep h0 (hu k).1 hz
    | inr k => exact sep h1 (hv k).1 hz
  obtain ⟨w,hw⟩ := fresh_common_mates G K root slot (fun i ↦ by
    have hbig : 10*d+10 ≤ Fintype.card (G.commonNeighbors (root i) (slot i)) := by
      cases i with
      | inl j => exact hcodeg 0 a ha (u j) (hu j).1 (hu j).2.1.symm
      | inr j => exact hcodeg 1 b hb (v j) (hv j).1 (hv j).2.1.symm
    omega)
  have new_ne (i : I) {z : V} (hz : z ∈ K) : z ≠ w i := fun h ↦ (hw i).1 (h ▸ hz)
  -- The two un-oriented columns of all the pairs are injective, with disjoint ranges.
  let J := I ⊕ Fin (d/2)
  let left : J ↪ V := ⟨Sum.elim slot c, slot_inj.sumElim c.injective (fun i j ↦
    slot_ne i (j := 2) (by decide) (by decide) (hce j).1)⟩
  let right : J ↪ V := ⟨Sum.elim w e, w.injective.sumElim e.injective (fun i j ↦
    (new_ne i (inK (hce j).2.1)).symm)⟩
  apply book_of_pairs G hab left right
  · rintro (i|i) (j|j)
    · exact new_ne j (slotK i)
    · exact slot_ne i (j := 3) (by decide) (by decide) (hce j).2.1
    · exact new_ne j (inK (hce i).1)
    · exact sep (by decide : (2 : Fin 4) ≠ 3) (hce i).1 (hce j).2.1
  · rintro ((i|i)|i)
    · left
      exact ⟨(hu i).2.2, (hw (.inl i)).2.1, (hw (.inl i)).2.2,
        (hu i).2.1.symm, new_ne _ (inK hb)⟩
    · right
      exact ⟨(hw (.inr i)).2.1, (hv i).2.2, (hw (.inr i)).2.2.symm,
        new_ne _ (inK ha), (hv i).2.1.symm⟩
    · left
      exact ⟨(hce i).2.2.1, (hce i).2.2.2.1, (hce i).2.2.2.2,
        sep (by decide : (0:Fin 4) ≠ 2) ha (hce i).1, sep (by decide : (1:Fin 4) ≠ 3) hb (hce i).2.1⟩
  · simp only [J,Fintype.card_sum,hI,Fintype.card_fin]; omega

/-- A square of dense blocks on a disjoint four-cluster family lifts to a copy
of the `2d+3` square-book in the original (arbitrary) simple graph. -/
theorem book_of_rectangle [Fintype V] {d : ℕ} (hd : 100 ≤ d) (S : Fin 4 → Finset V)
    (hdis : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hlo : ∀ i, 99*d ≤ 100*#(S i)) (hhi : ∀ i, 100*#(S i) ≤ 101*d)
    (hden : ∀ i j, (cycleGraph 4).Adj i j → Dense G d (S i) (S j))
    (hcodeg : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → 10*d+10 ≤ Fintype.card (G.commonNeighbors x y)) :
    D (2*d+3) ⊑ G := by
  obtain ⟨a,ha,b,hb,hab,ha₁,ha₃,hb₀,hb₂⟩ := typical_spine G (by omega) S hlo hden
  exact book_of_typical_spine G hd S hdis hlo (fun i ↦ by have := hhi i; omega)
    (hden 2 3 (by decide)) hcodeg ha hb hab ha₁ ha₃ hb₀ hb₂

/-- Genuine C4-freeness of any quotient whose edges meet the dense-block cutoff.
No C4 deletion, min degree, or global bound on the number of clusters is needed. -/
theorem quotient_c4_free [Fintype V] {W : Type*} {d : ℕ} (hd : 100 ≤ d)
    (Q : SimpleGraph W) (S : W → Finset V) (hdis : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hlo : ∀ i, 99*d ≤ 100*#(S i)) (hhi : ∀ i, 100*#(S i) ≤ 101*d)
    (hden : ∀ i j, Q.Adj i j → Dense G d (S i) (S j))
    (hcodeg : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → 10*d+10 ≤ Fintype.card (G.commonNeighbors x y))
    (hfree : (D (2*d+3)).Free G) : (cycleGraph 4).Free Q := by
  rintro ⟨f⟩
  exact hfree (book_of_rectangle G hd (fun i ↦ S (f i)) (fun _ _ h ↦ hdis (f.injective.ne h))
    (fun i ↦ hlo _) (fun i ↦ hhi _) (fun _ _ h ↦ hden _ _ (f.toHom.map_rel' h)) (fun _ ↦ hcodeg _))

end Erdos713.C4Lift
