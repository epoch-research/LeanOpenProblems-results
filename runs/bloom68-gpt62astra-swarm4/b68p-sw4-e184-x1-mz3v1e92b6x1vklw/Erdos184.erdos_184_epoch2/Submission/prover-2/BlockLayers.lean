import Submission.BlockSpec

/-!
# Short layers in a cut-dense block

Starting with the root, adjoin every outside vertex that has at least a
`1 / (2 * L ^ 50)` fraction of the reached set as neighbors. The singleton
cut supplies a large first layer. Double counting any subsequent cut bounds
the loss of the complement, which halves in batches of `2 * L ^ 50` steps.
-/

namespace Erdos184.Blocks

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- Count the ordered interedges by their first vertex. The upper bound
suffices, so we do not need to prove disjointness of the fibers. -/
private lemma interedges_le_sum (S T : Finset V) :
    (G.interedges S T).card ≤ ∑ v ∈ S, (T.filter (G.Adj v)).card := by
  rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion]
  exact card_biUnion_le.trans_eq (by simp only [card_map])

/-- The singleton cut actually gives more than the scale required both by
`Layers.descent` and by the internal degree bound. -/
private lemma singleton_neighbors {L : ℕ} (hL : 2 ≤ L) {D : Finset V}
    (hsize : L ^ 9998 ≤ D.card) (hd : CutDense G L D) {v : V} (hv : v ∈ D) :
    L ^ 9947 ≤ (D.filter (G.Adj v)).card := by
  have hsub : {v} ⊆ D := singleton_subset_iff.mpr hv
  have hlt : L ^ 9997 < L ^ 9998 := by apply Nat.pow_lt_pow_right hL; decide
  have hcut := hd {v} hsub
  simp only [card_singleton, one_mul] at hcut
  apply Nat.le_of_mul_le_mul_left (c := L ^ 50) _ (Nat.pow_pos (by omega))
  calc
    L ^ 50 * L ^ 9947 = L ^ 9997 := by rw [← pow_add]
    _ ≤ (D \ {v}).card := by rw [card_sdiff_of_subset hsub, card_singleton]; omega
    _ ≤ L ^ 50 * (G.interedges {v} (D \ {v})).card := hcut
    _ ≤ L ^ 50 * (D.filter (G.Adj v)).card := by
      apply Nat.mul_le_mul_left
      apply (interedges_le_sum G {v} (D \ {v})).trans
      rw [sum_singleton]
      exact card_le_card (filter_subset_filter _ sdiff_subset)

/-- Each vertex of a large cut-dense block has at least `L ^ 9890` neighbors
in the block. This does not require a bound on the ambient number of vertices.
The decidability instance for the filter can be supplied by `classical`. -/
theorem cutDense_neighbors [DecidableRel G.Adj] {L : ℕ} (hL : 2 ≤ L) {D : Finset V}
    (hsize : L ^ 9998 ≤ D.card) (hd : CutDense G L D) (v : V) (hv : v ∈ D) :
    L ^ 9890 ≤ (D.filter (G.Adj v)).card := by
  rw [← filter_congr_decidable D (G.Adj v) (fun z ↦ Classical.propDecidable (G.Adj v z))]
  apply le_trans _ (singleton_neighbors G hL hsize hd hv)
  apply pow_le_pow_right₀ (by omega : 0 < L)
  decide

/-- The same neighborhood estimate with classical decidability fixed as in `BlockSpec`. -/
theorem cutDense_neighbors_classical {L : ℕ} (hL : 2 ≤ L) {D : Finset V}
    (hsize : L ^ 9998 ≤ D.card) (hd : CutDense G L D) (v : V) (hv : v ∈ D) :
    L ^ 9890 ≤ (D.filter (G.Adj v)).card :=
  cutDense_neighbors G hL hsize hd v hv

/-- The new vertices at a step with reciprocal threshold `k`. -/
private noncomputable def added (k : ℕ) (D S : Finset V) : Finset V :=
  (D \ S).filter fun y ↦ S.card ≤ k * (S.filter (G.Adj y)).card

/-- Let `T = D \ S`. The cut density gives a lower bound on the sum of
degrees from `T` to `S`. Vertices not added contribute at most `|S|` each
to the sum scaled by `2 * L ^ 50`; added vertices contribute at most
`(2 * L ^ 50) * |S|` each. -/
private lemma many_added {L : ℕ} {D S : Finset V} (hd : CutDense G L D)
    (hS : S ⊆ D) (hne : S.Nonempty) :
    (D \ S).card ≤ (2 * L ^ 50) * (added G (2 * L ^ 50) D S).card := by
  let q := L ^ 50
  let k := 2 * q
  let T := D \ S
  let d (y : V) := (S.filter (G.Adj y)).card
  let good (y : V) := S.card ≤ k * d y
  have hcut : T.card * S.card ≤ q * ∑ y ∈ T, d y := calc
    _ ≤ q * (G.interedges T S).card := by
      simpa only [T, Finset.sdiff_sdiff_eq_self hS] using hd T sdiff_subset
    _ ≤ _ := Nat.mul_le_mul_left _ (interedges_le_sum G T S)
  have point (y : V) : k * d y ≤ S.card + (if good y then k * S.card else 0) := by
    by_cases hy : good y
    · rw [if_pos hy]
      exact (Nat.mul_le_mul_left k (card_filter_le S (G.Adj y))).trans (Nat.le_add_left ..)
    · rw [if_neg hy, add_zero]
      exact (lt_of_not_ge hy).le
  have sum_bound : 2 * (T.card * S.card) ≤
      T.card * S.card + (T.filter good).card * (k * S.card) := calc
    _ ≤ 2 * (q * ∑ y ∈ T, d y) := Nat.mul_le_mul_left _ hcut
    _ = ∑ y ∈ T, k * d y := by rw [← mul_assoc, mul_sum]
    _ ≤ ∑ y ∈ T, (S.card + (if good y then k * S.card else 0)) := sum_le_sum fun y _ ↦ point y
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter good (fun _ ↦ k * S.card)]
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  apply Nat.le_of_mul_le_mul_right (c := S.card) _ hne.card_pos
  change T.card * S.card ≤ (k * (T.filter good).card) * S.card
  calc
    _ ≤ (T.filter good).card * (k * S.card) := by omega
    _ = _ := by ac_rfl

/-- Reached vertices, starting from the singleton at depth zero. -/
private noncomputable def reached (k : ℕ) (D : Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | i + 1 => let S := reached k D x i; S ∪ added G k D S

private lemma reached_one {k : ℕ} (hk : 0 < k) (D : Finset V) (x : V) :
    reached G k D x 1 = insert x (D.filter (G.Adj x)) := by
  ext y
  by_cases hy : y = x
  · subst y; simp [reached]
  · by_cases ha : G.Adj y x
    · simp [reached, added, filter_singleton, hy, ha, ha.symm, show 1 ≤ k from hk]
    · have ha' : ¬ G.Adj x y := fun h ↦ ha h.symm
      simp [reached, added, filter_singleton, hy, ha, ha']

private lemma reached_mono (k : ℕ) (D : Finset V) (x : V) : Monotone (reached G k D x) :=
  monotone_nat_of_le_succ fun _ ↦ subset_union_left

private lemma reached_subset (k : ℕ) {D : Finset V} {x : V} (hx : x ∈ D) (i : ℕ) :
    reached G k D x i ⊆ D := by
  induction i with
  | zero => exact singleton_subset_iff.mpr hx
  | succ i ih => exact union_subset ih ((filter_subset _ _).trans sdiff_subset)

/-- If step `i` removes at least `c i / k` of the remaining `c i` vertices,
then `k` steps halve their number. The induction telescopes the losses without
any division or rounding. -/
private lemma halve_batch (c : ℕ → ℕ) {k : ℕ} (hk : 0 < k)
    (hc : Antitone c) (hstep : ∀ i, c i + k * c (i + 1) ≤ k * c i) (a : ℕ) :
    2 * c (a + k) ≤ c a := by
  have telescope (j : ℕ) : j * c (a + j) + k * c (a + j) ≤ k * c a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc a j 1]
      have hm : c (a + j + 1) ≤ c (a + j) := hc (Nat.le_succ _)
      rw [Nat.add_assoc]
      exact (Nat.add_le_add (Nat.mul_le_mul_left j hm)
        ((Nat.add_le_add_right hm _).trans (hstep (a + j)))).trans ih
  apply Nat.le_of_mul_le_mul_left (c := k) _ hk
  simpa only [two_mul, Nat.mul_add] using telescope k

/-- Iterate the integer halving estimate. -/
private lemma many_batches (c : ℕ → ℕ) {k : ℕ} (hk : 0 < k)
    (hc : Antitone c) (hstep : ∀ i, c i + k * c (i + 1) ≤ k * c i) (b : ℕ) :
    2 ^ b * c (k * b) ≤ c 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc
      2 ^ (b + 1) * c (k * (b + 1)) = 2 ^ b * (2 * c (k * b + k)) := by
        rw [pow_succ, Nat.mul_succ k b, mul_assoc]
      _ ≤ 2 ^ b * c (k * b) := Nat.mul_le_mul_left _ (halve_batch c hk hc hstep (k * b))
      _ ≤ c 0 := ih

/-- `L * m` batches suffice even when the initial complement has size `L ^ m`. -/
private lemma nsmall (L m : ℕ) (hm : m ≠ 0) : L ^ m < 2 ^ (L * m) := by
  rw [pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_two_pow_self hm

/-- For every `L ≥ 2` the total number of steps fits in the depth budget. -/
private lemma time_small (L : ℕ) (hL : 2 ≤ L) : (2 * L ^ 50) * (L * 10001) ≤ L ^ 90 := by
  have hpos : 0 < L := by omega
  calc
    (2 * L ^ 50) * (L * 10001) = (2 * 10001) * L ^ (50 + 1) := by rw [pow_succ L 50]; ac_rfl
    _ ≤ L ^ 15 * L ^ 51 := Nat.mul_le_mul_right _ ((by decide : 2 * 10001 ≤ 2 ^ 15).trans
      (Nat.pow_le_pow_left hL 15))
    _ = L ^ 66 := by rw [← pow_add]
    _ ≤ L ^ 90 := by apply pow_le_pow_right₀ hpos; decide

private lemma reached_cover {L : ℕ} (hL : 2 ≤ L) {D : Finset V}
    (hcap : D.card ≤ L ^ 10001) (hd : CutDense G L D) {x : V} (hx : x ∈ D) :
    D ⊆ reached G (2 * L ^ 50) D x (L ^ 90) := by
  let k := 2 * L ^ 50
  let N := reached G k D x
  let c (i : ℕ) := (D \ N i).card
  have hk : 0 < k := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hmono : Monotone N := reached_mono G k D x
  have hc : Antitone c := fun _ _ hij ↦ card_le_card (sdiff_subset_sdiff_right D (hmono hij))
  have step (i : ℕ) : c i + k * c (i + 1) ≤ k * c i := by
    let S := N i
    let A := added G k D S
    have hne : S.Nonempty := ⟨x, hmono (Nat.zero_le i) (mem_singleton_self x)⟩
    have ha : c i ≤ k * A.card := many_added G hd (reached_subset G k hx i) hne
    have hA : A ⊆ D \ S := filter_subset _ _
    have split : c (i + 1) + A.card = c i := by
      change (D \ (S ∪ A)).card + A.card = (D \ S).card
      rw [show D \ (S ∪ A) = (D \ S) \ A from sdiff_sdiff_left.symm]
      exact card_sdiff_add_card_eq_card hA
    calc
      _ ≤ k * A.card + k * c (i + 1) := Nat.add_le_add_right ha _
      _ = k * c i := by rw [← Nat.mul_add, Nat.add_comm A.card, split]
  let b := L * 10001
  have small : c 0 < 2 ^ b := calc
    c 0 ≤ D.card := card_le_card sdiff_subset
    _ ≤ L ^ 10001 := hcap
    _ < 2 ^ b := nsmall L 10001 (by decide)
  have extinct : c (k * b) = 0 := by
    by_contra h
    have hmul := Nat.le_mul_of_pos_right (2 ^ b) (Nat.pos_of_ne_zero h)
    exact small.not_ge (hmul.trans (many_batches c hk hc step b))
  have hcover : D ⊆ N (k * b) := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp extinct)
  exact hcover.trans (hmono (time_small L hL))

/-- A large cut-dense block has a system of short descending layers from
every root. The threshold `2 ≤ L` is independent of the graph. -/
theorem exists_layers [Fintype V] {L : ℕ} (hL : 2 ≤ L) (hn : Fintype.card V ≤ L ^ 10001)
    {D : Finset V} (hsize : L ^ 9998 ≤ D.card) (hd : CutDense G L D) (x : V) (hx : x ∈ D) :
    Nonempty (Layers G L D x) := by
  have hpos : 0 < L := by omega
  let k := 2 * L ^ 50
  let N := reached G k D x
  have hk : 0 < k := Nat.mul_pos (by decide) (Nat.pow_pos hpos)
  have hcover : D ⊆ N (L ^ 90) := reached_cover G hL ((card_le_univ _).trans hn) hd hx
  -- First appearance on `D`; outside `D` the second disjunct gives depth zero.
  have stop (y : V) : ∃ i, y ∈ N i ∨ y ∉ D :=
    ⟨L ^ 90, (em (y ∈ D)).imp (fun hy ↦ hcover hy) id⟩
  let dep (y : V) := Nat.find (stop y)
  have mem_dep {y : V} (hy : y ∈ D) : y ∈ N (dep y) :=
    (Nat.find_spec (stop y)).resolve_right (not_not_intro hy)
  have least {i : ℕ} {y : V} (hy : y ∈ N i) : dep y ≤ i := Nat.find_min' (stop y) (Or.inl hy)
  have root : dep x = 0 := Nat.eq_zero_of_le_zero (least (i := 0) (mem_singleton_self x))
  have hfirst : N 1 = insert x (D.filter (G.Adj x)) := reached_one G hk D x
  have large : k * L ^ 9890 ≤ (N 1).card := calc
    k * L ^ 9890 = 2 * (L ^ 50 * L ^ 9890) := Nat.mul_assoc ..
    _ ≤ L * (L ^ 50 * L ^ 9890) := Nat.mul_le_mul_right _ hL
    _ = L ^ 9941 := by rw [← pow_add, ← pow_succ']
    _ ≤ L ^ 9947 := by apply pow_le_pow_right₀ hpos; decide
    _ ≤ (D.filter (G.Adj x)).card := singleton_neighbors G hL hsize hd hx
    _ ≤ (N 1).card := by rw [hfirst]; exact card_le_card (subset_insert _ _)
  refine ⟨⟨dep, root, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy hne
    apply Nat.pos_of_ne_zero
    intro hz
    have hm := mem_dep hy
    rw [hz] at hm
    exact hne (mem_singleton.mp hm)
  · intro y hy; exact least (hcover hy)
  · intro y hy h
    have hm := mem_dep hy
    rw [h, hfirst] at hm
    rcases mem_insert.mp hm with rfl | ha
    · omega
    · exact (mem_filter.mp ha).2.symm
  · intro y hy hgt
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dep y ≠ 0)
    have hm := mem_dep hy
    rw [hi] at hm
    change y ∈ N i ∪ added G k D (N i) at hm
    have hnew : y ∈ added G k D (N i) := (mem_union.mp hm).resolve_left fun ha ↦ by
      have := least ha
      omega
    have ready : (N i).card ≤ k * ((N i).filter (G.Adj y)).card := (mem_filter.mp hnew).2
    have hbig : (N 1).card ≤ (N i).card :=
      card_le_card (reached_mono G k D x (show 1 ≤ i by omega))
    apply (Nat.le_of_mul_le_mul_left (large.trans (hbig.trans ready)) hk).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzN, hzad⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨reached_subset G k hx i hzN, ?_, hzad⟩
    have := least hzN
    omega

end Erdos184.Blocks
