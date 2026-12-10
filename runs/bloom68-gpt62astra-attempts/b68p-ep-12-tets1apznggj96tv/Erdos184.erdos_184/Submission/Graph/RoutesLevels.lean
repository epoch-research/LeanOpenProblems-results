import Submission.Graph.RoutesAux

/-!
# CFS levels in one expanding part

Start with the root and its neighbours. A new vertex qualifies if it sees at
least `|A|*s/(2*n)` neighbours in the previous level `A`. The edge count to
nonqualifying vertices is at most half the expansion lower bound (including
when `A` is the *larger* side). A non-final step adds at least `s²/(4*n)`
vertices. `cfs_levels` records a single fixed lower-neighbour witness per
vertex, using its *first* entry into these cumulative levels.
-/

namespace CyclePartition.Routes

open Finset

private noncomputable def gains (Q A : Vertices) (R : Edges) (s : ℝ) (n : ℕ) : Vertices :=
  open scoped Classical in (Q \ A).filter fun z =>
    (A.card : ℝ) * s / (2*n) ≤ (neighbors A R z).card

private theorem gains_sub (Q A : Vertices) (R : Edges) (s : ℝ) (n : ℕ) :
    gains Q A R s n ⊆ Q \ A := fun _ h => (mem_filter.mp h).1

/-- Split the charge to the outside vertices according to whether they qualify. -/
private theorem gains_count (Q A : Vertices) (R : Edges) {s : ℝ} (hs : 0 ≤ s) (n : ℕ)
    (hAn : A.card ≤ n) : ((cross A (Q \ A) R).card : ℝ) ≤
    (gains Q A R s n).card * (n : ℝ) + (Q \ A).card * ((A.card : ℝ) * s / (2*n)) := by
  classical
  let O := Q \ A
  let B := gains Q A R s n
  let t := (A.card : ℝ) * s / (2*n)
  let f := fun z => ((neighbors A R z).card : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hsub : B ⊆ O := gains_sub ..
  have hlo : ∑ z ∈ O \ B, f z ≤ (O \ B).card * t := by
    apply (sum_le_sum (g := fun _ => t) _).trans_eq (by simp)
    intro z hz
    obtain ⟨hzO, hzb⟩ := mem_sdiff.mp hz
    exact le_of_not_ge fun hh => hzb (mem_filter.mpr ⟨hzO, hh⟩)
  have hhi : ∑ z ∈ B, f z ≤ B.card * (n : ℝ) := by
    apply (sum_le_sum (g := fun _ => (n:ℝ)) _).trans_eq (by simp)
    intro z _
    exact Nat.cast_le.mpr ((card_le_card (neighbors_subset A R z)).trans hAn)
  have hcount : ((cross O A R).card : ℝ) ≤ ∑ z ∈ O, f z := by
    dsimp only [f]
    exact_mod_cast card_cross_le_sum disjoint_sdiff.symm R
  rw [cross_swap]
  change ((cross O A R).card : ℝ) ≤ B.card * (n : ℝ) + O.card * t
  apply hcount.trans
  rw [← sum_sdiff hsub]
  have hcard : ((O \ B).card : ℝ) ≤ O.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  linarith only [hlo, hhi, mul_le_mul_of_nonneg_right hcard ht]

private theorem gains_growth {Q A : Vertices} {R : Edges} {s : ℝ} {n : ℕ}
    (hex : Expands Q R s) (hs : 0 < s) (hn : 0 < (n:ℝ)) (hQn : Q.card ≤ n)
    (ha : A ⊆ Q) (hsA : s ≤ A.card) (hQ : 2 ≤ Q.card)
    (hnext : A ∪ gains Q A R s n ≠ Q) : s^2 / (4*n) ≤ (gains Q A R s n).card := by
  classical
  let O := Q \ A
  let B := gains Q A R s n
  let t := (A.card : ℝ) * s / (2*n)
  have hAn := (card_le_card ha).trans hQn
  have hA : (A.card : ℝ) ≤ n := Nat.cast_le.mpr hAn
  have hO : (O.card : ℝ) ≤ n := Nat.cast_le.mpr ((card_le_card (show O ⊆ Q from sdiff_subset)).trans hQn)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht : t ≤ s/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr
    linarith only [mul_le_mul_of_nonneg_right hA hs.le]
  have hhalf : (O.card : ℝ) * t ≤ s/2 * min (A.card : ℝ) (O.card : ℝ) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply le_min
    · calc (O.card : ℝ) * t ≤ n*t := mul_le_mul_of_nonneg_right hO ht0
        _ = _ := by dsimp [t]; field_simp
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) O.card)
  have hsub : A ∪ B ⊆ Q := union_subset ha ((gains_sub ..).trans sdiff_subset)
  obtain ⟨z, hz⟩ := sdiff_nonempty.mpr (fun h => hnext (Subset.antisymm hsub h))
  obtain ⟨hzQ, hzAB⟩ := mem_sdiff.mp hz
  have hzO : z ∈ O := mem_sdiff.mpr ⟨hzQ, fun hz => hzAB (mem_union_left _ hz)⟩
  have hfew : ((neighbors A R z).card : ℝ) < t := lt_of_not_ge fun h =>
    hzAB (mem_union_right _ (mem_filter.mpr ⟨hzO, h⟩))
  have hsplit : neighbors Q R z ⊆ neighbors A R z ∪ O := by
    intro w hw
    obtain ⟨hwQ, he⟩ := mem_neighbors.mp hw
    by_cases hwA : w ∈ A
    · exact mem_union_left _ (mem_neighbors.mpr ⟨hwA, he⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hwQ, hwA⟩)
  have hdeg : ((neighbors Q R z).card : ℝ) ≤ (neighbors A R z).card + O.card := by
    exact_mod_cast (card_le_card hsplit).trans (card_union_le ..)
  have hmin : s/2 ≤ min (A.card : ℝ) (O.card : ℝ) :=
    le_min (by linarith) (by linarith only [min_degree hex hQ hzQ, hdeg, hfew, ht])
  have hcount := gains_count Q A R hs.le n hAn
  change ((cross A O R).card : ℝ) ≤ B.card * (n:ℝ) + O.card*t at hcount
  apply (div_le_iff₀ (by positivity : 0 < 4*(n:ℝ))).mpr
  change s^2 ≤ B.card * (4*(n:ℝ))
  have he := hex A ha
  change s * min (A.card : ℝ) (O.card : ℝ) ≤ (cross A O R).card at he
  nlinarith only [he, hcount, hhalf, mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ s/2)]

/-- The rank is the first cumulative level containing a vertex (rank zero is
root plus neighbours). Positive-rank witnesses consist entirely of neighbours
of strictly lower rank; at the root the witness is its ordinary neighbourhood. -/
structure RootLevels (Q : Vertices) (R : Edges) (x k : ℕ) (d : ℝ) where
  rank : ℕ → ℕ
  lower : ℕ → Vertices
  bound : ∀ z ∈ Q, rank z ≤ k
  sub : ∀ z ∈ Q, lower z ⊆ Q
  size : ∀ z ∈ Q, d ≤ (lower z).card
  root : lower x = neighbors Q R x
  base : ∀ z ∈ Q, rank z = 0 → z = x ∨ (graph R).Adj x z
  descent : ∀ z ∈ Q, rank z ≠ 0 → ∀ w ∈ lower z, (graph R).Adj z w ∧ rank w < rank z

/-- The CFS levels exist in any nontrivial expanding part of order at most `n`. -/
theorem cfs_levels {Q : Vertices} {R : Edges} {s : ℝ} {n x : ℕ}
    (hex : Expands Q R s) (hs : 0 < s) (hQ : 2 ≤ Q.card) (hQn : Q.card ≤ n) (hx : x ∈ Q) :
    Nonempty (RootLevels Q R x ⌈4*(n:ℝ)^2/s^2⌉₊ (s^2/(2*n))) := by
  classical
  let L : ℕ → Vertices := Nat.rec (insert x (neighbors Q R x)) fun _ A => A ∪ gains Q A R s n
  have zero : L 0 = insert x (neighbors Q R x) := rfl
  have succ (i) : L (i+1) = L i ∪ gains Q (L i) R s n := rfl
  have sub (i : ℕ) : L i ⊆ Q := by
    induction i with
    | zero => exact insert_subset hx (neighbors_subset ..)
    | succ i ih => exact union_subset ih ((gains_sub ..).trans sdiff_subset)
  have mono : Monotone L := monotone_nat_of_le_succ fun _ => subset_union_left
  have start (i) : s ≤ (L i).card := (min_degree hex hQ hx).trans (Nat.cast_le.mpr
    (card_le_card ((subset_insert ..).trans (mono (Nat.zero_le i)))))
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let g := s^2 / (4*n)
  have hg : 0 < g := by dsimp [g]; positivity
  have step (i) (hi : L (i+1) ≠ Q) : ((L i).card : ℝ) + g ≤ (L (i+1)).card := by
    rw [succ, card_union_of_disjoint (disjoint_sdiff.mono_right (gains_sub ..)), Nat.cast_add]
    exact add_le_add_right (gains_growth hex hs hn hQn (sub i) (start i) hQ hi) _
  have down (i) (hi : L (i+1) ≠ Q) : L i ≠ Q := by
    intro h
    apply hi
    exact Subset.antisymm (sub (i+1)) (show Q ⊆ L (i+1) by rw [← h]; exact mono (Nat.le_succ i))
  let k := ⌈4*(n:ℝ)^2/s^2⌉₊
  have doneL : L k = Q := by
    by_contra h
    have grow := grow_until (P := fun i => L i ≠ Q) (g := g) (a := fun i => ((L i).card : ℝ)) down step k h
    have hceil : (n:ℝ)/g ≤ k := by
      calc (n:ℝ)/g = 4*(n:ℝ)^2/s^2 := by dsimp [g]; rw [div_div_eq_mul_div]; ring
        _ ≤ _ := Nat.le_ceil _
    have hkg := (div_le_iff₀ hg).mp hceil
    have hnL : ((L k).card : ℝ) ≤ n := Nat.cast_le.mpr ((card_le_card (sub _)).trans hQn)
    linarith only [grow, start 0, hs, hnL, hkg]
  have existsL (z : ℕ) : ∃ i, z ∈ L i ∨ z ∉ Q := ⟨k, doneL ▸ em _⟩
  let dec (z : ℕ) : DecidablePred (fun i => z ∈ L i ∨ z ∉ Q) := fun _ => Classical.propDecidable _
  let r (z : ℕ) := @Nat.find _ (dec z) (existsL z)
  have memL (z) (hz : z ∈ Q) : z ∈ L (r z) :=
    (@Nat.find_spec _ (dec z) (existsL z)).resolve_right (not_not_intro hz)
  have first {i z} (h : z ∈ L i) : r z ≤ i :=
    @Nat.find_min' _ (dec z) (existsL z) i (.inl h)
  let W := fun z => match r z with
    | 0 => neighbors Q R z
    | i+1 => neighbors (L i) R z
  have wz {z} (h : r z = 0) : W z = neighbors Q R z := by simp [W, h]
  have ws {z i} (h : r z = i+1) : W z = neighbors (L i) R z := by simp [W, h]
  have joined {z i} (hz : z ∈ Q) (hr : r z = i+1) : z ∈ gains Q (L i) R s n := by
    have h := memL z hz
    rw [hr, succ] at h
    rcases mem_union.mp h with h | h
    · have := first h; omega
    · exact h
  have hsn : s ≤ (n:ℝ) := (start 0).trans (Nat.cast_le.mpr ((card_le_card (sub 0)).trans hQn))
  refine ⟨⟨r, W, fun z hz => first (doneL ▸ hz), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z _
    cases hr : r z with
    | zero => rw [wz hr]; exact neighbors_subset ..
    | succ i => rw [ws hr]; exact (neighbors_subset ..).trans (sub i)
  · intro z hz
    cases hr : r z with
    | zero =>
      rw [wz hr]
      apply le_trans _ (min_degree hex hQ hz)
      apply (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hsn hs.le, mul_nonneg hs.le hn.le]
    | succ i =>
      rw [ws hr]
      apply le_trans _ (mem_filter.mp (joined hz hr)).2
      exact div_le_div_of_nonneg_right (by simpa [sq] using mul_le_mul_of_nonneg_right (start i) hs.le) (by positivity)
  · apply wz
    exact Nat.le_zero.mp (first (show x ∈ L 0 from mem_insert_self ..))
  · intro z hz hr
    have h := memL z hz
    rw [hr, zero] at h
    exact (mem_insert.mp h).imp_right fun hw => (mem_neighbors.mp hw).2
  · intro z _ hr w hw
    cases hj : r z with
    | zero => exact (hr hj).elim
    | succ i =>
      rw [ws hj] at hw
      exact ⟨(mem_neighbors.mp hw).2, Nat.lt_succ_of_le (first (mem_neighbors.mp hw).1)⟩

end CyclePartition.Routes
