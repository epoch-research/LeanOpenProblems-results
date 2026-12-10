import Submission.EGDenseDefs

/-!
# A descending scaffold in a dense expander

Starting at the neighbors of `x` other than `y`, adjoin all vertices having at least
`T ^ 85` neighbors in the current set. The cut estimate forces each round either to
finish or to add at least `T ^ 89` vertices.
-/

namespace EGRoute

open Finset SimpleGraph
open scoped Classical

universe u
variable {V : Type u}

private lemma interedges_card_rows (G : SimpleGraph V) (S X : Finset V) :
    (G.interedges S X).card = ∑ v ∈ S, (X.filter (G.Adj v)).card := by
  simp only [interedges_def, card_filter, sum_product]

variable [Fintype V]

/-- A singleton cut has smaller side of size one, since the endpoints are distinct. -/
private lemma neighbors_ge_of_expands [Nontrivial V] (G : SimpleGraph V) {a : ℕ}
    (h : Expands G a) (v : V) : a ≤ (G.neighborFinset v).card := by
  have hrest : 1 ≤ ({v}ᶜ : Finset V).card := by
    rw [card_compl, card_singleton]
    have := Fintype.one_lt_card (α := V)
    omega
  have hcut := h {v}
  rw [card_singleton, min_eq_left hrest, mul_one, interedges_card_rows, sum_singleton] at hcut
  rw [G.neighborFinset_eq_filter]
  exact hcut.trans (card_le_card (filter_subset_filter _ (subset_univ _)))

private noncomputable def fresh (G : SimpleGraph V) (k : ℕ) (X : Finset V) : Finset V :=
  Xᶜ.filter fun v ↦ k ≤ (X.filter (G.Adj v)).card

private noncomputable def advance (G : SimpleGraph V) (k : ℕ) (X : Finset V) : Finset V :=
  X ∪ fresh G k X

/-- Count cut edges from outside `X`: a new vertex contributes at most `X.card`,
while each of the other vertices contributes at most `k`. -/
private lemma cut_upper (G : SimpleGraph V) (k : ℕ) (X : Finset V) :
    (G.interedges Xᶜ X).card ≤ (fresh G k X).card * X.card + Xᶜ.card * k := by
  rw [interedges_card_rows]
  calc
    _ ≤ ∑ v ∈ Xᶜ, if k ≤ (X.filter (G.Adj v)).card then X.card else k := by
      apply sum_le_sum
      intro v _
      split_ifs with hv
      · exact card_filter_le ..
      · omega
    _ ≤ _ := by
      rw [sum_ite]
      simp only [sum_const, nsmul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_filter_le _ _)) _

private lemma neighbors_le_inside_add_outside (G : SimpleGraph V) (X : Finset V) (v : V) :
    (G.neighborFinset v).card ≤ (X.filter (G.Adj v)).card + Xᶜ.card := by
  calc
    _ = ((X ∪ Xᶜ).filter (G.Adj v)).card := by rw [union_compl, G.neighborFinset_eq_filter]
    _ ≤ _ := by
      rw [filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add_left (card_filter_le _ _) _)

private lemma power_gap {T : ℕ} (hT : 100 ≤ T) : 3 * T ^ 94 ≤ T ^ 95 :=
  calc
    _ ≤ T * T ^ 94 := Nat.mul_le_mul_right _ (by omega)
    _ = T ^ 95 := (pow_succ' T 94).symm

/-- If both sides have size at least `2 * T ^ 94`, expansion gives at least `2 * T ^ 189`
cut edges. Even `T ^ 89` new vertices would account for at most `T ^ 189` edges, and all
low-contribution vertices together account for at most `T ^ 185`. -/
private lemma many_fresh (G : SimpleGraph V) {T : ℕ} (hT : 100 ≤ T)
    (hn : Fintype.card V ≤ T ^ 100) (h : Expands G (T ^ 95)) (X : Finset V)
    (hin : 2 * T ^ 94 ≤ X.card) (hout : 2 * T ^ 94 ≤ Xᶜ.card) :
    T ^ 89 ≤ (fresh G (T ^ 85) X).card := by
  have hpos : 0 < T := by omega
  have hlower : 2 * T ^ 189 ≤ (G.interedges Xᶜ X).card := calc
    _ = T ^ 95 * (2 * T ^ 94) := by rw [mul_left_comm, ← pow_add]
    _ ≤ T ^ 95 * min Xᶜ.card X.card := Nat.mul_le_mul_left _ (le_min hout hin)
    _ ≤ _ := by simpa only [compl_compl] using h Xᶜ
  by_contra! hf
  have hlarge : (fresh G (T ^ 85) X).card * X.card < T ^ 189 := calc
    _ ≤ (fresh G (T ^ 85) X).card * T ^ 100 := Nat.mul_le_mul_left _ (X.card_le_univ.trans hn)
    _ < T ^ 89 * T ^ 100 := Nat.mul_lt_mul_of_pos_right hf (by positivity)
    _ = T ^ 189 := (pow_add T 89 100).symm
  have hsmall : Xᶜ.card * T ^ 85 ≤ T ^ 189 := calc
    _ ≤ T ^ 100 * T ^ 85 := Nat.mul_le_mul_right _ (Xᶜ.card_le_univ.trans hn)
    _ = T ^ 185 := (pow_add T 100 85).symm
    _ ≤ _ := Nat.pow_le_pow_right hpos (by decide)
  have hupper := cut_upper G (T ^ 85) X
  omega

private lemma advance_growth [Nontrivial V] (G : SimpleGraph V) {T : ℕ} (hT : 100 ≤ T)
    (hn : Fintype.card V ≤ T ^ 100) (h : Expands G (T ^ 95)) (X : Finset V)
    (hin : 2 * T ^ 94 ≤ X.card) :
    advance G (T ^ 85) X = univ ∨ X.card + T ^ 89 ≤ (advance G (T ^ 85) X).card := by
  by_cases hout : 2 * T ^ 94 ≤ Xᶜ.card
  · right
    have hd : Disjoint X (fresh G (T ^ 85) X) :=
      disjoint_compl_right.mono_right (filter_subset _ _)
    rw [advance, card_union_of_disjoint hd]
    exact Nat.add_le_add_left (many_fresh G hT hn h X hin hout) _
  · left
    apply eq_univ_of_forall
    intro v
    by_cases hv : v ∈ X
    · exact mem_union_left _ hv
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hv, ?_⟩)
      have hdegree := (neighbors_ge_of_expands G h v).trans (neighbors_le_inside_add_outside G X v)
      have hgap := power_gap hT
      have : T ^ 85 ≤ T ^ 94 := Nat.pow_le_pow_right (by omega) (by decide)
      omega

/-- Assign each vertex the index of the first set that contains it. -/
private lemma scaffold_of_layers (G : SimpleGraph V) {x y : V} {L k : ℕ} (U : ℕ → Finset V)
    (hx : ∀ v ∈ U 0, G.Adj v x) (hy : y ∉ U 0)
    (hs : ∀ i, U (i + 1) = advance G k (U i)) (hu : U L = univ) :
    Nonempty (Scaffold G x y L k) := by
  have hall (v : V) : v ∈ U L := eq_univ_iff_forall.mp hu v
  have hex (v : V) : ∃ i, v ∈ U i := ⟨L, hall v⟩
  let level (v : V) := Nat.find (hex v)
  have hself (v : V) : v ∈ U (level v) := Nat.find_spec (hex v)
  have hle {v : V} {i : ℕ} (hv : v ∈ U i) : level v ≤ i := Nat.find_min' (hex v) hv
  refine ⟨{ level := level, bounded := fun v ↦ hle (hall v), first := ?_,
            start := (Nat.find_pos (hex y)).mpr hy, down := ?_ }⟩
  · intro v hv
    exact hx v (by simpa only [hv] using hself v)
  · intro v hv
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
    have hnot : v ∉ U i := Nat.find_min (hex v) (show i < level v by omega)
    have hcur := hself v
    rw [hi, hs, advance, mem_union] at hcur
    have hnew : v ∈ fresh G k (U i) := hcur.resolve_left hnot
    refine (mem_filter.mp hnew).2.trans (card_le_card ?_)
    intro w hw
    obtain ⟨hwU, hadj⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨mem_univ _, hadj, ?_⟩
    rw [hi]
    exact Nat.lt_succ_of_le (hle hwU)

/-- A dense expander admits a scaffold of depth at most `T ^ 12`, with at least `T ^ 85`
lower neighbors at every positive level, between any two distinct vertices. -/
theorem nonempty_scaffold_of_expands (G : SimpleGraph V) {T : ℕ} (hT : 100 ≤ T)
    (hn : Fintype.card V ≤ T ^ 100) (h : Expands G (T ^ 95)) (x y : V) (hxy : x ≠ y) :
    Nonempty (Scaffold G x y (T ^ 12) (T ^ 85)) := by
  have : Nontrivial V := nontrivial_of_ne x y hxy
  let U : ℕ → Finset V := Nat.rec ((G.neighborFinset x).erase y) (fun _ X ↦ advance G (T ^ 85) X)
  have hnext (i : ℕ) : U (i + 1) = advance G (T ^ 85) (U i) := rfl
  have hmono : Monotone U := monotone_nat_of_le_succ fun i ↦
    show U i ⊆ U i ∪ fresh G (T ^ 85) (U i) from subset_union_left
  have hbase : 2 * T ^ 94 ≤ (U 0).card := by
    have hd := neighbors_ge_of_expands G h x
    have he : (G.neighborFinset x).card - 1 ≤ (U 0).card := pred_card_le_card_erase
    have hgap := power_gap hT
    have : 0 < T ^ 94 := pow_pos (by omega) _
    omega
  have hstage (i : ℕ) : U i = univ ∨ i * T ^ 89 ≤ (U i).card := by
    induction i with
    | zero => exact Or.inr (by simp)
    | succ i ih =>
      rw [hnext i, Nat.succ_mul]
      rcases ih with hi | hi
      · left; simp [hi, advance]
      · have hin := hbase.trans (card_le_card (hmono (Nat.zero_le i)))
        exact (advance_growth G hT hn h _ hin).imp_right fun hg ↦
          (Nat.add_le_add_right hi _).trans hg
  have hlim : Fintype.card V < T ^ 12 * T ^ 89 := by
    rw [← pow_add]
    exact hn.trans_lt (Nat.pow_lt_pow_right (by omega) (by decide))
  have hcover := (hstage (T ^ 12)).resolve_right fun hg ↦ hlim.not_ge (hg.trans (card_le_univ _))
  refine scaffold_of_layers G U ?_ ?_ hnext hcover
  · intro v hv
    exact ((G.mem_neighborFinset x v).mp (mem_of_mem_erase hv)).symm
  · exact notMem_erase _ _

end EGRoute
