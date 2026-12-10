import Submission.VertexStatement
import Submission.ClusterAux

/-! Growing a cluster from the ordinary neighborhood of each possible root. -/

namespace EG.VertexReserve
open Finset

/-- Uniform lower bound on the size of a predecessor neighborhood. -/
noncomputable def width (a : ℝ) (A : Vert) : ℝ := a ^ 2 * A.card / 4

noncomputable def fresh (E : Edges) (A X : Vert) (w : ℝ) : Vert := by
  classical exact (A \ X).filter fun x => w ≤ ((nb E X x).card : ℝ)

noncomputable def layer (E : Edges) (A : Vert) (w : ℝ) (r : ℕ) : ℕ → Vert
  | 0 => nb E A r
  | i+1 => let X := layer E A w r i; X ∪ fresh E A X w

theorem layer_sub (E : Edges) (A : Vert) (w : ℝ) (r i : ℕ) : layer E A w r i ⊆ A := by
  induction i with
  | zero => exact filter_subset ..
  | succ i ih => exact union_subset ih ((filter_subset ..).trans sdiff_subset)

theorem layer_mono (E : Edges) (A : Vert) (w : ℝ) (r : ℕ) : Monotone (layer E A w r) :=
  monotone_nat_of_le_succ (fun _ => subset_union_left)

theorem degree_lower {E : Edges} {A : Vert} {a : ℝ} (dense : CutDense E A a)
    (ha : 0 ≤ a) (hA : 2 ≤ A.card) {x : ℕ} (hx : x ∈ A) :
    a * A.card / 2 ≤ ((nb E A x).card : ℝ) := by
  have cut := dense {x} (singleton_subset_iff.mpr hx)
  simp only [card_singleton, Nat.cast_one, mul_one, ec, sum_singleton] at cut
  have card : ((A \ {x}).card : ℝ) + 1 = A.card := by
    exact_mod_cast (by simpa using card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hx) :
      (A \ {x}).card + 1 = A.card)
  have hA' : (2:ℝ) ≤ A.card := by exact_mod_cast hA
  have sub : nb E (A \ {x}) x ⊆ nb E A x := filter_subset_filter _ sdiff_subset
  have hhalf : (A.card : ℝ) / 2 ≤ (A \ {x}).card := by linarith
  exact (by linarith only [mul_le_mul_of_nonneg_left hhalf ha, cut] :
    a * A.card / 2 ≤ ((nb E (A \ {x}) x).card : ℝ)).trans (by exact_mod_cast card_le_card sub)

/-- Unless the next layer already covers the cluster, it adds at least `a² |A| / 8`
vertices. In the large-complement case this counts the cut from the outside. -/
private theorem grow {E : Edges} {A X : Vert} {a : ℝ} (dense : CutDense E A a)
    (ha : 0 < a) (ha1 : a ≤ 1) (hA : 2 ≤ A.card) (hX : X ⊆ A)
    (hsize : a * A.card / 2 ≤ (X.card : ℝ))
    (hne : X ∪ fresh E A X (width a A) ≠ A) :
    a ^ 2 * A.card / 8 ≤ ((fresh E A X (width a A)).card : ℝ) := by
  classical
  let B := A \ X
  let w := width a A
  let G := fresh E A X w
  have hw : 0 ≤ w := by dsimp [w, width]; positivity
  have hwle : w ≤ a * A.card / 4 := by
    dsimp [w, width]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1 ha.le) (Nat.cast_nonneg (α:=ℝ) A.card)
    linarith only [h]
  have bigB : a * A.card / 4 ≤ (B.card : ℝ) := by
    by_contra! hsmall
    apply hne
    refine Subset.antisymm (union_subset hX ((filter_subset ..).trans sdiff_subset)) ?_
    intro x hx
    by_cases hxX : x ∈ X
    · exact mem_union_left _ hxX
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨hx, hxX⟩, ?_⟩
    have sub : nb E A x ⊆ nb E X x ∪ B := by
      intro y hy
      obtain ⟨hyA, he⟩ := mem_filter.mp hy
      by_cases hyX : y ∈ X
      · exact mem_union_left _ (mem_filter.mpr ⟨hyX, he⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hyA, hyX⟩)
    have hh : ((nb E A x).card : ℝ) ≤ (nb E X x).card + (B.card : ℝ) := by
      exact_mod_cast (card_le_card sub).trans (card_union_le ..)
    linarith only [hh, degree_lower dense ha.le hA hx, hsmall, hwle]
  have cut := dense X hX
  rw [ClusterAux.ec_comm] at cut
  change a * (X.card : ℝ) * B.card ≤ ((ec E B X : ℕ) : ℝ) at cut
  have hGB : G ⊆ B := filter_subset ..
  have upper : ((ec E B X : ℕ) : ℝ) ≤ (G.card : ℝ) * X.card + B.card * w := by
    change (↑(∑ x ∈ B, (nb E X x).card) : ℝ) ≤ _
    push_cast
    calc
      _ ≤ ∑ x ∈ B, ((if x ∈ G then (X.card : ℝ) else 0) + w) := by
        apply sum_le_sum
        intro x hx
        by_cases hg : x ∈ G
        · rw [if_pos hg]
          have hc : ((nb E X x).card : ℝ) ≤ X.card := by exact_mod_cast card_filter_le X _
          linarith
        · rw [if_neg hg, zero_add]
          exact le_of_not_ge (fun hh => hg (mem_filter.mpr ⟨hx, hh⟩))
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        have hf : B.filter (· ∈ G) = G := by ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hGB h)
        simp [hf]
  have hwX : w ≤ a * X.card / 2 := by
    dsimp [w, width]
    linarith only [mul_le_mul_of_nonneg_left hsize ha.le]
  have hXpos : (0 : ℝ) < X.card := lt_of_lt_of_le (by
    have : 0 < A.card := by omega
    positivity) hsize
  have hcount : a * B.card / 2 ≤ (G.card : ℝ) := by
    apply (le_of_mul_le_mul_right (a := (X.card : ℝ)) · hXpos)
    linarith only [cut, upper, mul_le_mul_of_nonneg_left hwX (Nat.cast_nonneg (α := ℝ) B.card)]
  change a ^ 2 * A.card / 8 ≤ (G.card : ℝ)
  linarith only [hcount, mul_le_mul_of_nonneg_left bigB ha.le]

theorem layer_full {E : Edges} {A : Vert} {a : ℝ} (dense : CutDense E A a)
    (ha : 0 < a) (ha1 : a ≤ 1) (hA : 2 ≤ A.card) {r R : ℕ} (hr : r ∈ A)
    (hR : 8 < (R : ℝ) * a ^ 2) : layer E A (width a A) r R = A := by
  let X := layer E A (width a A) r
  have sub (j : ℕ) : X j ⊆ A := layer_sub ..
  have mono : Monotone X := layer_mono ..
  have prog (j : ℕ) (hn : X j ≠ A) : (j : ℝ) * (a ^ 2 * A.card / 8) ≤ (X j).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hne : X j ≠ A := fun h => hn <| Subset.antisymm (sub _) (h ▸ mono (Nat.le_succ j))
      have hj := ih hne
      have hbase : a * A.card / 2 ≤ ((X j).card : ℝ) :=
        (degree_lower dense ha.le hA hr).trans (by exact_mod_cast card_le_card (mono (Nat.zero_le j)))
      have hnew := grow dense ha ha1 hA (sub j) hbase hn
      have hd : Disjoint (X j) (fresh E A (X j) (width a A)) :=
        disjoint_sdiff_self_right.mono_right (filter_subset ..)
      change (↑(j+1) : ℝ) * _ ≤ ((X j ∪ fresh E A (X j) (width a A)).card : ℝ)
      rw [card_union_of_disjoint hd]
      push_cast
      linarith only [hj, hnew]
  by_contra hn
  have hp := prog R hn
  have hc : ((X R).card : ℝ) ≤ A.card := by exact_mod_cast card_le_card (sub R)
  have hs : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  linarith only [hp, hc, mul_lt_mul_of_pos_right hR hs]

/-- All potential predecessor sets, with only the large ones retained. -/
noncomputable def family (E : Edges) (A : Vert) (w : ℝ) (R : ℕ) : Finset Vert := by
  classical
  exact ((A.image (nb E A)) ∪ (((A ×ˢ A) ×ˢ range R).image fun p =>
    nb E (layer E A w p.1.1 p.2) p.1.2)).filter fun T => w ≤ (T.card : ℝ)

theorem family_data {E : Edges} {A T : Vert} {w : ℝ} {R : ℕ} (h : T ∈ family E A w R) :
    T ⊆ A ∧ w ≤ (T.card : ℝ) := by
  obtain ⟨hu, hc⟩ := mem_filter.mp h
  refine ⟨?_, hc⟩
  rcases mem_union.mp hu with h | h
  · obtain ⟨x, _, rfl⟩ := mem_image.mp h; exact filter_subset ..
  · obtain ⟨x, _, rfl⟩ := mem_image.mp h; exact (filter_subset ..).trans (layer_sub ..)

theorem family_card (E : Edges) (A : Vert) (w : ℝ) (R : ℕ) :
    (family E A w R).card ≤ A.card + A.card * A.card * R := by
  classical
  exact (card_filter_le ..).trans <| (card_union_le ..).trans <| Nat.add_le_add card_image_le
    (card_image_le.trans_eq (by simp))

theorem family_nb {E : Edges} {A : Vert} {a : ℝ} {R x : ℕ} (dense : CutDense E A a)
    (ha : 0 < a) (ha1 : a ≤ 1) (hA : 2 ≤ A.card) (hx : x ∈ A) :
    nb E A x ∈ family E A (width a A) R := by
  classical
  refine mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ hx), ?_⟩
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1 ha.le) (Nat.cast_nonneg (α:=ℝ) A.card)
  dsimp [width]
  linarith only [h, degree_lower dense ha.le hA hx, mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) A.card)]

theorem family_pred {E : Edges} {A : Vert} {w : ℝ} {R r j x : ℕ}
    (hr : r ∈ A) (hj : j < R) (hx : x ∈ fresh E A (layer E A w r j) w) :
    nb E (layer E A w r j) x ∈ family E A w R := by
  classical
  obtain ⟨hxA, ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨((r,x),j),
    mem_product.mpr ⟨mem_product.mpr ⟨hr, (mem_sdiff.mp hxA).1⟩, mem_range.mpr hj⟩, rfl⟩), ht⟩

end EG.VertexReserve
