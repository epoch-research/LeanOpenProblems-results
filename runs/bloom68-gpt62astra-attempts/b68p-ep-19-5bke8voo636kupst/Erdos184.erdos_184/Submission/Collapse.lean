import Submission.Statements
import Submission.ClusterAux

/-! # Collapsing one cluster

The three covers partition the original edges. Their reservoir edges also form a
partition: each pass deletes its own edges before handing the reservoir to the
next pass. Cut density survives these deletions by charging incidences on the
smaller side of each cut.
-/

namespace EG
open Finset

theorem inside_subset (E : Edges) (T : Vert) : inside E T ⊆ E := by
  classical exact filter_subset ..

theorem inside_mono {E F : Edges} {S T : Vert} (hEF : E ⊆ F) (hST : S ⊆ T) :
    inside E S ⊆ inside F T := by
  classical
  intro e he
  obtain ⟨he, hv⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hEF he, fun v h => hST (hv v h)⟩

theorem On.inside {S : Vert} {E : Edges} (h : On S E) (T : Vert) : On T (inside E T) := by
  classical
  intro e he
  obtain ⟨he, hv⟩ := mem_filter.mp he
  exact ⟨(h e he).1, hv⟩

theorem nb_mono {E F : Edges} {S T : Vert} (hEF : E ⊆ F) (hST : S ⊆ T) (x : ℕ) :
    nb E S x ⊆ nb F T x := by
  intro y hy
  obtain ⟨hS, hE⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hST hS, hEF hE⟩

theorem nb_union (E F : Edges) (T : Vert) (x : ℕ) :
    nb (E ∪ F) T x = nb E T x ∪ nb F T x := by ext; simp [nb, and_or_left]

theorem nb_sdiff (E F : Edges) (T : Vert) (x : ℕ) :
    nb (E \ F) T x = nb E T x \ nb F T x := by
  ext y
  simp only [nb, mem_filter, mem_sdiff]
  tauto

theorem Uses.mono_reservoir {J K U : Edges} {L : Vert} {d : ℝ} (h : Uses J L U d)
    (hJK : J ⊆ K) : Uses K L U d := ⟨h.1.trans (inside_mono hJK Subset.rfl), h.2⟩

theorem Uses.union {J U V : Edges} {L : Vert} {d e : ℝ} (hu : Uses J L U d)
    (hv : Uses J L V e) : Uses J L (U ∪ V) (d + e) := by
  refine ⟨union_subset hu.1 hv.1, fun X x => ?_⟩
  rw [nb_union]
  exact (Nat.cast_le.mpr (card_union_le ..)).trans (by
    rw [Nat.cast_add]; exact add_le_add (hu.2 X x) (hv.2 X x))

theorem Uses.disjoint_prev {J W U : Edges} {L : Vert} {d : ℝ} (h : Uses (J \ W) L U d) :
    Disjoint W U := Finset.disjoint_sdiff.mono_right (h.1.trans (inside_subset ..))

theorem CutDense.mono_density {J : Edges} {A : Vert} {a b : ℝ} (h : CutDense J A a)
    (hba : b ≤ a) : CutDense J A b := by
  intro X hX
  apply le_trans _ (h X hX)
  gcongr

/-- Deleting edges of degree at most `d` on `X` loses at most `|X| * d` incidences. -/
theorem ec_le_sdiff_add {J U : Edges} {X Y : Vert} {d : ℝ}
    (hdeg : ∀ x ∈ X, ((nb U Y x).card : ℝ) ≤ d) :
    (ec J X Y : ℝ) ≤ ec (J \ U) X Y + (X.card : ℝ) * d := by
  have point (x : ℕ) (hx : x ∈ X) : ((nb J Y x).card : ℝ) ≤ (nb (J \ U) Y x).card + d := by
    have h : (nb J Y x).card ≤ (nb (J \ U) Y x).card + (nb U Y x).card := by
      rw [nb_sdiff]; exact card_le_card_sdiff_add_card
    calc
      _ ≤ ((nb (J \ U) Y x).card : ℝ) + (nb U Y x).card := by exact_mod_cast h
      _ ≤ _ := add_le_add le_rfl (hdeg x hx)
  simpa [ec, sum_add_distrib, nsmul_eq_mul] using sum_le_sum point

/-- A margin `δ` in cut density pays for deleting degree `δ * |A| / 2`.
Only the smaller side of a cut is charged, and the larger side has size at least `|A| / 2`. -/
theorem CutDense.sdiff_of_max_degree {J U : Edges} {A : Vert} {a δ : ℝ}
    (h : CutDense J A (a + δ)) (hδ : 0 ≤ δ)
    (hdeg : ∀ x ∈ A, ((nb U A x).card : ℝ) ≤ δ * A.card / 2) : CutDense (J \ U) A a := by
  have small (X : Vert) (hX : X ⊆ A) (hs : X.card ≤ (A \ X).card) :
      a * X.card * (A \ X).card ≤ (ec (J \ U) X (A \ X) : ℝ) := by
    have hc : ((A \ X).card : ℝ) + X.card = A.card := by exact_mod_cast card_sdiff_add_card_eq_card hX
    have hs' : (X.card : ℝ) ≤ (A \ X).card := by exact_mod_cast hs
    have half : (A.card : ℝ) / 2 ≤ (A \ X).card := by linarith only [hc, hs']
    have loss := ec_le_sdiff_add (J := J) (X := X) (Y := A \ X) (U := U) fun x hx =>
      (Nat.cast_le.mpr (card_le_card (nb_mono Subset.rfl sdiff_subset x))).trans (hdeg x (hX hx))
    have pay := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left half hδ)
      (Nat.cast_nonneg (α := ℝ) X.card)
    linarith only [h X hX, loss, pay]
  intro X hX
  rcases le_total X.card (A \ X).card with hs | hs
  · exact small X hX hs
  · have hcomp := Finset.sdiff_sdiff_eq_self hX
    have hr := small (A \ X) sdiff_subset (by rwa [hcomp])
    rwa [hcomp, mul_right_comm a, ClusterAux.ec_comm (J \ U)] at hr

theorem mem_boundary {E : Edges} {O L : Vert} {e : Sym2 ℕ} :
    e ∈ boundary E O L ↔ e ∈ E ∧ ∃ b ∈ O, ∃ x ∈ L, e = s(b,x) := by
  constructor
  · intro h
    obtain ⟨hs, hE⟩ := mem_inter.mp h
    obtain ⟨⟨b, x⟩, hbx, rfl⟩ := mem_image.mp hs
    exact ⟨hE, b, (mem_product.mp hbx).1, x, (mem_product.mp hbx).2, rfl⟩
  · rintro ⟨he, b, hb, x, hx, rfl⟩
    exact mem_inter.mpr ⟨mem_image.mpr ⟨(b,x), mem_product.mpr ⟨hb,hx⟩, rfl⟩, he⟩

theorem disjoint_inside_of_disjoint (E F : Edges) {O L : Vert} (hd : Disjoint O L) :
    Disjoint (inside E O) (inside F L) := by
  classical
  refine Finset.disjoint_left.mpr fun e he hf => ?_
  induction e using Sym2.ind with
  | h x y =>
    exact Finset.disjoint_left.mp hd ((mem_filter.mp he).2 x (Sym2.mem_mk_left ..))
      ((mem_filter.mp hf).2 x (Sym2.mem_mk_left ..))

theorem boundary_disjoint_inside (E F : Edges) {O L : Vert} (hd : Disjoint O L) :
    Disjoint (boundary E O L) (inside F O ∪ inside F L) := by
  classical
  refine Finset.disjoint_left.mpr fun e he hf => ?_
  obtain ⟨_, b, hb, x, hx, rfl⟩ := mem_boundary.mp he
  rcases mem_union.mp hf with h | h
  · exact Finset.disjoint_left.mp hd ((mem_filter.mp h).2 x (Sym2.mem_mk_right ..)) hx
  · exact Finset.disjoint_left.mp hd hb ((mem_filter.mp h).2 b (Sym2.mem_mk_left ..))

/-- Split the original graph into outside, crossing, and inside edges. -/
theorem inside_boundary_split {S : Vert} {F : Edges} (hOn : On S F) (L : Vert) :
    inside F (S \ L) ∪ boundary F (S \ L) L ∪ inside F L = F := by
  classical
  apply Subset.antisymm
  · exact union_subset (union_subset (inside_subset ..) (fun _ he => (mem_boundary.mp he).1)) (inside_subset ..)
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hxS, hyS⟩ := Sym2.forall_mem_pair.mp (hOn _ he).2
      by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
      · exact mem_union_right _ (mem_filter.mpr ⟨he, Sym2.forall_mem_pair.mpr ⟨hx,hy⟩⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_boundary.mpr ⟨he, y,
          mem_sdiff.mpr ⟨hyS,hy⟩, x, hx, Sym2.eq_swap⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_boundary.mpr ⟨he, x,
          mem_sdiff.mpr ⟨hxS,hx⟩, y, hy, rfl⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,
          Sym2.forall_mem_pair.mpr ⟨mem_sdiff.mpr ⟨hxS,hx⟩, mem_sdiff.mpr ⟨hyS,hy⟩⟩⟩))

theorem oddCenters_subset (E : Edges) (O L : Vert) : oddCenters E O L ⊆ O := filter_subset ..

/-- A label at an odd center is an actual low neighbor, not the default value. -/
theorem oddLabel_mem_nb {E : Edges} {O L : Vert} {b : ℕ} (hb : b ∈ oddCenters E O L) :
    oddLabel E L b ∈ nb E L b := by
  classical
  have hn : (singlesAt E L b).Nonempty := (mem_filter.mp hb).2
  apply (Packets.pair_neighbors E L b).single_subset
  rw [oddLabel, dif_pos hn]
  exact min'_mem _ _

theorem oddLabel_mem_low {E : Edges} {O L : Vert} {b : ℕ} (hb : b ∈ oddCenters E O L) :
    oddLabel E L b ∈ L := (mem_filter.mp (oddLabel_mem_nb hb)).1

/-- Centers labelled `x` form a subset of the outside neighbors of `x`. -/
theorem oddLabel_fiber_subset_nb (E : Edges) (O L : Vert) (x : ℕ) :
    ((oddCenters E O L).filter fun b => oddLabel E L b = x) ⊆ nb E O x := by
  intro b hb
  obtain ⟨hc, rfl⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨oddCenters_subset E O L hc, ?_⟩
  rw [Sym2.eq_swap]
  exact (mem_filter.mp (oddLabel_mem_nb hc)).2

theorem oddLabel_load_le {E : Edges} {O L : Vert} {D : ℕ}
    (hd : ∀ x ∈ L, (nb E O x).card ≤ D) (x : ℕ) :
    ((oddCenters E O L).filter fun b => oddLabel E L b = x).card ≤ D := by
  by_cases hx : x ∈ L
  · exact (card_le_card (oddLabel_fiber_subset_nb E O L x)).trans (hd x hx)
  · have hz : ((oddCenters E O L).filter fun b => oddLabel E L b = x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨hc, rfl⟩ := mem_filter.mp hb
      exact hx (oddLabel_mem_low hc)
    simp [hz]

theorem oddStar_subset_boundary (E : Edges) (O L : Vert) :
    starEdges (oddCenters E O L) (oddLabel E L) ⊆ boundary E O L := by
  intro e he
  obtain ⟨b, hb, rfl⟩ := mem_image.mp he
  obtain ⟨hx, hedge⟩ := mem_filter.mp (oddLabel_mem_nb hb)
  exact mem_boundary.mpr ⟨hedge, b, oddCenters_subset E O L hb, _, hx, rfl⟩

/-- The three original edge sets in routing order: outside edges with the labelled odd
star, the rest of the boundary, and the low internal edges. -/
theorem collapse_edge_split {S : Vert} {F : Edges} (hOn : On S F) (L : Vert) :
    let O := S \ L
    let star := starEdges (oddCenters F O L) (oddLabel F L)
    let P := inside F O ∪ star
    let M := boundary F O L \ star
    let I := inside F L
    P ∪ M ∪ I = F ∧ Disjoint P M ∧ Disjoint (P ∪ M) I := by
  intro O star P M I
  have hd : Disjoint O L := Finset.sdiff_disjoint
  have hb := Finset.disjoint_union_right.mp (boundary_disjoint_inside F F hd)
  have hs : star ⊆ boundary F O L := oddStar_subset_boundary ..
  have firstTwo : P ∪ M = inside F O ∪ boundary F O L := by
    dsimp only [P, M]
    rw [Finset.union_assoc, Finset.union_sdiff_of_subset hs]
  refine ⟨?_, ?_, ?_⟩
  · rw [firstTwo]; exact inside_boundary_split hOn L
  · exact Finset.disjoint_union_left.mpr ⟨hb.1.symm.mono_right sdiff_subset, Finset.disjoint_sdiff⟩
  · rw [firstTwo]
    exact Finset.disjoint_union_left.mpr ⟨disjoint_inside_of_disjoint F F hd, hb.2⟩

/-- Join two disjoint covers that each use original edges and fresh reservoir edges. -/
theorem cost_union_covers_le {E F U V : Edges} (hef : Disjoint E F) (huv : Disjoint U V)
    (fresh : Disjoint (E ∪ F) (U ∪ V)) :
    cost ((E ∪ F) ∪ (U ∪ V)) ≤ cost (E ∪ U) + cost (F ∪ V) := by
  have hev : Disjoint E V := fresh.mono (subset_union_left ..) (subset_union_right ..)
  have huf : Disjoint U F := fresh.symm.mono (subset_union_left ..) (subset_union_right ..)
  have hd := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hef, hev⟩, Finset.disjoint_union_right.mpr ⟨huf, huv⟩⟩
  simpa only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm] using cost_union_le hd

/-- Collapse one cluster by expanding its portal first, then closing boundary cherries,
then closing the internal matchings, each time using only the unspent reservoir. -/
theorem collapse_of_tools (portal : PortalLemma) (cherry : CherryLemma) (matching : MatchingLemma) :
    CollapseLemma := by
  classical
  intro S A H F J z D B a hOn hAS hz budget dense fresh deg
  let L := A \ H
  let O := S \ L
  let C := oddCenters F O L
  let lab := oddLabel F L
  let base := inside F O
  let P := base ∪ starEdges C lab
  let M := boundary F O L \ starEdges C lab
  let I := inside F L
  let d := a * A.card / 10
  change ∃ U, Uses J L U (3 * a * A.card / 10) ∧
    cost (F ∪ U) ≤ cost (collapse F O L z) + 10 * A.card
  have hd : Disjoint O L := Finset.sdiff_disjoint
  have hOS : O ⊆ S := sdiff_subset
  have hLS : L ⊆ S := (show L ⊆ A from sdiff_subset).trans hAS
  have degO (x : ℕ) (hx : x ∈ L) : (nb F O x).card ≤ D :=
    (card_le_card (nb_mono Subset.rfl hOS x)).trans (deg x hx)
  have prod_nonneg : 0 ≤ a * A.card := mul_nonneg budget.apos.le (Nat.cast_nonneg _)
  have dense₂ : CutDense J A (a + a) := by simpa only [two_mul] using dense
  have residual {W : Edges} {c : ℝ} (u : Uses J L W c) (hc : c ≤ a * A.card / 5) :
      CutDense (J \ W) A a :=
    dense₂.sdiff_of_max_degree budget.apos.le fun x _ => (u.2 A x).trans (by linarith only [hc, prod_nonneg])

  -- The labelled star is lifted before any reservoir edges are spent.
  obtain ⟨U₁, u₁, c₁⟩ := portal A H O C J base lab z D B a budget
    (dense.mono_density (by linarith only [budget.apos])) (hOn.inside O) hd
    (fun h => hz (hOS h)) (oddCenters_subset F O L) (fun _ hb => oddLabel_mem_low hb)
    (oddLabel_load_le degO)
  change Uses J L U₁ d at u₁
  change cost (P ∪ U₁) ≤ cost (collapse F O L z) at c₁

  -- Close paired boundary edges in the first residual reservoir.
  obtain ⟨U₂, u₂, c₂⟩ := cherry A H O F (J \ U₁) D B a budget
    (residual u₁ (by dsimp [d]; linarith only [prod_nonneg])) hd degO
  change Uses (J \ U₁) L U₂ d at u₂
  change cost (M ∪ U₂) ≤ 5 * A.card at c₂
  have u₁₂ := u₁.union (u₂.mono_reservoir sdiff_subset)

  -- The total degree spent so far is at most `2*d = a*|A|/5`.
  obtain ⟨U₃, u₃, c₃⟩ := matching A H I (J \ (U₁ ∪ U₂)) D B a budget
    (residual u₁₂ (by dsimp [d]; linarith)) (hOn.inside L)
    (fresh.mono (inside_subset F L) (inside_mono sdiff_subset Subset.rfl))
    (fun x hx => (card_le_card (nb_mono (inside_subset F L) hLS x)).trans (deg x hx))
  change Uses (J \ (U₁ ∪ U₂)) L U₃ d at u₃
  have u₁₂₃ := u₁₂.union (u₃.mono_reservoir sdiff_subset)
  refine ⟨U₁ ∪ U₂ ∪ U₃, ?_, ?_⟩
  · have three : d + d + d = 3 * a * A.card / 10 := by dsimp [d]; ring
    exact three ▸ u₁₂₃
  · obtain ⟨hsplit, hPM, hI⟩ : P ∪ M ∪ I = F ∧ Disjoint P M ∧ Disjoint (P ∪ M) I :=
      collapse_edge_split hOn L
    have freshAll : Disjoint (P ∪ M ∪ I) (U₁ ∪ U₂ ∪ U₃) := by
      rw [hsplit]; exact fresh.mono_right u₁₂₃.1
    have c₁₂ := cost_union_covers_le hPM u₂.disjoint_prev
      (freshAll.mono (subset_union_left ..) (subset_union_left ..))
    have c₁₂₃ := cost_union_covers_le hI u₃.disjoint_prev freshAll
    rw [hsplit] at c₁₂₃
    omega

end EG
