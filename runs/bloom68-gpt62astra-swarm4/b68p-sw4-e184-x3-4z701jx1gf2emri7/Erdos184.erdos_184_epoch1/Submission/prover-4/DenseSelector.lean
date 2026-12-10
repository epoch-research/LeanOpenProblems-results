import Submission.RankGrowth
import Submission.RankRoutes
import Submission.Reserve
import Submission.Selector

/-!
# Simultaneous dense-cluster routing and monochromatic edge reserves

A predecessor is a one-vertex block, and an edge of a matching is a two-vertex
block. Each family is disjoint internally; there is no disjointness requirement
between families, between clusters, or between the thick edge sets.
-/

namespace E184
namespace DenseSelector

/-- Regard each element of a finite set as a separate selector block. -/
def singletonBlocks {α : Type*} [DecidableEq α] (a : Finset α) : Finset (Finset α) :=
  a.image fun x => {x}

@[simp] theorem card_singletonBlocks {α : Type*} [DecidableEq α] (a : Finset α) :
    (singletonBlocks a).card = a.card :=
  Finset.card_image_of_injective _ Finset.singleton_injective

/-- Selector hits on singleton blocks are exactly the vertices of the chosen color. -/
@[simp] theorem card_filter_singletonBlocks {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : Finset α) (color : α → β) (c : β) :
    ((singletonBlocks a).filter fun b => ∀ x ∈ b, color x = c).card =
      (a.filter fun x => color x = c).card := by
  change ((a.image fun x => ({x} : Finset α)).filter _).card = _
  rw [Finset.filter_image, Finset.card_image_of_injective _ Finset.singleton_injective]
  simp

private theorem disjoint_singletonBlocks {α : Type*} [DecidableEq α] (a : Finset α) :
    (singletonBlocks a : Set (Finset α)).PairwiseDisjoint id := by
  intro b hb d hd hbd
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hd
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  exact hbd (congrArg (fun u : α => ({u} : Finset α))
    ((Finset.mem_singleton.mp hz).symm.trans (Finset.mem_singleton.mp hz')))

/-- All predecessor-block families of one cluster, indexed by ordered pairs in `v × v`. -/
def rankFamilies {v : Nodes} {e : Edges} {m D : ℕ} (C : ∀ x ∈ v, RankCert v e m D x) :
    Finset (Finset Nodes) :=
  (Finset.univ : Finset (v × v)).image fun q => singletonBlocks ((C q.1 q.1.property).pred q.2)

theorem mem_rankFamilies {v : Nodes} {e : Edges} {m D : ℕ} {C : ∀ x ∈ v, RankCert v e m D x}
    {B : Finset Nodes} : B ∈ rankFamilies C ↔
      ∃ x y : v, singletonBlocks ((C x x.property).pred y) = B := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, _, hB⟩ := Finset.mem_image.mp h
    exact ⟨x, y, hB⟩
  · rintro ⟨x, y, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (x, y))

theorem card_rankFamilies_le {v : Nodes} {e : Edges} {m D : ℕ}
    (C : ∀ x ∈ v, RankCert v e m D x) : (rankFamilies C).card ≤ v.card ^ 2 := by
  calc
    _ ≤ (Finset.univ : Finset (v × v)).card := Finset.card_image_le
    _ = _ := by simp [pow_two]

/-- With the entire cluster edge set available, the edge and seed tests in
`RankCert.candidates` cost nothing: only the vertex color is being tested. -/
theorem candidates_filter_color {α : Type*} [DecidableEq α] {v : Nodes} {e : Edges} {m D x y : ℕ}
    (C : RankCert v e m D x) (hy : y ∈ v) (color : ℕ → α) (c : α) :
    C.candidates e (v.filter fun z => color z = c) y = (C.pred y).filter fun z => color z = c := by
  ext z
  constructor
  · intro hz
    obtain ⟨hzp, hza, _⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzp, (Finset.mem_filter.mp hza).2⟩
  · intro hz
    obtain ⟨hzp, hzc⟩ := Finset.mem_filter.mp hz
    have hzv := C.inside y hy hzp
    exact Finset.mem_filter.mpr ⟨hzp, Finset.mem_filter.mpr ⟨hzv, hzc⟩, C.nbr y hy z hzp,
      (C.seed z hzv).mp⟩

/-- A simultaneous fraction `1/p` of hits on all rank families gives robust routes.
Use the strict inequality on `p*(3*t)` directly, without a rounded division. -/
theorem routes_of_rank_family_hits {α : Type*} [DecidableEq α] {v : Nodes} {e : Edges}
    {m D t p : ℕ} (C : ∀ x ∈ v, RankCert v e m D x) (color : ℕ → α) (c : α)
    (ht : p * (3 * t) < m) (hits : ∀ B ∈ rankFamilies C,
      B.card ≤ p * (B.filter fun b => ∀ x ∈ b, color x = c).card) :
    Routes v e (v.filter fun z => color z = c) t (D + 2) := by
  apply routes_of_rank_hits C
  intro x hx y hy _
  have hB := hits _ (mem_rankFamilies.mpr ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩)
  rw [card_singletonBlocks, card_filter_singletonBlocks] at hB
  rw [candidates_filter_color _ hy]
  exact lt_of_not_ge fun hle => ht.not_ge <|
    (((C x hx).enough y hy).trans hB).trans (Nat.mul_le_mul_left p hle)

/-- Uncolored block families ready to be paired with each of the three colors. -/
private def Suitable (s : Nodes) (k : ℕ) (B : Finset Nodes) : Prop :=
  k ≤ B.card ∧ (∀ b ∈ B, b ⊆ s ∧ b.card ≤ 2) ∧ (B : Set Nodes).PairwiseDisjoint id

private theorem suitable_rank {s v : Nodes} {e : Edges} {m D k : ℕ} {C : ∀ x ∈ v, RankCert v e m D x}
    (hv : v ⊆ s) (hk : k ≤ m) {B : Finset Nodes} (hB : B ∈ rankFamilies C) : Suitable s k B := by
  obtain ⟨x, y, rfl⟩ := mem_rankFamilies.mp hB
  refine ⟨(hk.trans ((C x x.property).enough y y.property)).trans_eq (card_singletonBlocks _).symm,
    ?_, disjoint_singletonBlocks _⟩
  intro b hb
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨Finset.singleton_subset_iff.mpr (hv ((C x x.property).inside y y.property hz)), by simp⟩

private def matchFamilies (ms : List Edges) (l : ℕ) : Finset (Finset Nodes) :=
  (longMatches ms l).toFinset.image matching_blocks

private theorem mem_matchFamilies {ms : List Edges} {l : ℕ} {B : Finset Nodes} :
    B ∈ matchFamilies ms l ↔ ∃ r ∈ longMatches ms l, matching_blocks r = B := by
  simp [matchFamilies]

private theorem card_matchFamilies_le (ms : List Edges) (l : ℕ) :
    (matchFamilies ms l).card ≤ ms.length := calc
  _ ≤ (longMatches ms l).toFinset.card := Finset.card_image_le
  _ ≤ (longMatches ms l).length := List.toFinset_card_le _
  _ ≤ _ := List.length_filter_le ..

private theorem suitable_match {s : Nodes} {ms : List Edges} {l k : ℕ}
    (hs : ∀ r ∈ ms, (∀ b ∈ matching_blocks r, b ⊆ s ∧ b.card = 2) ∧
      (matching_blocks r : Set Nodes).PairwiseDisjoint id) (hk : k ≤ l)
    {B : Finset Nodes} (hB : B ∈ matchFamilies ms l) : Suitable s k B := by
  obtain ⟨r, hr, rfl⟩ := mem_matchFamilies.mp hB
  obtain ⟨hr, hlong⟩ := mem_longMatches.mp hr
  obtain ⟨hblocks, hdis⟩ := hs r hr
  refine ⟨(hk.trans hlong).trans_eq (card_matching_blocks _).symm, ?_, hdis⟩
  exact fun b hb => ⟨(hblocks b hb).1, (hblocks b hb).2.le⟩

private theorem card_indexed_union_le {ι β : Type*} [Fintype ι] [DecidableEq β]
    (A : ι → Finset β) {n : ℕ} (hn : ∀ i, (A i).card ≤ n) :
    (Finset.univ.biUnion A).card ≤ Fintype.card ι * n := calc
  _ ≤ ∑ i, (A i).card := Finset.card_biUnion_le
  _ ≤ ∑ _i : ι, n := Finset.sum_le_sum fun i _ => hn i
  _ = _ := by simp

/-- Apply the selector to all three colors of every family. Count distinct
families rather than all possible vertex sets; no forbidden events are needed. -/
private theorem color_families (s : Nodes) (A : Finset (Finset Nodes)) {k n : ℕ}
    (hs : ∀ B ∈ A, Suitable s k B) (hn : A.card ≤ n)
    (htail : ((3*n : ℕ) : ℝ) * Real.exp (-(k : ℝ) / 90) < 1) :
    ∃ color : ℕ → Fin 3, ∀ B ∈ A, ∀ c : Fin 3,
      B.card ≤ 18 * (B.filter fun b => ∀ x ∈ b, color x = c).card := by
  let Q := A ×ˢ (Finset.univ : Finset (Fin 3))
  have hQ (q) (hq : q ∈ Q) := hs q.1 (Finset.mem_product.mp hq).1
  have hcard : Q.card ≤ 3*n := by
    simpa [Q, Nat.mul_comm] using Nat.mul_le_mul_left 3 hn
  have hsum : (∑ q ∈ Q, Real.exp (-(q.1.card : ℝ) / (10 * ((3 : ℕ) : ℝ)^2))) ≤
      ((3*n : ℕ) : ℝ) * Real.exp (-(k : ℝ) / 90) := calc
    _ ≤ ∑ _q ∈ Q, Real.exp (-(k : ℝ) / 90) := Finset.sum_le_sum fun q hq => by
      apply Real.exp_le_exp.mpr
      have hle : (k : ℝ) ≤ (q.1.card : ℝ) := by exact_mod_cast (hQ q hq).1
      norm_num
      linarith
    _ = (Q.card : ℝ) * Real.exp (-(k : ℝ) / 90) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_nonneg _)
  obtain ⟨color, hcolor, _⟩ := exists_selector_coloring s 3 Q ∅
    (fun q hq => (hQ q hq).2.1) (fun q hq => (hQ q hq).2.2) (by simp)
    (by simpa only [Finset.sum_empty, add_zero] using hsum.trans_lt htail)
  exact ⟨color, fun B hB c => hcolor (B, c) (Finset.mem_product.mpr ⟨hB, Finset.mem_univ _⟩)⟩

end DenseSelector

open DenseSelector in
/-- Choose one coloring for every dense cluster and every thick edge set. The
`U j` have exact size and bounded degree even before restricting to a color. -/
theorem choose_dense_routes {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (v0 : Nodes) (v : ι → Nodes) (e : ι → Edges) (M : τ → Edges)
    {h m H t l need trim w : ℕ} (hw : v0.card ≤ w) (hv : ∀ i, v i ⊆ v0)
    (hg : ∀ i, IsGraph (v i) (e i)) (hexp : ∀ i, Expand (v i) (e i) h)
    (hn : ∀ i, 2 ≤ (v i).card) (hM : ∀ j, IsGraph v0 (M j))
    (hh : 4 ≤ h) (hm : 1 ≤ m) (hgrow : 8 * (m + 1) * w ≤ h * h)
    (ht : 54 * t < m) (hH : 1 ≤ H) (hthick : ∀ j, trim + 4*trim*w/H < (M j).card)
    (htrim : (2*H+1)*l + 18*need ≤ trim)
    (htail : ((3 * (Fintype.card ι * w^2 + Fintype.card τ * (2*H+1)) : ℕ) : ℝ) *
      Real.exp (-((min m l : ℕ) : ℝ) / 90) < 1) :
    ∃ (color : ℕ → Fin 3) (U : τ → Edges),
      (∀ j, U j ⊆ M j ∧ (U j).card = trim ∧ (∀ x ∈ v0, (nbrs v0 (U j) x).card ≤ H) ∧
        ∀ c, need ≤ (monochromeEdges (U j) color c).card) ∧
      ∀ i c, Routes (v i) (e i) ((v i).filter fun z => color z = c) t (w/(m+1)+6) := by
  classical
  have hvi (i : ι) : (v i).card ≤ w := (Finset.card_le_card (hv i)).trans hw
  let C (i : ι) (x : ℕ) (hx : x ∈ v i) : RankCert (v i) (e i) m (w/(m+1)+4) x :=
    (rankCert_of_expand hh hm (hvi i) (hn i) (hg i) (hexp i) hgrow hx).some
  -- Trim first, so each thick edge set needs at most `2*H+1` matching families.
  choose U hsub hcard hdeg using fun j => choose_reserve_of_div v0 (M j) (hM j) hw (hthick j) hH
  have hgU (j : τ) : IsGraph v0 (U j) := fun _ _ hq => hM j (hsub j hq)
  choose ms htile hlen hblocks _ using fun j => decompose_matching_blocks v0 (U j) (hgU j) (hdeg j) l
  let R (i : ι) := rankFamilies (C i)
  let P (j : τ) := matchFamilies (ms j) l
  let A := Finset.univ.biUnion R ∪ Finset.univ.biUnion P
  have hrank (i : ι) : R i ⊆ A :=
    fun _ hB => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hB⟩)
  have hpair (j : τ) : P j ⊆ A :=
    fun _ hB => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hB⟩)
  have hA : ∀ B ∈ A, Suitable v0 (min m l) B := by
    intro B hB
    rcases Finset.mem_union.mp hB with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      exact suitable_rank (hv i) (min_le_left _ _) hi
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
      exact suitable_match (hblocks j) (min_le_right _ _) hj
  have hcount : A.card ≤ Fintype.card ι * w^2 + Fintype.card τ * (2*H+1) :=
    (Finset.card_union_le ..).trans (Nat.add_le_add
      (card_indexed_union_le R fun i => (card_rankFamilies_le (C i)).trans (Nat.pow_le_pow_left (hvi i) 2))
      (card_indexed_union_le P fun j => (card_matchFamilies_le (ms j) l).trans (hlen j)))
  obtain ⟨color, hits⟩ := color_families v0 A hA hcount htail
  refine ⟨color, U, fun j => ⟨hsub j, hcard j, hdeg j, ?_⟩, ?_⟩
  · intro c
    have hbound := card_le_of_long_match_hits (htile j) color c l 18 fun r hr =>
      hits (matching_blocks r) (hpair j (mem_matchFamilies.mpr ⟨r, hr, rfl⟩)) c
    rw [hcard j] at hbound
    have := Nat.mul_le_mul_right l (hlen j)
    omega
  · intro i c
    exact routes_of_rank_family_hits (C i) color c (by omega : 18 * (3 * t) < m)
      fun B hB => hits B (hrank i hB) c

end E184
