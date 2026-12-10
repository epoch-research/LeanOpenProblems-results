import Mathlib

/-!
# Counting visits to two-coordinate cut boxes

On a preconnected piece, two continuous real coordinates label a point by the
numbers of cuts strictly below the respective coordinates. If an off-cut point
has a different label from another point, the image of the piece meets the
boundary of its open box. Each such boundary witness accounts for at most four
labels, independently of the number of cuts in either coordinate. For disjoint
pieces one global boundary set suffices, also when counting labels on marks.
-/

noncomputable section

open Set

namespace CutVisit104

/-- Number of cuts strictly below `t`. -/
def rankCuts (W : Finset ℝ) (t : ℝ) : ℕ := (W.filter (· < t)).card

/-- The pair of strict cut ranks of the two coordinates. -/
def rankPair {E : Type*} (W V : Finset ℝ) (f g : E → ℝ) (x : E) : ℕ × ℕ :=
  (rankCuts W (f x), rankCuts V (g x))

/-- Four candidates for the rank pair of an open box touching a point of rank `r`. -/
def neighbors (r : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ({r.1, r.1 + 1} : Finset ℕ) ×ˢ {r.2, r.2 + 1}

theorem card_neighbors (r : ℕ × ℕ) : (neighbors r).card = 4 := by
  simp [neighbors, Finset.card_product]

-- Strict/weak order tests suffice even for the first and last (unbounded) gaps.
private def gap (W : Finset ℝ) (a : ℝ) : Set ℝ :=
  {u | ∀ c ∈ W, if c < a then c < u else u < c}

private theorem isOpen_gap (W : Finset ℝ) (a : ℝ) : IsOpen (gap W a) := by
  simp only [gap, ofPred_forall]
  apply isOpen_biInter_finset
  intro c _
  by_cases h : c < a
  · simp only [if_pos h]
    exact isOpen_lt continuous_const continuous_id
  · simp only [if_neg h]
    exact isOpen_lt continuous_id continuous_const

private theorem self_mem_gap {W : Finset ℝ} {a : ℝ} (ha : a ∉ W) : a ∈ gap W a := by
  intro c hc
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (le_of_not_gt h) (fun e => ha (e.symm ▸ hc))

private theorem rank_eq_of_mem_gap {W : Finset ℝ} {a u : ℝ} (hu : u ∈ gap W a) :
    rankCuts W u = rankCuts W a := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro c hc
  have h := hu c hc
  split_ifs at h with hca
  · exact iff_of_true h hca
  · exact iff_of_false h.not_gt hca

private theorem weak_side {W : Finset ℝ} {a u c : ℝ} (hu : u ∈ closure (gap W a))
    (hc : c ∈ W) : if c < a then c ≤ u else u ≤ c := by
  by_cases h : c < a
  · rw [if_pos h]
    have hs : gap W a ⊆ Ici c := fun x hx =>
      (show c < x by simpa only [if_pos h] using hx c hc).le
    exact closure_minimal hs isClosed_Ici hu
  · rw [if_neg h]
    have hs : gap W a ⊆ Iic c := fun x hx =>
      (show x < c by simpa only [if_neg h] using hx c hc).le
    exact closure_minimal hs isClosed_Iic hu

private theorem mem_gap_of_closure_off {W : Finset ℝ} {a u : ℝ} (hu : u ∈ closure (gap W a))
    (hoff : u ∉ W) : u ∈ gap W a := by
  intro c hc
  have h := weak_side hu hc
  have hne : u ≠ c := fun e => hoff (e.symm ▸ hc)
  split_ifs at h ⊢ with hca
  · exact lt_of_le_of_ne h hne.symm
  · exact lt_of_le_of_ne h hne

private theorem rank_mem_of_closure {W : Finset ℝ} {a u : ℝ} (hu : u ∈ closure (gap W a)) :
    rankCuts W a ∈ ({rankCuts W u, rankCuts W u + 1} : Finset ℕ) := by
  have lo : W.filter (· < u) ⊆ W.filter (· < a) := by
    intro c hc
    obtain ⟨hcW, hcu⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨hcW, ?_⟩
    by_contra hca
    exact hcu.not_ge (by simpa only [if_neg hca] using weak_side hu hcW)
  have hi : W.filter (· < a) ⊆ insert u (W.filter (· < u)) := by
    intro c hc
    obtain ⟨hcW, hca⟩ := Finset.mem_filter.mp hc
    have hcu : c ≤ u := by simpa only [if_pos hca] using weak_side hu hcW
    rcases hcu.lt_or_eq with h | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hcW, h⟩)
    · exact Finset.mem_insert_self ..
  have h₁ := Finset.card_le_card lo
  have h₂ := (Finset.card_le_card hi).trans (Finset.card_insert_le ..)
  simp only [rankCuts, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem exists_on_rim {X : Type*} [TopologicalSpace X] {S U : Set X} {x y : X}
    (hS : IsPreconnected S) (hU : IsOpen U) (hx : x ∈ S) (hxin : x ∈ U)
    (hy : y ∈ S) (hyout : y ∉ U) : ∃ z ∈ S, z ∈ closure U ∧ z ∉ U := by
  by_contra! h
  exact hyout (hS.subset_of_closure_inter_subset hU ⟨x, hx, hxin⟩ (fun z hz => h z hz.2 hz.1) hy)

variable {E : Type*} [TopologicalSpace E]

/-- If `x` is off both cut families and the piece realizes a different label at `y`,
there is a cut preimage in the piece whose four neighbors include the label of `x`. -/
theorem exists_boundary_neighbor {T : Set E} {W V : Finset ℝ} {f g : E → ℝ} {x y : E}
    (hT : IsPreconnected T) (hf : ContinuousOn f T) (hg : ContinuousOn g T)
    (hx : x ∈ T) (hy : y ∈ T) (hxf : f x ∉ W) (hxg : g x ∉ V)
    (hne : rankPair W V f g y ≠ rankPair W V f g x) :
    ∃ z ∈ T, (f z ∈ W ∨ g z ∈ V) ∧ rankPair W V f g x ∈ neighbors (rankPair W V f g z) := by
  let F (p : E) := (f p, g p)
  let U := gap W (f x) ×ˢ gap V (g x)
  have hxU : F x ∈ U := ⟨self_mem_gap hxf, self_mem_gap hxg⟩
  have hyU : F y ∉ U := fun h => hne (Prod.ext (rank_eq_of_mem_gap h.1) (rank_eq_of_mem_gap h.2))
  obtain ⟨_, ⟨z, hz, rfl⟩, hcl, hout⟩ := exists_on_rim (hT.image F (hf.prodMk hg))
    ((isOpen_gap W (f x)).prod (isOpen_gap V (g x))) (mem_image_of_mem F hx) hxU
    (mem_image_of_mem F hy) hyU
  have hc : f z ∈ closure (gap W (f x)) ∧ g z ∈ closure (gap V (g x)) := by
    rw [closure_prod_eq] at hcl
    exact hcl
  refine ⟨z, hz, ?_, Finset.mem_product.mpr ⟨rank_mem_of_closure hc.1, rank_mem_of_closure hc.2⟩⟩
  by_contra! hoff
  exact hout ⟨mem_gap_of_closure_off hc.1 hoff.1, mem_gap_of_closure_off hc.2 hoff.2⟩

/-- The number of different off-cut labels on one preconnected piece. `B` need only
*contain* all cut preimages in `T`; it is not required to consist of boundary points. -/
theorem card_visits_le {T : Set E} {W V : Finset ℝ} {f g : E → ℝ} (A B : Finset E)
    (hT : IsPreconnected T) (hf : ContinuousOn f T) (hg : ContinuousOn g T)
    (hA : (A : Set E) ⊆ T) (hoff : ∀ x ∈ A, f x ∉ W ∧ g x ∉ V)
    (hB : ∀ z ∈ T, (f z ∈ W ∨ g z ∈ V) → z ∈ B) :
    (A.image (rankPair W V f g)).card ≤ 1 + 4 * B.card := by
  let r := rankPair W V f g
  by_cases h : 1 < (A.image r).card
  · have sub : A.image r ⊆ B.biUnion (fun z => neighbors (r z)) := by
      intro l hl
      obtain ⟨k, hk, hne⟩ := Finset.exists_mem_ne h l
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨z, hz, hcut, hnear⟩ := exists_boundary_neighbor hT hf hg (hA hx) (hA hy)
        (hoff x hx).1 (hoff x hx).2 hne
      exact Finset.mem_biUnion.mpr ⟨z, hB z hz hcut, hnear⟩
    calc
      _ ≤ (B.biUnion (fun z => neighbors (r z))).card := Finset.card_le_card sub
      _ ≤ ∑ z ∈ B, (neighbors (r z)).card := Finset.card_biUnion_le
      _ = 4 * B.card := by simp [card_neighbors, Nat.mul_comm]
      _ ≤ _ := Nat.le_add_left _ _
  · change (A.image r).card ≤ _
    omega

section Pieces

variable {ι : Type*} {T : ι → Set E} {W V : ι → Finset ℝ} {f g : ι → E → ℝ}

/-- Add the per-piece visit bounds given a budget for the *sum* of boundary charges.
This form also works when the budget is proved by an injection into another finite type. -/
theorem sum_card_visits_le_of_budget (I : Finset ι) (A D : ι → Finset E) {b : ℕ}
    (hT : ∀ i ∈ I, IsPreconnected (T i)) (hf : ∀ i ∈ I, ContinuousOn (f i) (T i))
    (hg : ∀ i ∈ I, ContinuousOn (g i) (T i)) (hA : ∀ i ∈ I, (A i : Set E) ⊆ T i)
    (hoff : ∀ i ∈ I, ∀ x ∈ A i, f i x ∉ W i ∧ g i x ∉ V i)
    (hD : ∀ i ∈ I, ∀ z ∈ T i, (f i z ∈ W i ∨ g i z ∈ V i) → z ∈ D i)
    (hbudget : ∑ i ∈ I, (D i).card ≤ b) :
    (∑ i ∈ I, ((A i).image (rankPair (W i) (V i) (f i) (g i))).card) ≤ I.card + 4 * b := by
  calc
    _ ≤ ∑ i ∈ I, (1 + 4 * (D i).card) := Finset.sum_le_sum fun i hi =>
      card_visits_le (A i) (D i) (hT i hi) (hf i hi) (hg i hi) (hA i hi) (hoff i hi) (hD i hi)
    _ = I.card + 4 * ∑ i ∈ I, (D i).card := by simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left 4 hbudget) _

/-- For pairwise disjoint pieces a single finite set `B` covers all boundary charges.
The cuts, coordinates and point samples may be different on every piece. -/
theorem sum_card_visits_le (I : Finset ι) (A : ι → Finset E) (B : Finset E)
    (hd : (I : Set ι).PairwiseDisjoint T) (hT : ∀ i ∈ I, IsPreconnected (T i))
    (hf : ∀ i ∈ I, ContinuousOn (f i) (T i)) (hg : ∀ i ∈ I, ContinuousOn (g i) (T i))
    (hA : ∀ i ∈ I, (A i : Set E) ⊆ T i)
    (hoff : ∀ i ∈ I, ∀ x ∈ A i, f i x ∉ W i ∧ g i x ∉ V i)
    (hB : ∀ i ∈ I, ∀ z ∈ T i, (f i z ∈ W i ∨ g i z ∈ V i) → z ∈ B) :
    (∑ i ∈ I, ((A i).image (rankPair (W i) (V i) (f i) (g i))).card) ≤ I.card + 4 * B.card := by
  classical
  let D (i : ι) := B.filter (· ∈ T i)
  have dd : (I : Set ι).PairwiseDisjoint D := by
    intro i hi j hj hne
    exact Finset.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp (hd hi hj hne)
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  apply sum_card_visits_le_of_budget I A D hT hf hg hA hoff
  · intro i hi z hz hcut
    exact Finset.mem_filter.mpr ⟨hB i hi z hz hcut, hz⟩
  · rw [← Finset.card_biUnion dd]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)

/-- Finite assembly lemma: labels constant on each realized `(owner, key)` class
cost at most the sum of the sizes of the pieces' key sets. Neither the key nor
the label needs to be injective, and keys may coincide on different pieces. -/
theorem card_image_le_sum_piece_keys {M K L : Type*} [DecidableEq L]
    (I : Finset ι) (keys : ι → Finset K) (s : Finset M) (owner : M → ι) (key : M → K) (lab : M → L)
    (hcover : ∀ m ∈ s, owner m ∈ I ∧ key m ∈ keys (owner m))
    (hconst : ∀ m ∈ s, ∀ n ∈ s, owner m = owner n → key m = key n → lab m = lab n) :
    (s.image lab).card ≤ ∑ i ∈ I, (keys i).card := by
  choose rep hrep hlab using fun l : ↥(s.image lab) => Finset.mem_image.mp l.2
  let encode (l : ↥(s.image lab)) : ↥(I.sigma keys) :=
    ⟨⟨owner (rep l), key (rep l)⟩, Finset.mem_sigma.mpr (hcover _ (hrep l))⟩
  have hinj : Function.Injective encode := by
    intro l l' h
    apply Subtype.ext
    exact (hlab l).symm.trans ((hconst _ (hrep l) _ (hrep l')
      (congrArg (fun p : ↥(I.sigma keys) => p.val.1) h)
      (congrArg (fun p : ↥(I.sigma keys) => p.val.2) h)).trans (hlab l'))
  simpa only [Finset.card_sigma] using Finset.card_le_card_of_injective hinj

/-- Cut rank of a mark, using the coordinates and cuts of its assigned piece. -/
def markedRank {M : Type*} (W V : ι → Finset ℝ) (f g : ι → E → ℝ) (owner : M → ι)
    (pt : M → E) (m : M) : ℕ × ℕ :=
  rankPair (W (owner m)) (V (owner m)) (f (owner m)) (g (owner m)) (pt m)

/-- Count assembled labels directly on a finite set of marks. The map `pt` need not
be injective. For example `lab m` can be `(coarse (owner m), markedRank … m)`;
only constancy for equal owners and equal rank pairs is needed. -/
theorem card_assembled_visits_le {M L : Type*} [DecidableEq L] (I : Finset ι) (B : Finset E)
    (s : Finset M) (owner : M → ι) (pt : M → E) (lab : M → L)
    (hd : (I : Set ι).PairwiseDisjoint T) (hT : ∀ i ∈ I, IsPreconnected (T i))
    (hf : ∀ i ∈ I, ContinuousOn (f i) (T i)) (hg : ∀ i ∈ I, ContinuousOn (g i) (T i))
    (howner : ∀ m ∈ s, owner m ∈ I) (hpt : ∀ m ∈ s, pt m ∈ T (owner m))
    (hoff : ∀ m ∈ s, f (owner m) (pt m) ∉ W (owner m) ∧ g (owner m) (pt m) ∉ V (owner m))
    (hB : ∀ i ∈ I, ∀ z ∈ T i, (f i z ∈ W i ∨ g i z ∈ V i) → z ∈ B)
    (hconst : ∀ m ∈ s, ∀ n ∈ s, owner m = owner n →
      markedRank W V f g owner pt m = markedRank W V f g owner pt n → lab m = lab n) :
    (s.image lab).card ≤ I.card + 4 * B.card := by
  classical
  let A (i : ι) := (s.filter (owner · = i)).image pt
  let r (i : ι) := rankPair (W i) (V i) (f i) (g i)
  have hvisit : ∀ m ∈ s, pt m ∈ A (owner m) := fun m hm =>
    Finset.mem_image_of_mem pt (Finset.mem_filter.mpr ⟨hm, rfl⟩)
  apply (card_image_le_sum_piece_keys I (fun i => (A i).image (r i)) s owner
    (markedRank W V f g owner pt) lab (fun m hm =>
      ⟨howner m hm, Finset.mem_image_of_mem (r _) (hvisit m hm)⟩) hconst).trans
  apply sum_card_visits_le I A B hd hT hf hg _ _ hB
  · intro i _ x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hms, rfl⟩ := Finset.mem_filter.mp hm
    exact hpt m hms
  · intro i _ x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hms, rfl⟩ := Finset.mem_filter.mp hm
    exact hoff m hms

end Pieces

end CutVisit104
